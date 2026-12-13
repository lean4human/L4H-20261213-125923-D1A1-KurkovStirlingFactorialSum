import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro n k
  induction n with
  | zero =>
    have hfactorial : (k.factorial : ℚ) ≠ 0 := by positivity
    simp [Nat.stirlingFirst_self, hfactorial]
  | succ n ih =>
    have hn : n.succ + k = n + k + 1 := by omega
    rw [hn, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, Finset.sum_range_succ]
    have hlast :
        (Nat.stirlingFirst (k + n.succ) k : ℚ) * ((n + k + 1).factorial : ℚ) /
          ((k + n.succ).factorial : ℚ) = (Nat.stirlingFirst (n + k + 1) k : ℚ) := by
      rw [show k + n.succ = n + k + 1 by omega]
      exact mul_div_cancel_right₀ _ (by positivity)
    rw [hlast]
    have hsum :
        (∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst (k + j) k : ℚ) *
          ((n + k + 1).factorial : ℚ) / ((k + j).factorial : ℚ)) =
          (↑(n + k + 1) : ℚ) * (Nat.stirlingFirst (n + k + 1) (k + 1) : ℚ) := by
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [hsum]
