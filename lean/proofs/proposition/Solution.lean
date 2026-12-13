import Target

private theorem stirlingFactorialAnalogy (n k : ℕ) :
    (Nat.stirlingFirst (n + k + 1) (k + 1) : ℚ) =
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst (k + j) k : ℚ) *
        ((n + k).factorial : ℚ) / ((k + j).factorial : ℚ) := by
  induction n with
  | zero =>
    have hs := Nat.stirlingFirst_self (k + 1)
    have hk := Nat.stirlingFirst_self k
    simp [hs, hk, Nat.factorial_ne_zero]
  | succ n ih =>
    rw [show n + 1 + k + 1 = n + k + 1 + 1 by omega, Nat.stirlingFirst_succ_succ, Nat.cast_add,
      Nat.cast_mul, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    have last : k + (n + 1) = n + 1 + k := by omega
    rw [last, show n + k + 1 = n + 1 + k by omega,
      mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero _)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    ring

theorem wishpool_solution : wishpool_target_prop := stirlingFactorialAnalogy
