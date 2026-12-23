import Canon.Lemmas.LowRank.Basic

/-!
# The fusion rule of modular data: unit, duality and the Frobenius–Perron dimension

Further consequences of `ModularData.IsCongruenceData` for the fusion rule `N`: the duality is
an automorphism of the rule, and the Frobenius–Perron dimension `IsCongruenceData.fpdim`, the
positive multiplicative function, is unique, takes the value `1` at the unit and is invariant
under the duality.
-/

namespace ModularData

open Finset

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-! ### The unit and the duality -/

/-- The unit label is a right unit of the fusion rule. -/
theorem N_one_right (h : IsCongruenceData N dual one S d θ D γ) (x z : I) :
    N x one z = if x = z then 1 else 0 := by
  rw [h.pre.hcomm, h.N_one_left]

/-- The fusion rule is invariant under the cyclic move `(x, y, z) ↦ (dual x, z, y)`. -/
theorem N_dual_left (h : IsCongruenceData N dual one S d θ D γ) (x y z : I) :
    N (dual x) z y = N x y z := by
  rw [h.pre.hcomm (dual x) z y, h.pre.hfrob z (dual x) y, h.pre.hdual]
  exact h.pre.hcomm y x z

/-- The duality is an automorphism of the fusion rule. -/
theorem N_dual (h : IsCongruenceData N dual one S d θ D γ) (x y z : I) :
    N (dual x) (dual y) (dual z) = N x y z := by
  rw [h.N_dual_left x (dual z) (dual y), ← h.pre.hfrob (dual y) z x, h.N_dual_left y x z,
    h.pre.hcomm y x z]

/-! ### The Frobenius–Perron dimension -/

/-- The Frobenius–Perron dimension of the labels: the multiplicative function with real values
at least one. -/
noncomputable def fpdim (h : IsCongruenceData N dual one S d θ D γ) : I → ℝ :=
  Classical.choose h.fp

/-- The Frobenius–Perron dimension of a label is at least one. -/
theorem one_le_fpdim (h : IsCongruenceData N dual one S d θ D γ) (x : I) : 1 ≤ h.fpdim x :=
  (Classical.choose_spec h.fp).1 x

/-- The Frobenius–Perron dimension of a label is positive. -/
theorem fpdim_pos (h : IsCongruenceData N dual one S d θ D γ) (x : I) : 0 < h.fpdim x :=
  zero_lt_one.trans_le (h.one_le_fpdim x)

/-- The Frobenius–Perron dimension is multiplicative. -/
theorem fpdim_mul (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    h.fpdim x * h.fpdim y = ∑ z, (N x y z : ℝ) * h.fpdim z :=
  (Classical.choose_spec h.fp).2 x y

/-- The unit label has Frobenius–Perron dimension one. -/
theorem fpdim_one (h : IsCongruenceData N dual one S d θ D γ) : h.fpdim one = 1 := by
  have h1 := h.fpdim_mul one one
  simp only [h.N_one_left, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, if_true] at h1
  exact mul_left_cancel₀ (h.fpdim_pos one).ne' (h1.trans (mul_one _).symm)

/-- A positive multiplicative real function is the Frobenius–Perron dimension. -/
theorem eq_fpdim (h : IsCongruenceData N dual one S d θ D γ) {f : I → ℝ} (hpos : ∀ x, 0 < f x)
    (hf : ∀ x y, f x * f y = ∑ z, (N x y z : ℝ) * f z) : f = h.fpdim := by
  have key : ∀ {f g : I → ℝ}, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
      (∀ x y, f x * f y = ∑ z, (N x y z : ℝ) * f z) →
      (∀ x y, g x * g y = ∑ z, (N x y z : ℝ) * g z) → ∀ x, f x ≤ g x := by
    intro f g hfpos hgpos hf hg x
    have hχ : ∀ x y, ((f x : ℝ) : ℂ) * (f y : ℂ) = ∑ z, (N x y z : ℂ) * ((f z : ℝ) : ℂ) := by
      intro x y
      rw [← Complex.ofReal_mul, hf x y, Complex.ofReal_sum]
      exact sum_congr rfl fun z _ => by push_cast; ring
    have := norm_le_of_mul_eq_sum hg hgpos hχ x
    rwa [Complex.norm_real, Real.norm_of_nonneg (hfpos x).le] at this
  funext x
  exact le_antisymm (key hpos h.fpdim_pos hf h.fpdim_mul x) (key h.fpdim_pos hpos h.fpdim_mul hf x)

/-- Dual labels have the same Frobenius–Perron dimension. -/
theorem fpdim_dual (h : IsCongruenceData N dual one S d θ D γ) (x : I) :
    h.fpdim (dual x) = h.fpdim x := by
  have h1 : (fun x => h.fpdim (dual x)) = h.fpdim := by
    refine h.eq_fpdim (fun x => h.fpdim_pos _) fun x y => ?_
    rw [h.fpdim_mul]
    rw [← Equiv.sum_comp h.pre.hdual.toPerm]
    refine sum_congr rfl fun z _ => ?_
    rw [Function.Involutive.coe_toPerm, h.N_dual]
  exact congrFun h1 x

/-- The sum of the Frobenius–Perron dimensions of the labels `y` whose product with `x`
contains `z`, with multiplicities, is the product of the dimensions of `x` and `z`. -/
theorem sum_N_mul_fpdim (h : IsCongruenceData N dual one S d θ D γ) (x z : I) :
    ∑ y, (N x y z : ℝ) * h.fpdim y = h.fpdim x * h.fpdim z := by
  rw [← h.fpdim_dual x, h.fpdim_mul]
  exact sum_congr rfl fun y _ => by rw [h.N_dual_left]

end IsCongruenceData

end ModularData
