import Canon.Lemmas.ModularData.Unitary

/-!
# Complex characters of a fusion rule with a positive dimension function

Let `N` be a commutative fusion rule with Frobenius reciprocity on a finite label set `I`, and
let `δ : I → ℝ` be a positive multiplicative function (a dimension function).  A complex
function `χ` that is multiplicative for `N` is bounded by `δ` in absolute value
(`norm_le_of_mul_eq_sum`), and the labels on which the bound is attained, or on which `χ`
takes the value `δ`, are closed under the fusion rule (`isFusionClosed_norm_eq`,
`isFusionClosed_eq`).
-/

namespace ModularData

open Finset
open scoped ComplexConjugate

/-- A set of labels that contains the unit label and is closed under the duality and under
the fusion rule: the classes of the simple objects of a fusion subcategory. -/
structure IsFusionClosed {I : Type*} (N : I → I → I → ℕ) (dual : I → I) (one : I)
    (P : I → Prop) : Prop where
  /-- The unit label belongs to the set. -/
  one_mem : P one
  /-- The set is closed under the duality. -/
  dual_mem : ∀ x, P x → P (dual x)
  /-- The set is closed under the fusion rule. -/
  mul_mem : ∀ x y z, P x → P y → N x y z ≠ 0 → P z

variable {I : Type*} [Fintype I]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {δ : I → ℝ} {χ : I → ℂ}

/-- The absolute value of a product of two values of a multiplicative function is at most the
sum of the absolute values of the values at the labels of the product, with multiplicities. -/
private theorem norm_mul_norm_le_sum
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (x y : I) :
    ‖χ x‖ * ‖χ y‖ ≤ ∑ z, (N x y z : ℝ) * ‖χ z‖ := by
  rw [← norm_mul, hχ x y]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
  rw [norm_mul, Complex.norm_natCast]

/-- A complex multiplicative function is bounded in absolute value by a positive
multiplicative function. -/
theorem norm_le_of_mul_eq_sum
    (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (x : I) :
    ‖χ x‖ ≤ δ x := by
  obtain ⟨y₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun y => ‖χ y‖ / δ y) ⟨x, Finset.mem_univ x⟩
  have hbound : ∀ z, ‖χ z‖ ≤ ‖χ y₀‖ / δ y₀ * δ z := fun z => by
    have h := hmax z (Finset.mem_univ z)
    rwa [div_le_iff₀ (hδpos z)] at h
  have hkey : ‖χ x‖ * ‖χ y₀‖ ≤ δ x * ‖χ y₀‖ :=
    calc ‖χ x‖ * ‖χ y₀‖ ≤ ∑ z, (N x y₀ z : ℝ) * ‖χ z‖ := norm_mul_norm_le_sum hχ x y₀
      _ ≤ ∑ z, (N x y₀ z : ℝ) * (‖χ y₀‖ / δ y₀ * δ z) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hbound z) (Nat.cast_nonneg _)
      _ = ‖χ y₀‖ / δ y₀ * ∑ z, (N x y₀ z : ℝ) * δ z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      _ = δ x * ‖χ y₀‖ := by
        rw [← hδ x y₀]
        field_simp [(hδpos y₀).ne']
  rcases (norm_nonneg (χ y₀)).eq_or_lt with h0 | hpos
  · have h := hbound x
    rw [← h0, zero_div, zero_mul] at h
    exact h.trans (hδpos x).le
  · exact le_of_mul_le_mul_right hkey hpos

/-- If the bound `‖χ‖ ≤ δ` is attained at `x` and at `y`, it is attained at every label that
occurs in their product. -/
theorem norm_eq_of_norm_eq_of_ne_zero
    (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) {x y z : I}
    (hx : ‖χ x‖ = δ x) (hy : ‖χ y‖ = δ y) (hz : N x y z ≠ 0) :
    ‖χ z‖ = δ z := by
  have hterm : ∀ w ∈ Finset.univ, (N x y w : ℝ) * ‖χ w‖ ≤ (N x y w : ℝ) * δ w := fun w _ =>
    mul_le_mul_of_nonneg_left (norm_le_of_mul_eq_sum hδ hδpos hχ w) (Nat.cast_nonneg _)
  have hsum : ∑ w, (N x y w : ℝ) * ‖χ w‖ = ∑ w, (N x y w : ℝ) * δ w := by
    refine le_antisymm (Finset.sum_le_sum hterm) ?_
    rw [← hδ x y, ← hx, ← hy]
    exact norm_mul_norm_le_sum hχ x y
  have h := (Finset.sum_eq_sum_iff_of_le hterm).mp hsum z (Finset.mem_univ z)
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hz) h

/-- A complex number whose absolute value is at most its real part is real. -/
private theorem eq_ofReal_of_norm_le_of_re_eq {w : ℂ} {a : ℝ} (hle : ‖w‖ ≤ a)
    (hre : w.re = a) : w = a := by
  have him : w.im = 0 := by
    have h1 : ‖w‖ ^ 2 - w.re ^ 2 = w.im ^ 2 := Complex.sq_norm_sub_sq_re w
    have h2 : ‖w‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hle 2
    rw [hre] at h1
    have h3 : w.im ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-- If the product of the values of `χ` at `x` and `y` is the product of the values of `δ`,
then `χ` takes the value `δ` at every label that occurs in the product of `x` and `y`. -/
theorem eq_of_mul_eq_ofReal
    (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) {x y z : I}
    (hxy : χ x * χ y = ((δ x * δ y : ℝ) : ℂ)) (hz : N x y z ≠ 0) :
    χ z = δ z := by
  have hle : ∀ w, ‖χ w‖ ≤ δ w := norm_le_of_mul_eq_sum hδ hδpos hχ
  have hterm : ∀ w ∈ Finset.univ, (N x y w : ℝ) * (χ w).re ≤ (N x y w : ℝ) * δ w := fun w _ =>
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hle w)) (Nat.cast_nonneg _)
  have hsum : ∑ w, (N x y w : ℝ) * (χ w).re = ∑ w, (N x y w : ℝ) * δ w := by
    rw [← hδ x y]
    have h := congrArg Complex.re (hχ x y)
    rw [hxy, Complex.ofReal_re, Complex.re_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have h := (Finset.sum_eq_sum_iff_of_le hterm).mp hsum z (Finset.mem_univ z)
  exact eq_ofReal_of_norm_le_of_re_eq (hle z) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hz) h)

/-- If `χ` takes the value `δ` at `x` and at `y`, it takes the value `δ` at every label that
occurs in their product. -/
theorem eq_of_eq_of_ne_zero
    (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) {x y z : I}
    (hx : χ x = δ x) (hy : χ y = δ y) (hz : N x y z ≠ 0) :
    χ z = δ z :=
  eq_of_mul_eq_ofReal hδ hδpos hχ (by rw [hx, hy, Complex.ofReal_mul]) hz

omit [Fintype I] in
/-- A function with value `1` at the unit label is not zero. -/
private theorem ne_zero_of_apply_one (hχ1 : χ one = 1) : χ ≠ 0 := fun h => by
  rw [h, Pi.zero_apply] at hχ1
  exact zero_ne_one hχ1

/-- The labels at which the bound `‖χ‖ ≤ δ` is attained are closed under the fusion rule. -/
theorem isFusionClosed_norm_eq
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hδ1 : δ one = 1) (hδdual : ∀ x, δ (dual x) = δ x)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ1 : χ one = 1) :
    IsFusionClosed N dual one fun x => ‖χ x‖ = δ x where
  one_mem := by rw [hχ1, hδ1, norm_one]
  dual_mem x hx := by
    rw [← conj_apply_eq_apply_dual hdual hfrob hcomm hχ (ne_zero_of_apply_one hχ1) x,
      Complex.norm_conj, hx, hδdual]
  mul_mem _ _ _ hx hy hz := norm_eq_of_norm_eq_of_ne_zero hδ hδpos hχ hx hy hz

/-- The labels at which `χ` takes the value `δ` are closed under the fusion rule. -/
theorem isFusionClosed_eq
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hδ1 : δ one = 1) (hδdual : ∀ x, δ (dual x) = δ x)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ1 : χ one = 1) :
    IsFusionClosed N dual one fun x => χ x = δ x where
  one_mem := by rw [hχ1, hδ1, Complex.ofReal_one]
  dual_mem x hx := by
    rw [← conj_apply_eq_apply_dual hdual hfrob hcomm hχ (ne_zero_of_apply_one hχ1) x, hx,
      Complex.conj_ofReal, hδdual]
  mul_mem _ _ _ hx hy hz := eq_of_eq_of_ne_zero hδ hδpos hχ hx hy hz

/-- The product of the values of a nonzero multiplicative function at a label and at its dual
is the square of the absolute value. -/
private theorem mul_apply_dual_eq_norm_sq
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ0 : χ ≠ 0) (x : I) :
    χ x * χ (dual x) = ((‖χ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← conj_apply_eq_apply_dual hdual hfrob hcomm hχ hχ0 x, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- The codegree of a nonzero complex multiplicative function is the sum of the squares of
the absolute values of its values. -/
theorem sum_mul_dual_eq_sum_norm_sq
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ0 : χ ≠ 0) :
    ∑ x, χ x * χ (dual x) = ((∑ x, ‖χ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => mul_apply_dual_eq_norm_sq hdual hfrob hcomm hχ hχ0 x

/-- If the squares of the absolute values of `χ` and the squares of `δ` have the same sum,
the bound `‖χ‖ ≤ δ` is attained everywhere. -/
theorem forall_norm_eq_of_sum_eq
    (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z)
    (hsum : ∑ x, ‖χ x‖ ^ 2 = ∑ x, δ x ^ 2) (x : I) :
    ‖χ x‖ = δ x := by
  have hterm : ∀ w ∈ Finset.univ, ‖χ w‖ ^ 2 ≤ δ w ^ 2 := fun w _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_mul_eq_sum hδ hδpos hχ w) 2
  have h := (Finset.sum_eq_sum_iff_of_le hterm).mp hsum x (Finset.mem_univ x)
  exact (pow_left_inj₀ (norm_nonneg _) (hδpos x).le two_ne_zero).mp h

/-- If the bound `‖χ‖ ≤ δ` is attained everywhere and `χ` takes the value `δ` at the unit
label only, every label has dimension one. -/
theorem forall_eq_one_of_forall_norm_eq
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hδ : ∀ x y, δ x * δ y = ∑ z, (N x y z : ℝ) * δ z) (hδpos : ∀ x, 0 < δ x)
    (hδ1 : δ one = 1) (hδdual : ∀ x, δ (dual x) = δ x)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ1 : χ one = 1)
    (hnorm : ∀ x, ‖χ x‖ = δ x) (hker : ∀ x, χ x = δ x → x = one) (x : I) :
    δ x = 1 := by
  classical
  have hxy : χ x * χ (dual x) = ((δ x * δ (dual x) : ℝ) : ℂ) := by
    rw [mul_apply_dual_eq_norm_sq hdual hfrob hcomm hχ (ne_zero_of_apply_one hχ1) x, hnorm,
      hδdual, sq]
  have hzero : ∀ z, z ≠ one → N x (dual x) z = 0 := fun z hz => by
    by_contra hN
    exact hz (hker z (eq_of_mul_eq_ofReal hδ hδpos hχ hxy hN))
  have hsq : δ x * δ x = 1 := by
    have h := hδ x (dual x)
    rw [hδdual, Finset.sum_eq_single one (fun z _ hz => by rw [hzero z hz, Nat.cast_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ one) h), hN1, hδ1, Nat.cast_one, mul_one] at h
    exact h
  nlinarith [hδpos x]

end ModularData
