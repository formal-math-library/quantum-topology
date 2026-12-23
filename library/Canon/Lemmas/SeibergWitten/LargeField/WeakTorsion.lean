/-
The part of type `(0, 2)` of the curvature of a solution is bounded as a distribution.
-/
import Canon.Lemmas.SeibergWitten.LargeField.GradientBounds
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic

/-!
# The part of type `(0, 2)` of the curvature

Let `φ = α + β` be the spinor of a solution with the perturbation `r v - b` for large `r`.  The
component of its curvature along a field orthogonal to `v` is `r` times a product of `α` and `β`, so
it may be as large as `√r`.  But the Laplacian of `β` shows that it is a bounded function plus
derivatives of functions that are as small as `1 - |α|²`: it is bounded as a distribution.

## Main definitions

* `SeibergWitten.LargeField.HasSpinorBounds`: solutions with the expected pointwise bounds.
* `SeibergWitten.LargeField.IsWeaklyBounded`: functions of the solutions that are bounded up to
  derivatives of small functions.
* `SeibergWitten.LargeField.HasWeakProducts`: spinors whose products with `φ` are of this kind.

## Main results

* `SeibergWitten.LargeField.hasWeakProducts_covariantPath`: the derivatives of `φ` are such spinors.
* `SeibergWitten.LargeField.exists_spinorVector_eq_sum`: the part of type `(0, 2)`.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The adjoint of a multiplication from the left. -/
theorem inner_mul_eq_inner_star_mul (p a b : ℍ[ℝ]) : ⟪p * a, b⟫ = ⟪a, star p * b⟫ := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- Right multiplication by a quaternion is a similarity. -/
theorem inner_mul_mul_right (p q a : ℍ[ℝ]) : ⟪p * a, q * a⟫ = ‖a‖ ^ 2 * ⟪p, q⟫ := by
  rw [Quaternion.inner_def, star_mul, mul_assoc, ← mul_assoc a, Quaternion.self_mul_star,
    Quaternion.coe_mul_eq_smul, mul_smul_comm, Quaternion.re_smul,
    Quaternion.normSq_eq_norm_mul_self, ← sq, smul_eq_mul, Quaternion.inner_def]

/-- The units are orthonormal. -/
theorem re_pathUnit_mul_star (i j : Option (Fin 3)) :
    (pathUnit j * star (pathUnit i)).re = if j = i then 1 else 0 := by
  rcases i with _ | i <;> rcases j with _ | j
  · simp [pathUnit]
  · simp [pathUnit, imQ_re]
  · simp [pathUnit, imQ_re]
  · fin_cases i <;> fin_cases j <;>
      simp [pathUnit, Quaternion.re_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- Multiplication by `n` from the right is multiplication by `v`, up to the part `β`. -/
theorem mul_imQ_eq_add {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (v : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    φ * imQ n = imQ v * φ + (2 : ℝ) • (betaPart v n φ * imQ n) := by
  rw [betaPart, smul_mul_assoc, smul_smul, add_mul, mul_assoc (imQ v * φ),
    imQ_mul_self_of_dotProduct_self hn]
  norm_num

/-- The products of `β` with a field `q` that is orthogonal to `v`. The first one is the component
of the vector of the spinor along `q`. -/
theorem inner_betaPart_of_dotProduct_eq_zero {v n q : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hn : n ⬝ᵥ n = 1) (hqv : q ⬝ᵥ v = 0) (φ : ℍ[ℝ]) :
    spinorVector n φ ⬝ᵥ q = -2 * ⟪betaPart v n φ, imQ q * φ * imQ n⟫ ∧
      ⟪betaPart v n φ, imQ q * (imQ v * φ)⟫ = ⟪betaPart v n φ, imQ q * φ * imQ n⟫ := by
  have h1 : ⟪imQ q, imQ v⟫ = 0 := by
    simpa [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct,
      Fin.sum_univ_three] using hqv
  constructor
  · refine (sum_spinorVector_mul_eq n q φ).trans ?_
    rw [mul_imQ_eq_add hn v, inner_add_right, inner_mul_mul_right, h1, real_inner_smul_right,
      ← neg_eq_iff_eq_neg.2 (inner_mul_imQ n (imQ q * φ) (betaPart v n φ)), real_inner_comm]
    ring
  · have h2 : ⟪betaPart v n φ, imQ q * betaPart v n φ * imQ n⟫ = 0 := by
      rw [real_inner_comm, inner_mul_imQ, ← inner_neg_right, ← imQ_mul_betaPart hv hn,
        inner_mul_mul_right, h1, mul_zero]
    rw [mul_assoc _ _ (imQ n), mul_imQ_eq_add hn v, mul_add, inner_add_right, mul_smul_comm,
      real_inner_smul_right, ← mul_assoc _ (betaPart _ _ _), h2, mul_zero, add_zero]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

variable (he u v) in
/-- The difference of `|α|²` from its bound `1 + κ / r`. -/
def lengthDefect (κ r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℝ :=
  1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r

variable (he u v b) in
/-- The path `z` is a solution, and its spinor satisfies the pointwise bounds with the constant
`κ`. -/
structure HasSpinorBounds (κ r : ℝ) (z : ℝ → MonopoleFloer.Field Y) : Prop where
  isPath : IsPath he u v b r z
  one_le : 1 ≤ κ
  le : κ ≤ r
  one_div_le (t : ℝ) (y : Y) : 1 / r ≤ lengthDefect he u v κ r z t y
  norm_sq_betaPath_le (t : ℝ) (y : Y) :
    r * ‖betaPath he u v z t y‖ ^ 2 ≤ κ * lengthDefect he u v κ r z t y
  gradientNorm_sq_le (t : ℝ) (y : Y) :
    gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 / r ≤
      κ * lengthDefect he u v κ r z t y

variable {κ r : ℝ} {z : ℝ → MonopoleFloer.Field Y}

theorem HasSpinorBounds.nonneg (h : HasSpinorBounds he u v b κ r z) (t : ℝ) (y : Y) :
    0 ≤ lengthDefect he u v κ r z t y :=
  (one_div_nonneg.2 (zero_le_one.trans (h.one_le.trans h.le))).trans (h.one_div_le t y)

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hn hv1 in
/-- The sizes of the spinor, of its part `β` and of its products with the derivatives. -/
theorem HasSpinorBounds.bounds (h : HasSpinorBounds he u v b κ r z) (t : ℝ) (y : Y) :
    lengthDefect he u v κ r z t y ≤ 2 ∧ ‖(z t).2 y‖ ≤ 2 ∧
      |‖(z t).2 y‖ ^ 2 - 1| ≤ κ * lengthDefect he u v κ r z t y ∧
      ‖betaPath he u v z t y‖ ≤ κ * lengthDefect he u v κ r z t y ∧
      ‖betaPath he u v z t y‖ * gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤
        κ * lengthDefect he u v κ r z t y := by
  have h1 := h.one_div_le t y
  have h2 := h.norm_sq_betaPath_le t y
  have h3 := h.gradientNorm_sq_le t y
  have hκ := h.one_le
  have hr0 : 0 < r := zero_lt_one.trans_le (hκ.trans h.le)
  have h4 := norm_sq_spinor_eq (z := z) hn hv1 t y
  have h5 : lengthDefect he u v κ r z t y = 1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r := rfl
  have h6 : κ / r ≤ 1 := (div_le_one hr0).2 h.le
  have hm := h.nonneg t y
  set m := lengthDefect he u v κ r z t y
  set s := ‖betaPath he u v z t y‖
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  have h7 : s ^ 2 ≤ κ / r * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
    linarith
  have h8 : κ / r ≤ κ * m := by
    rw [div_eq_mul_one_div]
    gcongr
  have h9 : s ^ 2 ≤ m := h7.trans (mul_le_of_le_one_left hm h6)
  have h10 : m ≤ κ * m := le_mul_of_one_le_left hm hκ
  refine ⟨by linarith [sq_nonneg ‖alphaPath he u v z t y‖], ?_, ?_, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ zero_le_two |>.2
    linarith
  · have h11 : 0 ≤ κ / r := by positivity
    rw [abs_le]
    constructor <;> linarith [sq_nonneg s]
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h11 : G ^ 2 ≤ κ * m * r := (div_le_iff₀ hr0).1 h3
    calc (s * G) ^ 2 = s ^ 2 * G ^ 2 := mul_pow _ _ _
      _ ≤ κ / r * m * (κ * m * r) := mul_le_mul h7 h11 (sq_nonneg G) (by positivity)
      _ = (κ * m) ^ 2 := by field_simp

variable (he u v b) in
/-- The functions `F z` of the solutions `z` are bounded up to derivatives of functions that are as
small as `1 - |α|²`. -/
def IsWeaklyBounded (κ : ℝ) (F : (ℝ → MonopoleFloer.Field Y) → ℝ → Y → ℝ) : Prop :=
  ∃ C, ∀ r z, HasSpinorBounds he u v b κ r z → ∃ c : Option (Fin 3) → ℝ → Y → ℝ,
    (∀ i, IsSmoothFunctionFamily (c i)) ∧ ∀ t y,
      (∀ i, |c i t y| ≤ C * lengthDefect he u v κ r z t y) ∧
        |F z t y - ∑ i, pathDeriv e i (c i) t y| ≤ C

namespace IsWeaklyBounded

variable {F G : (ℝ → MonopoleFloer.Field Y) → ℝ → Y → ℝ}

/-- Bounded functions. -/
theorem of_abs_le (C : ℝ)
    (h : ∀ r z, HasSpinorBounds he u v b κ r z → ∀ t y, |F z t y| ≤ C) :
    IsWeaklyBounded he u v b κ F := by
  refine ⟨|C|, fun r z hz => ⟨fun _ _ _ => 0, fun _ => contMDiff_const,
    fun t y => ⟨fun _ => ?_, ?_⟩⟩⟩
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg C) (hz.nonneg t y)
  · simpa [pathDeriv_const] using (h r z hz t y).trans (le_abs_self C)

theorem add (hF : IsWeaklyBounded he u v b κ F) (hG : IsWeaklyBounded he u v b κ G) :
    IsWeaklyBounded he u v b κ fun z t y => F z t y + G z t y := by
  obtain ⟨K, hK⟩ := hF
  obtain ⟨L, hL⟩ := hG
  refine ⟨K + L, fun r z hz => ?_⟩
  obtain ⟨c, hc, hc'⟩ := hK r z hz
  obtain ⟨d, hd, hd'⟩ := hL r z hz
  refine ⟨fun i t y => c i t y + d i t y, fun i => (hc i).add (hd i), fun t y => ⟨fun i => ?_, ?_⟩⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((hc' t y).1 i) ((hd' t y).1 i))
  · simp only [pathDeriv_add (hc _) (hd _), Finset.sum_add_distrib]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hc' t y).2 (hd' t y).2)

/-- A bounded change. -/
theorem of_abs_sub_le (hF : IsWeaklyBounded he u v b κ F) (C : ℝ)
    (h : ∀ r z, HasSpinorBounds he u v b κ r z → ∀ t y, |G z t y - F z t y| ≤ C) :
    IsWeaklyBounded he u v b κ G := by
  simpa using hF.add (.of_abs_le (F := fun z t y => G z t y - F z t y) C h)

theorem const_mul (hF : IsWeaklyBounded he u v b κ F) (k : ℝ) :
    IsWeaklyBounded he u v b κ fun z t y => k * F z t y := by
  obtain ⟨K, hK⟩ := hF
  refine ⟨|k| * K, fun r z hz => ?_⟩
  obtain ⟨c, hc, hc'⟩ := hK r z hz
  refine ⟨fun i t y => k * c i t y, fun i => (hc i).const_smul k, fun t y => ⟨fun i => ?_, ?_⟩⟩
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hc' t y).1 i) (abs_nonneg k)
  · simp only [pathDeriv_const_mul k (hc _), ← Finset.mul_sum]
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc' t y).2 (abs_nonneg k)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (ℝ → MonopoleFloer.Field Y) → ℝ → Y → ℝ}
    (hF : ∀ i ∈ s, IsWeaklyBounded he u v b κ (F i)) :
    IsWeaklyBounded he u v b κ fun z t y => ∑ i ∈ s, F i z t y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_abs_le 0 fun r z hz t y => by simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- A derivative of a small function. -/
theorem pathDeriv (i : Option (Fin 3))
    (h : ∀ r z, HasSpinorBounds he u v b κ r z → IsSmoothFunctionFamily (F z)) (C : ℝ)
    (hC : ∀ r z, HasSpinorBounds he u v b κ r z → ∀ t y,
      |F z t y| ≤ C * lengthDefect he u v κ r z t y) :
    IsWeaklyBounded he u v b κ fun z => FurtherProofs.MonopoleKnot.pathDeriv e i (F z) := by
  refine ⟨|C|, fun r z hz => ⟨fun j t y => if j = i then F z t y else 0, fun j => ?_,
    fun t y => ⟨fun j => ?_, ?_⟩⟩⟩
  · by_cases hj : j = i
    · simpa [hj] using h r z hz
    · simp only [hj, if_false]
      exact contMDiff_const
  · have h1 := (hC r z hz t y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hz.nonneg t y))
    dsimp only
    split_ifs
    exacts [h1, abs_zero.trans_le ((abs_nonneg _).trans h1)]
  · rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp
    · simp [hj, pathDeriv_const]

end IsWeaklyBounded

/-- The derivatives of a function on `Y` are bounded. -/
theorem exists_abs_pathDeriv_const_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {s : Y → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (i : Option (Fin 3)) :
    ∃ K, ∀ t y, |pathDeriv e i (fun _ => s) t y| ≤ K := by
  obtain ⟨K, -, hK⟩ := exists_norm_le_of_isCompact (isCompact_singleton (x := (0 : ℝ)))
    fun _ : Unit => (isSmoothFunctionFamily_const (P := ℝ) hs).pathDeriv he i
  refine ⟨K, fun t y => ?_⟩
  cases i with
  | none => simpa [pathDeriv] using hK () 0 rfl y
  | some i => exact hK () 0 rfl y

variable [CompactSpace Y]

include hdir hn hv hv1 in
/-- The products with imaginary multiples of `φ n`. -/
theorem isWeaklyBounded_inner_of_re_eq_zero {q : Y → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hq0 : ∀ y, (q y).re = 0) (i : Option (Fin 3)) : IsWeaklyBounded he u v b κ fun z t y =>
      ⟪covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y,
        q y * (z t).2 y * imQ (direction he u y)⟫ := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ⟪q y, imQ (v y)⟫ :=
    contMDiff_bilin (innerSL ℝ) hq (imQCLM.contMDiff.comp hv)
  obtain ⟨K, hK⟩ := exists_abs_pathDeriv_const_le he hs i
  obtain ⟨L, hL0, hL⟩ := exists_norm_le_of_continuous
    fun _ : Unit => (contMDiff_unitDeriv (he := he) i hq).continuous
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_continuous fun _ : Unit => hq.continuous
  have hl {z : ℝ → MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothFamily z) :
      IsSmoothFunctionFamily fun t y => q y * (z t).2 y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const hq) hz.2
  have hr {z : ℝ → MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothFamily z) :
      IsSmoothFunctionFamily fun t y => (z t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hz.2
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have hi {z : ℝ → MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothFamily z) :
      IsSmoothFunctionFamily fun t y => ⟪q y * (z t).2 y, (z t).2 y * imQ (direction he u y)⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) (hl hz) (hr hz)
  have h1 : IsWeaklyBounded he u v b κ fun z => pathDeriv e i fun t y =>
      ⟪q y * (z t).2 y, (z t).2 y * imQ (direction he u y)⟫ - ⟪q y, imQ (v y)⟫ := by
    refine .pathDeriv i (fun r z hz => (hi hz.isPath.smooth).sub
      (isSmoothFunctionFamily_const hs)) (5 * (M * κ)) fun r z hz t y => ?_
    obtain ⟨-, h2, h3, h4, -⟩ := hz.bounds hn hv1 t y
    have h7 : |⟪q y, imQ (v y)⟫| ≤ M := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_imQ (hv1 y), mul_one]
      exact hM () y
    have h8 : |⟪q y * (z t).2 y, betaPart (v y) (direction he u y) ((z t).2 y) *
        imQ (direction he u y)⟫| ≤ M * 2 * (κ * lengthDefect he u v κ r z t y) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_mul, norm_mul, norm_imQ (hn y), mul_one]
      exact mul_le_mul (mul_le_mul (hM () y) h2 (norm_nonneg _) hM0) h4 (norm_nonneg _)
        (by positivity)
    rw [mul_imQ_eq_add (hn y) (v y), inner_add_right, real_inner_smul_right,
      inner_mul_mul_right, add_sub_right_comm, ← sub_one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    have h9 := mul_le_mul h3 h7 (abs_nonneg _) ((abs_nonneg _).trans h3)
    linarith
  refine (h1.const_mul (-1 / 2)).of_abs_sub_le (K + 4 * L) fun r z hz t y => ?_
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.isPath.smooth.2
  rw [pathDeriv_sub (hi hz.isPath.smooth) (isSmoothFunctionFamily_const hs),
    pathDeriv_inner (a := fun t => (z t).1) hdir hn i (hl hz.isPath.smooth) (hr hz.isPath.smooth),
    covariantPath_mul_left i hq hφ, covariantPath_mul_direction hdir hn i hφ]
  dsimp only
  set X := covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y
  have h2 : star (q y) = -q y := Quaternion.star_eq_neg.2 (hq0 y)
  have h3 : ⟪X, q y * (z t).2 y * imQ (direction he u y)⟫ =
      -⟪q y * (z t).2 y, X * imQ (direction he u y)⟫ := by
    rw [real_inner_comm, inner_mul_imQ]
  have h4 := abs_real_inner_le_norm (unitDeriv he i q y * (z t).2 y)
    ((z t).2 y * imQ (direction he u y))
  rw [norm_mul, norm_mul, norm_imQ (hn y), mul_one] at h4
  have h5 : ‖unitDeriv he i q y‖ * ‖(z t).2 y‖ * ‖(z t).2 y‖ ≤ L * 2 * 2 := by
    obtain ⟨-, h5, -⟩ := hz.bounds hn hv1 t y
    gcongr
    exact hL () y
  have h6 := hK t y
  rw [inner_add_left, inner_mul_eq_inner_star_mul (q y), h2, neg_mul, inner_neg_right, ← mul_assoc]
  rw [abs_le] at h4 h6 ⊢
  constructor <;> linarith

include hdir hn hv hv1 in
/-- **The products of the derivatives with the spinor** are weakly bounded. -/
theorem isWeaklyBounded_inner_mul_direction {q : Y → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (i : Option (Fin 3)) : IsWeaklyBounded he u v b κ fun z t y =>
      ⟪covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y,
        q y * (z t).2 y * imQ (direction he u y)⟫ := by
  have hp (j : Option (Fin 3)) := isWeaklyBounded_inner_of_re_eq_zero (he := he) (b := b) (κ := κ)
    hdir hn hv hv1 (q := fun y => (if j = i then q y else 0) -
      ⟪q y, 1⟫ • (pathUnit j * star (pathUnit i))) ?_ (fun y => ?_) j
  · refine (IsWeaklyBounded.sum Finset.univ fun j _ => hp j).of_abs_sub_le 0 fun r z hz t y => ?_
    have h1 : ∑ j, star (pathUnit j) *
        covariantPath he u (fun t => (z t).1) j (fun t => (z t).2) t y = 0 := by
      rw [Fintype.sum_option, covariantPath_none_spinor (hz.isPath.isPathAt t y)]
      simp [pathUnit, star_imQ]
    have h2 := congrArg (fun x => ⟪x, star (pathUnit i) * (z t).2 y * imQ (direction he u y)⟫) h1
    simp only [sum_inner, inner_zero_left, inner_mul_eq_inner_star_mul, star_star] at h2
    simp only [sub_mul, inner_sub_right, Finset.sum_sub_distrib, smul_mul_assoc, mul_assoc,
      real_inner_smul_right, ← Finset.mul_sum] at h2 ⊢
    rw [h2, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  · refine ContMDiff.sub ?_ ?_
    · split_ifs
      exacts [hq, contMDiff_const]
    · exact (contMDiff_bilin (innerSL ℝ) hq contMDiff_const).smul contMDiff_const
  · rw [Quaternion.re_sub, Quaternion.re_smul, re_pathUnit_mul_star]
    split_ifs <;> simp [Quaternion.inner_def]

variable (he u v b) in
/-- The products of `R z` with multiples of the spinors of the solutions `z` are weakly bounded. -/
def HasWeakProducts (κ : ℝ) (R : (ℝ → MonopoleFloer.Field Y) → ℝ → Y → ℍ[ℝ]) : Prop :=
  ∀ q : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q →
    IsWeaklyBounded he u v b κ (fun z t y => ⟪R z t y, q y * (z t).2 y⟫) ∧
    IsWeaklyBounded he u v b κ fun z t y => ⟪R z t y, q y * (z t).2 y * imQ (direction he u y)⟫

include hdir hn hv hv1 in
/-- **The products of the derivatives with the spinor** are weakly bounded. -/
theorem hasWeakProducts_covariantPath (i : Option (Fin 3)) : HasWeakProducts he u v b κ
    fun z => covariantPath he u (fun t => (z t).1) i fun t => (z t).2 := by
  refine fun q hq => ⟨?_, isWeaklyBounded_inner_mul_direction hdir hn hv hv1 hq i⟩
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_continuous fun _ : Unit => hq.continuous
  have h1 := isWeaklyBounded_inner_mul_direction (he := he) (b := b) (κ := κ) hdir hn hv hv1
    (q := fun y => q y * imQ (v y))
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq (imQCLM.contMDiff.comp hv)) i
  refine (h1.const_mul (-1)).of_abs_sub_le (2 * (M * (κ * 2))) fun r z hz t y => ?_
  obtain ⟨h2, -, -, -, h3⟩ := hz.bounds hn hv1 t y
  have h4 : q y * (z t).2 y = (2 : ℝ) • (q y * betaPath he u v z t y) -
      q y * imQ (v y) * (z t).2 y * imQ (direction he u y) := by
    rw [betaPath, betaPart, mul_smul_comm, smul_smul, mul_add]
    norm_num [mul_assoc]
  have h5 := abs_real_inner_le_norm (covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y)
    (q y * betaPath he u v z t y)
  have h6 : ‖covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y‖ *
      ‖betaPath he u v z t y‖ ≤ κ * 2 := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (norm_covariantPath_le i t y) (norm_nonneg _)).trans
      (h3.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hz.one_le)))
  rw [norm_mul, mul_left_comm] at h5
  dsimp only
  rw [h4, inner_sub_right, real_inner_smul_right, neg_one_mul, sub_neg_eq_add, sub_add_cancel,
    abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul (hM () y) h6 (by positivity) hM0))
    zero_le_two

namespace HasWeakProducts

variable {R S : (ℝ → MonopoleFloer.Field Y) → ℝ → Y → ℍ[ℝ]}

omit [CompactSpace Y] in
theorem add (hR : HasWeakProducts he u v b κ R) (hS : HasWeakProducts he u v b κ S) :
    HasWeakProducts he u v b κ fun z t y => R z t y + S z t y := by
  intro q hq
  simp only [inner_add_left]
  exact ⟨(hR q hq).1.add (hS q hq).1, (hR q hq).2.add (hS q hq).2⟩

omit [CompactSpace Y] in
theorem sum {ι : Type*} (s : Finset ι) {R : ι → (ℝ → MonopoleFloer.Field Y) → ℝ → Y → ℍ[ℝ]}
    (hR : ∀ i ∈ s, HasWeakProducts he u v b κ (R i)) :
    HasWeakProducts he u v b κ fun z t y => ∑ i ∈ s, R i z t y := by
  intro q hq
  simp only [sum_inner]
  exact ⟨.sum s fun i hi => (hR i hi q hq).1, .sum s fun i hi => (hR i hi q hq).2⟩

omit [CompactSpace Y] in
theorem mul_left (hR : HasWeakProducts he u v b κ R) {p : Y → ℍ[ℝ]}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p) :
    HasWeakProducts he u v b κ fun z t y => p y * R z t y := by
  intro q hq
  have h := hR (fun y => star (p y) * q y) (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (contMDiff_star_quaternion hp) hq)
  simpa only [inner_mul_eq_inner_star_mul, mul_assoc] using h

omit [CompactSpace Y] in
theorem smul (hR : HasWeakProducts he u v b κ R) {p : Y → ℝ}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p) : HasWeakProducts he u v b κ fun z t y => p y • R z t y := by
  simpa only [smul_mul_assoc, one_mul] using
    hR.mul_left (p := fun y => p y • (1 : ℍ[ℝ])) (hp.smul contMDiff_const)

include hn in
omit [CompactSpace Y] in
theorem mul_direction (hR : HasWeakProducts he u v b κ R) :
    HasWeakProducts he u v b κ fun z t y => R z t y * imQ (direction he u y) := by
  intro q hq
  have h := hR q hq
  simp only [inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self (hn _), mul_neg, mul_one,
    inner_neg_right, neg_neg] at h ⊢
  exact ⟨by simpa using h.2.const_mul (-1), h.1⟩

end HasWeakProducts

include hn hv1 in
/-- The spinor has bounded products with its multiples. -/
theorem hasWeakProducts_spinor : HasWeakProducts he u v b κ fun z t => (z t).2 := by
  intro q hq
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_continuous fun _ : Unit => hq.continuous
  have h1 (r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (hz : HasSpinorBounds he u v b κ r z) (t : ℝ)
      (y : Y) : ‖(z t).2 y‖ * (‖q y‖ * ‖(z t).2 y‖) ≤ 2 * (M * 2) := by
    obtain ⟨-, h2, -⟩ := hz.bounds hn hv1 t y
    gcongr
    exact hM () y
  refine ⟨.of_abs_le (2 * (M * 2)) fun r z hz t y => ?_,
    .of_abs_le (2 * (M * 2)) fun r z hz t y => ?_⟩
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul]
    exact h1 r z hz t y
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_mul, norm_imQ (hn y), mul_one]
    exact h1 r z hz t y

include hdir hn hv hv1 in
/-- The terms of lower order in the Laplacian of a solution have weakly bounded products. -/
theorem hasWeakProducts_laplacianRemainder (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    HasWeakProducts he u v b κ
      fun z => laplacianRemainder he u b (fun t => (z t).1) fun t => (z t).2 := by
  have hd (i : Option (Fin 3)) :=
    hasWeakProducts_covariantPath (he := he) (b := b) (κ := κ) hdir hn hv hv1 i
  have h0 := hasWeakProducts_spinor (he := he) (b := b) (κ := κ) hn hv1
  refine (HasWeakProducts.sum _ fun k _ => HasWeakProducts.mul_left
    (((HasWeakProducts.sum _ fun j _ => (hd (some j)).mul_left ?_).add
      (.sum _ fun m _ => (hd (some m)).smul ?_)).add (h0.mul_left ?_)) contMDiff_const).add
      (((h0.mul_left (imQCLM.contMDiff.comp hb)).mul_direction hn).smul contMDiff_const)
  · exact contMDiff_unitDeriv _ contMDiff_const
  · exact contMDiff_structureFunction he _ _ m
  · exact contMDiff_leftCurvature k

include hdir hn hv hv1 in
/-- The terms of lower order in the Laplacian of `β` have weakly bounded products. -/
theorem hasWeakProducts_partRemainder (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (s : ℝ) :
    HasWeakProducts he u v b κ
      fun z => partRemainder he u v b s (fun t => (z t).1) fun t => (z t).2 := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  have hR := hasWeakProducts_laplacianRemainder (he := he) (κ := κ) hdir hn hv hv1 hb
  refine (hR.smul contMDiff_const).add ((((hR.mul_left hV).mul_direction hn).add
    (HasWeakProducts.sum _ fun i _ => HasWeakProducts.mul_direction hn ?_)).smul contMDiff_const)
  exact ((hasWeakProducts_spinor hn hv1).mul_left
    (contMDiff_unitDeriv i (contMDiff_unitDeriv i hV))).add
      (((hasWeakProducts_covariantPath hdir hn hv hv1 i).mul_left
        (contMDiff_unitDeriv i hV)).smul contMDiff_const)

include hdir hn in
omit [CompactSpace Y] in
/-- **The identity of Green** for two paths of spinors. -/
theorem pathLaplacian_inner_sub {a : ℝ → Y → Fin 3 → ℝ} {f g : ℝ → Y → ℍ[ℝ]}
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) (t : ℝ) (y : Y) :
    pathLaplacian e (fun t y => ⟪f t y, g t y⟫) t y -
      2 * ∑ i, pathDeriv e i (fun t y => ⟪f t y, covariantPath he u a i g t y⟫) t y =
      ⟪covariantLaplacian he u a f t y, g t y⟫ - ⟪f t y, covariantLaplacian he u a g t y⟫ := by
  rw [pathLaplacian, covariantLaplacian, covariantLaplacian, sum_inner, inner_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf' := isSmoothFunctionFamily_covariantPath hdir ha i hf
  have hg' := isSmoothFunctionFamily_covariantPath hdir ha i hg
  have h1 : IsSmoothFunctionFamily fun t y => ⟪covariantPath he u a i f t y, g t y⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) hf' hg
  have h2 : IsSmoothFunctionFamily fun t y => ⟪f t y, covariantPath he u a i g t y⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) hf hg'
  rw [pathDeriv_inner (a := a) hdir hn i hf hg, pathDeriv_add h1 h2,
    pathDeriv_inner (a := a) hdir hn i hf' hg, pathDeriv_inner (a := a) hdir hn i hf hg']
  ring

include hdir hn hv hv1 hb in
/-- The solutions with a bounded spinor and a curvature of the size `r` satisfy the bounds. -/
theorem exists_hasSpinorBounds [T2Space Y] (L : ℝ) : ∃ κ, 1 ≤ κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y, gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
    (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ L * r) →
      HasSpinorBounds he u v b κ r z := by
  obtain ⟨κ₁, hκ₁, h1⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨κ₂, hκ₂, h2⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  obtain ⟨κ₃, hκ₃, h3⟩ := exists_gradientNorm_sq_spinor_le (W := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn)
    (isCompact_singleton (x := 0)) (isSmoothFunctionFamily_const hv) (fun _ => hv1)
    (isSmoothFunctionFamily_const hb) (abs_nonneg L)
  refine ⟨1 + κ₁ + κ₂ + κ₃, by linarith, fun r hr z B hz hB hG hF => ?_⟩
  have hr0 : 0 < r := by linarith
  set κ := 1 + κ₁ + κ₂ + κ₃
  have h4 (t : ℝ) (y : Y) : 1 / r ≤ lengthDefect he u v κ r z t y := by
    have h5 := h1 r hr0 z B hz hB t y
    have h6 := norm_sq_spinor_eq (z := z) hn hv1 t y
    have h7 : (1 + κ₁) / r ≤ κ / r := by gcongr; linarith
    rw [add_div] at h7
    rw [lengthDefect]
    linarith [sq_nonneg ‖betaPath he u v z t y‖]
  have h5 {c : ℝ} (hc : 0 ≤ c) (hcκ : c ≤ κ) (t : ℝ) (y : Y) :
      c * (1 - ‖alphaPath he u v z t y‖ ^ 2 + c / r) ≤ κ * lengthDefect he u v κ r z t y :=
    (mul_le_mul_of_nonneg_left (by rw [lengthDefect]; gcongr) hc).trans
      (mul_le_mul_of_nonneg_right hcκ ((one_div_pos.2 hr0).le.trans (h4 t y)))
  exact {
    isPath := hz
    one_le := by linarith
    le := hr
    one_div_le := h4
    norm_sq_betaPath_le := fun t y => (h2 r (by linarith) z B hz hB t y).trans
      (h5 hκ₂.le (by linarith) t y)
    gradientNorm_sq_le := fun t y => (h3 0 rfl r (by linarith) z B hz hB hG
      (fun t y k => (hF t y k).trans (by gcongr; exact le_abs_self L)) t y).trans
        (h5 hκ₃.le (by linarith) t y) }

include hdir hn hv hv1 in
omit [CompactSpace Y] in
/-- The identity of Green for `β` and `q φ n`, where `q` is orthogonal to `v`. -/
theorem inner_covariantLaplacian_betaPath_sub {q : Y → Fin 3 → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q) {t : ℝ} {y : Y} (hqv : q y ⬝ᵥ v y = 0)
    (hz : IsPathAt he u v b r z t y) :
    ⟪covariantLaplacian he u (fun t => (z t).1) (betaPath he u v z) t y,
      imQ (q y) * (z t).2 y * imQ (direction he u y)⟫ - ⟪betaPath he u v z t y,
        covariantLaplacian he u (fun t => (z t).1)
          (fun t y => imQ (q y) * (z t).2 y * imQ (direction he u y)) t y⟫ =
      r * ⟪betaPath he u v z t y, imQ (q y) * (z t).2 y * imQ (direction he u y)⟫ +
        ⟪partRemainder he u v b 1 (fun t => (z t).1) (fun t => (z t).2) t y,
          imQ (q y) * (z t).2 y * imQ (direction he u y)⟫ - ⟪betaPath he u v z t y,
            partRemainder he u q b 1 (fun t => (z t).1) (fun t => (z t).2) t y -
              partRemainder he u q b (-1) (fun t => (z t).1) (fun t => (z t).2) t y⟫ := by
  have h1 : betaPath he u v z = fun t y => (1 / 2 : ℝ) • (z t).2 y +
      (1 / 2 : ℝ) • (imQ (v y) * (z t).2 y * imQ (direction he u y)) := by
    funext t y
    rw [betaPath, betaPart, smul_add]
  have h2 := covariantLaplacian_part_eq hdir hn hv hv1 (one_pow 2) hz
  rw [← h1, ← congrFun (congrFun h1 t) y] at h2
  have hN := imQ_mul_self_of_dotProduct_self (hn y)
  have h3 : covariantLaplacian he u (fun t => (z t).1)
      (fun t y => imQ (q y) * (z t).2 y * imQ (direction he u y)) t y =
      (r / 2) • (‖(z t).2 y‖ ^ 2 • (imQ (q y) * (z t).2 y * imQ (direction he u y)) -
        imQ (q y) * (imQ (v y) * (z t).2 y)) +
      (partRemainder he u q b 1 (fun t => (z t).1) (fun t => (z t).2) t y -
        partRemainder he u q b (-1) (fun t => (z t).1) (fun t => (z t).2) t y) := by
    have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
    have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
    rw [covariantLaplacian_mul_mul hdir hn hq ha hφ, covariantLaplacian_eq hdir hn hz]
    simp only [partRemainder, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc, hN, mul_neg, mul_one]
    module
  have h4 : ⟪betaPath he u v z t y, imQ (q y) * (imQ (v y) * (z t).2 y)⟫ =
      ⟪betaPath he u v z t y, imQ (q y) * (z t).2 y * imQ (direction he u y)⟫ :=
    (inner_betaPart_of_dotProduct_eq_zero (hv1 y) (hn y) hqv ((z t).2 y)).2
  rw [h2, h3, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_right _ (_ • _), real_inner_smul_right, h4]
  ring

include hdir hn hv hv1 hb in
/-- **The part of type `(0, 2)`** of the curvature is a bounded function plus derivatives of
functions that are as small as `1 - |α|²`. -/
theorem exists_spinorVector_eq_sum [T2Space Y] {q : Y → Fin 3 → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hqv : ∀ y, q y ⬝ᵥ v y = 0) (L : ℝ) :
    ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
      (∀ t y, gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
      (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ L * r) →
      ∃ (a : ℝ → Y → ℝ) (c : Option (Fin 3) → ℝ → Y → ℝ), IsSmoothFunctionFamily a ∧
        (∀ i, IsSmoothFunctionFamily (c i)) ∧ ∀ t y,
          let m := 1 - ‖alphaPath he u v z t y‖ ^ 2 + K / r
          |a t y| ≤ K * m ∧ (∀ i, |c i t y| ≤ K * m) ∧
          |r * (spinorVector (direction he u y) ((z t).2 y) ⬝ᵥ q y) -
            ∑ i, pathDeriv e i (pathDeriv e i a) t y - ∑ i, pathDeriv e i (c i) t y| ≤ K := by
  have hQ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (q y) := imQCLM.contMDiff.comp hq
  obtain ⟨κ, hκ, hS⟩ := exists_hasSpinorBounds (he := he) hdir hn hv hv1 hb L
  obtain ⟨C, hC⟩ := (hasWeakProducts_partRemainder (he := he) (κ := κ) hdir hn hv hv1 hb 1 _ hQ).2
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_continuous fun _ : Unit => hQ.continuous
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_of_continuous
    fun i : Option (Fin 3) => (contMDiff_unitDeriv (he := he) i hQ).continuous
  choose P hP0 hP using fun s => (isLowerOrderOn_partRemainder (W := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn)
    (isCompact_singleton (x := 0)) (isSmoothFunctionFamily_const hq)
    (isSmoothFunctionFamily_const hb) s).bound 0
  have hP1 := add_nonneg (hP0 1) (hP0 (-1))
  set K := κ + 8 * (D * κ) + 4 * (M * κ) + 2 * |C| + 24 * ((P 1 + P (-1)) * κ) with hK
  have hκK : κ ≤ K := by
    have : 0 ≤ 8 * (D * κ) + 4 * (M * κ) + 2 * |C| + 24 * ((P 1 + P (-1)) * κ) := by positivity
    linarith
  refine ⟨K, by linarith, fun r hr z B hz hB hG hF => ?_⟩
  have hz' := hS r (hκK.trans hr) z B hz hB hG hF
  obtain ⟨c, hc, hc'⟩ := hC r z hz'
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hβ : IsSmoothFunctionFamily (betaPath he u v z) :=
    isSmoothFunctionFamily_betaPath hdir hv hz.smooth
  have hQφ : IsSmoothFunctionFamily fun t y => imQ (q y) * (z t).2 y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_const hQ)
      hφ
  set T : ℝ → Y → ℍ[ℝ] := fun t y => imQ (q y) * (z t).2 y * imQ (direction he u y) with hTdef
  have hT : IsSmoothFunctionFamily T :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hQφ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have hβT : IsSmoothFunctionFamily fun t y => ⟪betaPath he u v z t y, T t y⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) hβ hT
  have hβT' (i : Option (Fin 3)) : IsSmoothFunctionFamily fun t y =>
      ⟪betaPath he u v z t y, covariantPath he u (fun t => (z t).1) i T t y⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) hβ (isSmoothFunctionFamily_covariantPath hdir ha i hT)
  refine ⟨_, _, hβT.const_smul (-2), fun i => ((hβT' i).const_smul 4).add ((hc i).const_smul 2),
    fun t y => ?_⟩
  obtain ⟨h1, h2, -, h3, h4⟩ := hz'.bounds hn hv1 t y
  obtain ⟨h5, h6⟩ := hc' t y
  have hm := hz'.nonneg t y
  have hmK : lengthDefect he u v κ r z t y ≤ 1 - ‖alphaPath he u v z t y‖ ^ 2 + K / r := by
    rw [lengthDefect]
    gcongr
    linarith
  set m := lengthDefect he u v κ r z t y
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  have hKm {x : ℝ} (hx : x ≤ K * m) : x ≤ K * (1 - ‖alphaPath he u v z t y‖ ^ 2 + K / r) :=
    hx.trans (mul_le_mul_of_nonneg_left hmK (by linarith))
  have p1 : 0 ≤ κ * m := by positivity
  have p2 : 0 ≤ D * (κ * m) := by positivity
  have p3 : 0 ≤ M * (κ * m) := by positivity
  have p4 : 0 ≤ |C| * m := by positivity
  have p5 : 0 ≤ (P 1 + P (-1)) * (κ * m) := by positivity
  simp only [smul_eq_mul]
  refine ⟨hKm ?_, fun i => hKm ?_, ?_⟩
  · have k1 := abs_real_inner_le_norm (betaPath he u v z t y) (T t y)
    rw [hTdef, norm_mul, norm_mul, norm_imQ (hn y), mul_one] at k1
    have k2 := mul_le_mul h3 (mul_le_mul (hM () y) h2 (norm_nonneg _) hM0) (by positivity) p1
    rw [abs_mul, abs_neg, abs_two, hK]
    linarith
  · have k1 : ‖covariantPath he u (fun t => (z t).1) i T t y‖ ≤ D * 2 + M * G := by
      rw [covariantPath_mul_direction hdir hn i hQφ, covariantPath_mul_left i hQ hφ, norm_mul,
        norm_imQ (hn y), mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (hD i y) h2 (norm_nonneg _) hD0)
        (mul_le_mul (hM () y) (norm_covariantPath_le i t y) (norm_nonneg _) hM0)
    have k2 := (abs_real_inner_le_norm (betaPath he u v z t y) _).trans
      (mul_le_mul_of_nonneg_left k1 (norm_nonneg _))
    have k3 := mul_le_mul_of_nonneg_left h3 hD0
    have k4 := mul_le_mul_of_nonneg_left h4 hM0
    have k5 := (h5 i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hm)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_of_pos (zero_lt_four (α := ℝ)), hK]
    linarith
  · have k1 := pathLaplacian_const_mul he hβT (-2) t y
    have k2 (i : Option (Fin 3)) := congrFun (congrFun (pathDeriv_add (e := e)
      ((hβT' i).const_smul 4) ((hc i).const_smul 2) i) t) y
    simp only [smul_eq_mul, pathDeriv_const_mul _ (hβT' _), pathDeriv_const_mul _ (hc _)] at k2
    have k3 : spinorVector (direction he u y) ((z t).2 y) ⬝ᵥ q y =
        -2 * ⟪betaPath he u v z t y, T t y⟫ :=
      (inner_betaPart_of_dotProduct_eq_zero (hv1 y) (hn y) (hqv y) ((z t).2 y)).1
    have k4 := pathLaplacian_inner_sub hdir hn ha hβ hT t y
    rw [inner_covariantLaplacian_betaPath_sub hdir hn hv hv1 hq (hqv y) (hz.isPathAt t y)] at k4
    have k5 (s : ℝ) : ‖partRemainder he u q b s (fun t => (z t).1) (fun t => (z t).2) t y‖ ≤
        P s * (2 + 4 * G) :=
      (hP s 0 rfl _ _ ha hφ t y).trans (mul_le_mul_of_nonneg_left
        ((jetSize_one_le t y).trans (by linarith)) (hP0 s))
    have k6 := (norm_sub_le _ _).trans (add_le_add (k5 1) (k5 (-1)))
    have k7 := (abs_real_inner_le_norm (betaPath he u v z t y) _).trans
      (mul_le_mul_of_nonneg_left k6 (norm_nonneg _))
    have k8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hκ)) hP1
    have k9 := mul_le_mul_of_nonneg_left h3 hP1
    have k10 := mul_le_mul_of_nonneg_left h4 hP1
    have k11 : 0 ≤ κ + 8 * (D * κ) + 4 * (M * κ) := by positivity
    rw [pathLaplacian] at k1
    simp only [k1, k2, k3, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only at h6
    rw [abs_le] at h6 k7 ⊢
    constructor <;> linarith [le_abs_self C]

end SeibergWitten.LargeField
