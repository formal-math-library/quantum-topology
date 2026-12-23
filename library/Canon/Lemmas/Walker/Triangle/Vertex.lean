/-
The index of two Lagrangian subspaces at a vertex of the sweep.
-/
import Canon.Lemmas.Walker.Exchange.Families
import Canon.Lemmas.Walker.Turning.Average

/-!
# The index at a vertex

Two Lagrangian subspaces are given by unitary matrices `V` and `W` with the arguments `A` and `B` of
the determinants, in turns.  Their index is `A - B`, corrected by the sum of the arguments of the
eigenvalues of `1 - W⁻¹ V`.  It is constant while the common vectors of the two subspaces form a
continuous family.

At a vertex of the sweep one vector of the second subspace is turned.  If the two subspaces have one
common vector, but none after turns in the two directions, the index is the average of the indices
after these turns.

## Main results

* `ComparisonTheorems.Walker.isLocallyConstant_sub_phase`
* `ComparisonTheorems.Walker.eventually_sub_phase_eq`: the index near a point.
* `ComparisonTheorems.Walker.sub_phase_add_sub_phase`: the average.
-/

open Matrix Set
open scoped ComplexOrder Topology Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a quotient. -/
theorem unitaryDet_inv_mul {V W : unitaryGroup n ℂ} {x y : ℝ}
    (hV : unitaryDet V = Circle.exp (2 * π * x)) (hW : unitaryDet W = Circle.exp (2 * π * y)) :
    unitaryDet (W⁻¹ * V) = Circle.exp (2 * π * (x - y)) := by
  have h1 : ∀ U U' : unitaryGroup n ℂ, unitaryDet (U * U') = unitaryDet U * unitaryDet U' :=
    fun U U' => Subtype.ext (det_mul U.1 U'.1)
  have h2 : unitaryDet W * unitaryDet (W⁻¹ * V) = unitaryDet V := by
    rw [← h1, mul_inv_cancel_left]
  rw [mul_sub, Circle.exp_sub, ← hV, ← hW, ← h2, mul_div_cancel_left]

section Family

variable {S : Type*} [TopologicalSpace S] {V W : S → unitaryGroup n ℂ} (hV : Continuous V)
  (hW : Continuous W) {A B : S → ℝ} (hA : Continuous A) (hB : Continuous B)
  (hVA : ∀ p, unitaryDet (V p) = Circle.exp (2 * π * A p))
  (hWB : ∀ p, unitaryDet (W p) = Circle.exp (2 * π * B p))
include hV hW hA hB hVA hWB

/-- **The index is constant** while the projections to the common vectors form a continuous
family. -/
theorem isLocallyConstant_sub_phase {P : S → Matrix n n ℂ} (hP : Continuous P)
    (h : ∀ p, IsFixedProjection ((W p)⁻¹ * V p).1 (P p)) :
    IsLocallyConstant fun p => A p - B p - phase (1 - ((W p)⁻¹ * V p).1) / π := by
  have h1 := isLocallyConstant_index (U := fun p => (W p)⁻¹ * V p) (hW.inv.mul hV) hP h
    (hA.sub hB) fun p => unitaryDet_inv_mul (hVA p) (hWB p)
  simpa only [cornerAngle_eq (h _), neg_div, ← sub_eq_add_neg, Pi.sub_apply] using h1

/-- The index near a point at which the two subspaces have only the multiples of one common
vector. -/
theorem eventually_sub_phase_eq {c : S → n → ℂ} (hc : Continuous c)
    (hfix : ∀ p, ((W p)⁻¹ * V p).1 *ᵥ c p = c p) {p₀ : S} (hc₀ : c p₀ ≠ 0)
    (h : IsFixedProjection ((W p₀)⁻¹ * V p₀).1 (lineProjection (c p₀))) :
    ∀ᶠ p in 𝓝 p₀, A p - B p - phase (1 - ((W p)⁻¹ * V p).1) / π =
      A p₀ - B p₀ - phase (1 - ((W p₀)⁻¹ * V p₀).1) / π := by
  let M : S → Matrix n n ℂ := fun p =>
    (star (c p) ⬝ᵥ c p) • (((W p)⁻¹ * V p).1 - 1) + vecMulVec (c p) (star (c p))
  have hM : Continuous M := by
    have h1 : Continuous fun p => ((W p)⁻¹ * V p).1 := continuous_subtype_val.comp (hW.inv.mul hV)
    exact ((hc.star.dotProduct hc).smul (h1.sub continuous_const)).add
      (hc.matrix_vecMulVec hc.star)
  have hMc (p) (hp : c p ≠ 0) : M p =
      (star (c p) ⬝ᵥ c p) • (((W p)⁻¹ * V p).1 - 1 + lineProjection (c p)) := by
    rw [smul_add, lineProjection, smul_inv_smul₀ (mt dotProduct_star_self_eq_zero.1 hp)]
  let O : Set S := {p | c p ≠ 0 ∧ (M p).det ≠ 0}
  have hO : IsOpen O := (isOpen_ne_fun hc continuous_const).inter
    (isOpen_ne_fun hM.matrix_det continuous_const)
  have h0 : p₀ ∈ O := by
    refine ⟨hc₀, ?_⟩
    rw [hMc p₀ hc₀, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mt dotProduct_star_self_eq_zero.1 hc₀))
      ((Matrix.isUnit_iff_isUnit_det _).1 h.2.2.2).ne_zero
  have hfix' (p : O) : IsFixedProjection ((W p)⁻¹ * V p).1 (lineProjection (c p)) := by
    refine ⟨isHermitian_lineProjection _, lineProjection_mul_self _, ?_, ?_⟩
    · refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← mulVec_mulVec, lineProjection_mulVec, mulVec_smul, hfix]
    · have h1 := p.2.2
      rw [hMc p p.2.1, det_smul] at h1
      exact (Matrix.isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul h1).isUnit
  have h1 := (IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_sub_phase (S := O)
    (V := fun p => V p) (W := fun p => W p) (by fun_prop) (by fun_prop) (A := fun p => A p)
    (B := fun p => B p) (by fun_prop) (by fun_prop) (fun p => hVA p) (fun p => hWB p)
    (continuous_lineProjection (u := fun p : O => c p) (by fun_prop) fun p => p.2.1) hfix') ⟨p₀, h0⟩
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h1
  filter_upwards [h1, hO.mem_nhds h0] with p h2 h3
  exact h2 ⟨p, h3⟩ rfl

end Family

/-- A reflection does not move the vectors orthogonal to `d`. -/
theorem unitaryReflection_mulVec {d : n → ℂ} (hd : d ≠ 0) (z : Circle) {y : n → ℂ}
    (hy : star d ⬝ᵥ y = 0) : (unitaryReflection d hd z).1 *ᵥ y = y := by
  change complexReflection d z *ᵥ y = y
  rw [complexReflection, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hy]
  simp

/-- The inverse of a reflection. -/
theorem unitaryReflection_inv {d : n → ℂ} (hd : d ≠ 0) (t : ℝ) :
    (unitaryReflection d hd (Circle.exp (2 * π * t)))⁻¹ =
      unitaryReflection d hd (Circle.exp (2 * π * -t)) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  change complexReflection d _ * complexReflection d _ = 1
  rw [complexReflection_mul hd, ← Circle.coe_mul, ← Circle.exp_add, mul_neg, add_neg_cancel,
    Circle.exp_zero]
  simp [complexReflection]

section Vertex

variable {V W : unitaryGroup n ℂ} {c d : n → ℂ} (hc : c ≠ 0) (hfix : (W⁻¹ * V).1 *ᵥ c = c)
  (hd : d ≠ 0)
include hc hfix

/-- If two subspaces with a common vector have none after one vector of the second subspace is
turned, then they have no others than the multiples of one. -/
theorem isFixedProjection_of_unitaryReflection {z : Circle}
    (h : IsFixedProjection ((W * unitaryReflection d hd z)⁻¹ * V).1 0) :
    IsFixedProjection (W⁻¹ * V).1 (lineProjection c) ∧ star c ⬝ᵥ d ≠ 0 := by
  have h1 : ∀ y, (W⁻¹ * V).1 *ᵥ y = y → star d ⬝ᵥ y = 0 → y = 0 := fun y hy hdy => by
    have e1 : ((unitaryReflection d hd z)⁻¹ * (W⁻¹ * V)).1 *ᵥ y = y := by
      have e2 : (unitaryReflection d hd z)⁻¹.1 * (unitaryReflection d hd z).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (unitaryReflection d hd z))
      change ((unitaryReflection d hd z)⁻¹.1 * (W⁻¹ * V).1) *ᵥ y = y
      rw [← mulVec_mulVec, hy]
      nth_rw 1 [← unitaryReflection_mulVec hd z hdy]
      rw [mulVec_mulVec, e2, one_mulVec]
    rw [_root_.mul_inv_rev, mul_assoc] at h
    refine Matrix.mulVec_injective_iff_isUnit.2 h.2.2.2 ?_
    rw [add_zero, mulVec_zero, sub_mulVec, e1, one_mulVec, sub_self]
  have h2 : star d ⬝ᵥ c ≠ 0 := fun h0 => hc (h1 c hfix h0)
  refine ⟨(isFixedProjection_lineProjection_iff hfix).2 fun y hy => ⟨star d ⬝ᵥ y / star d ⬝ᵥ c, ?_⟩,
    fun h0 => h2 ?_⟩
  · refine sub_eq_zero.1 (h1 _ ?_ ?_)
    · rw [mulVec_sub, mulVec_smul, hy, hfix]
    · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h2, sub_self]
  · rw [star_dotProduct, h0, star_zero]

/-- **The index at a vertex** is the average of the indices after turns in the two directions. -/
theorem sub_phase_add_sub_phase {r₁ r₂ : ℝ} (h₁ : r₁ ∈ Ioo (-1) 0) (h₂ : r₂ ∈ Ioo 0 1)
    (h : IsFixedProjection
      ((W * unitaryReflection d hd (Circle.exp (2 * π * r₁)))⁻¹ * V).1 0) :
    (-r₁ - phase (1 - ((W * unitaryReflection d hd (Circle.exp (2 * π * r₁)))⁻¹ * V).1) / π) +
      (-r₂ - phase (1 - ((W * unitaryReflection d hd (Circle.exp (2 * π * r₂)))⁻¹ * V).1) / π) =
        2 * -(phase (1 - (W⁻¹ * V).1) / π) := by
  obtain ⟨h3, h4⟩ := isFixedProjection_of_unitaryReflection hc hfix hd h
  have h5 (r : ℝ) : (W * unitaryReflection d hd (Circle.exp (2 * π * r)))⁻¹ * V =
      unitaryReflection d hd (Circle.exp (2 * π * -r)) * (W⁻¹ * V) := by
    rw [_root_.mul_inv_rev, unitaryReflection_inv, mul_assoc]
  have h6 := add_cornerAngle_unitaryReflection_mul h3 hd h4 (t := -r₁)
    ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  have h7 := add_cornerAngle_unitaryReflection_mul_of_neg h3 hd h4 (t := -r₂)
    ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
  have h8 (t : ℝ) (ht : t ≠ 0) (ht' : |t| < 1) :
      IsFixedProjection (unitaryReflection d hd (Circle.exp (2 * π * t)) * (W⁻¹ * V)).1 0 := by
    refine isFixedProjection_unitaryReflection_mul h3 hd h4 fun h9 => ht ?_
    exact eq_of_exp_eq (s := t) (t := 0) (by rw [h9, mul_zero, Circle.exp_zero])
      (by simpa using ht')
  rw [cornerAngle_eq h3, cornerAngle_eq (h8 _ (by linarith [h₁.2]) (abs_lt.2
    ⟨by linarith [h₁.2], by linarith [h₁.1]⟩))] at h6
  rw [cornerAngle_eq h3, cornerAngle_eq (h8 _ (by linarith [h₂.1]) (abs_lt.2
    ⟨by linarith [h₂.2], by linarith [h₂.1]⟩))] at h7
  rw [h5, h5]
  simp only [neg_div] at h6 h7
  linarith

end Vertex

end ComparisonTheorems.Walker

end
