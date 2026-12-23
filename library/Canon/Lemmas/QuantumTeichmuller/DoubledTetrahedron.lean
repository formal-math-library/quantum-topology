import Canon.Lemmas.QuantumTeichmuller.ConeSign
import Canon.Manifold.Orientation.Sphere
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities

/-!
# The double of a tetrahedron in the three-sphere

Two tetrahedra glued along their boundaries, with any of their vertices cut off, embed in the
three-sphere.  In the barycentric coordinates at the vertices `1`, `2`, `3` the first half has at
its barycentre the local sign `1` and the second `-1`.

## Main results

* `QuantumTeichmuller.DoubledTetrahedron.halfMap_hasLocalSign`.
-/

noncomputable section

open Filter MeasureTheory TuraevViro
open scoped Manifold Topology

namespace QuantumTeichmuller.DoubledTetrahedron

/-- The height of the double above the common boundary: the product of the coordinates. -/
def height (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 1 * x 2 * x 3

/-- The point of `ℝ⁴` of a point of one half of the double. -/
def liftPoint (t : Fin 2) (x : Fin 4 → ℝ) : (EuclideanSpace ℝ (Fin 4)) :=
  WithLp.toLp 2 fun i => x i - 1 / 4 + ![1, -1] t * height x

theorem liftPoint_ne_zero (t : Fin 2) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    liftPoint t x ≠ 0 := by
  intro h
  have hc : ∀ i, x i - 1 / 4 + ![1, -1] t * height x = 0 := fun i =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have := hc 0; have := hc 1; have := hc 2; have := hc 3
  have e : ∀ i, x i = 1 / 4 := fun i => by linarith [hc i]
  fin_cases t <;> simp [height, e] at *

theorem height_le {x x' : Fin 4 → ℝ} (hx' : ∀ i, 0 ≤ x' i) (hs : ∑ i, x' i = 1) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : ∀ i, x i = (1 - a) * (1 / 4) + a * x' i) :
    height x' ≤ height x := by
  have g : ∀ i, 0 ≤ x i := fun i => by rw [hx]; nlinarith [hx' i]
  have hP : height x' ≤ (1 / 4) ^ (4 : ℕ) := by
    rw [Fin.sum_univ_four] at hs
    have h := Real.geom_mean_le_arith_mean4_weighted (w₁ := 1/4) (w₂ := 1/4) (w₃ := 1/4)
      (w₄ := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hx' 0) (hx' 1) (hx' 2) (hx' 3) (by norm_num)
    rw [← Real.mul_rpow (hx' 0) (hx' 1), ← Real.mul_rpow (mul_nonneg (hx' 0) (hx' 1)) (hx' 2),
      ← Real.mul_rpow (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3)] at h
    have h4 := pow_le_pow_left₀ (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3)) _) h 4
    rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul
      (mul_nonneg (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3))] at h4
    norm_num at h4
    calc height x' ≤ (1/4 * x' 0 + 1/4 * x' 1 + 1/4 * x' 2 + 1/4 * x' 3) ^ 4 := h4
      _ = _ := by rw [show (1/4 * x' 0 + 1/4 * x' 1 + 1/4 * x' 2 + 1/4 * x' 3 : ℝ) =
          1/4 by linarith]
  have hP0 : 0 ≤ height x' :=
    mul_nonneg (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3)
  have hw : ∀ i, (1 / 4 : ℝ) ^ (1 - a) * x' i ^ a ≤ x i := fun i => by
    rw [hx]
    exact Real.geom_mean_le_arith_mean2_weighted (by linarith) ha0 (by norm_num) (hx' i) (by ring)
  calc height x' = height x' ^ (1 - a) * height x' ^ a := by
        rw [← Real.rpow_add' hP0 (by norm_num)]; norm_num
    _ ≤ ((1 / 4) ^ (4 : ℕ)) ^ (1 - a) * height x' ^ a :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hP0 hP (by linarith))
          (Real.rpow_nonneg hP0 _)
    _ = ((1/4) ^ (1 - a) * x' 0 ^ a) * ((1/4) ^ (1 - a) * x' 1 ^ a) *
          ((1/4) ^ (1 - a) * x' 2 ^ a) * ((1/4) ^ (1 - a) * x' 3 ^ a) := by
        rw [height, Real.mul_rpow (mul_nonneg (mul_nonneg (hx' 0) (hx' 1)) (hx' 2)) (hx' 3),
          Real.mul_rpow (mul_nonneg (hx' 0) (hx' 1)) (hx' 2), Real.mul_rpow (hx' 0) (hx' 1),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm ((4 : ℕ) : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
        ring
    _ ≤ height x := by
        have h0 : ∀ i, 0 ≤ (1 / 4 : ℝ) ^ (1 - a) * x' i ^ a := fun i =>
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hx' i) _)
        exact mul_le_mul (mul_le_mul (mul_le_mul (hw 0) (hw 1) (h0 1) (g 0)) (hw 2) (h0 2)
          (mul_nonneg (g 0) (g 1))) (hw 3) (h0 3) (mul_nonneg (mul_nonneg (g 0) (g 1)) (g 2))

/-- Points of the double on one ray from the origin are glued. -/
theorem liftPoint_eq {t t' : Fin 2} {x x' : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hx' : x' ∈ stdSimplex ℝ (Fin 4)) {c : ℝ} (hc : 1 ≤ c)
    (h : liftPoint t' x' = c • liftPoint t x) : x = x' ∧ (t = t' ∨ ∃ i, x i = 0) := by
  have hi : ∀ i, x' i - 1 / 4 + ![1, -1] t' * height x' =
      c * (x i - 1 / 4 + ![1, -1] t * height x) := fun i =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  have hs := hx.2
  have hs' := hx'.2
  rw [Fin.sum_univ_four] at hs hs'
  have hh : ![1, -1] t' * height x' = c * (![1, -1] t * height x) := by
    linear_combination (hi 0 + hi 1 + hi 2 + hi 3) / 4 - hs' / 4 + c * hs / 4
  have hl : ∀ i, x' i - 1 / 4 = c * (x i - 1 / 4) := fun i => by linarith [hi i]
  have hp : 0 ≤ height x := mul_nonneg (mul_nonneg (mul_nonneg (hx.1 0) (hx.1 1)) (hx.1 2)) (hx.1 3)
  have hp' : 0 ≤ height x' :=
    mul_nonneg (mul_nonneg (mul_nonneg (hx'.1 0) (hx'.1 1)) (hx'.1 2)) (hx'.1 3)
  have hmono : height x' ≤ height x := height_le hx'.1 hx'.2 (a := c⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ hc) fun i => by
      have := hl i
      field_simp
      linarith
  rcases hp.eq_or_lt with h0 | h0
  · obtain ⟨i, hi0⟩ : ∃ i, x i = 0 := by
      have h0' := h0.symm
      simp only [height, mul_eq_zero] at h0'
      rcases h0' with ((h | h) | h) | h <;> exact ⟨_, h⟩
    have c1 : c = 1 := le_antisymm (by nlinarith [hl i, hx'.1 i]) hc
    exact ⟨funext fun j => by have := hl j; rw [c1] at this; linarith, Or.inr ⟨i, hi0⟩⟩
  · have key : height x' = c * height x ∧ t = t' := by
      fin_cases t <;> fin_cases t' <;> simp at hh ⊢ <;> nlinarith
    have c1 : c = 1 := le_antisymm (by nlinarith [key.1]) hc
    exact ⟨funext fun j => by have := hl j; rw [c1] at this; linarith, Or.inl key.2⟩

/-- The sides of the double. -/
def doubleSide : Fin 4 × Bool ≃ Fin 2 × Fin 4 where
  toFun p := (if p.2 then 1 else 0, p.1)
  invFun s := (s.2, decide (s.1 = 1))
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The space glued from two tetrahedra along their boundaries, with the vertices in `I` cut
off. -/
abbrev DoubleSpace (I : Fin 4 → Prop) : Type :=
  GluedSpace doubleSide (fun _ => 1) fun _ => I

variable {I : Fin 4 → Prop}

theorem mem_doublePiece (x : truncatedTetrahedron I) :
    (x : Fin 4 → ℝ) ∈ stdSimplex ℝ (Fin 4) :=
  x.2.1

/-- The map of the double into the sphere. -/
def doublePoint (I : Fin 4 → Prop) :
    DoubleSpace I → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quot.lift (fun p => ⟨‖liftPoint p.1 p.2.1‖⁻¹ • liftPoint p.1 p.2.1, by
      simp [norm_smul, norm_ne_zero_iff.2 (liftPoint_ne_zero p.1 (mem_doublePiece p.2))]⟩)
    fun p q h => by
      obtain ⟨f, -, h2, -, h4⟩ := h
      have e : (q.2 : Fin 4 → ℝ) = (p.2 : Fin 4 → ℝ) := h4
      have h0 : height (p.2 : Fin 4 → ℝ) = 0 := by
        change (p.2 : Fin 4 → ℝ) f = 0 at h2
        fin_cases f <;> simp_all [height]
      have : liftPoint q.1 q.2.1 = liftPoint p.1 p.2.1 := by simp [liftPoint, e, h0]
      exact Subtype.ext (by simp [this])

theorem continuous_doublePoint : Continuous (doublePoint I) := by
  refine continuous_quot_lift _ (continuous_sigma fun t => Continuous.subtype_mk ?_ _)
  have hc : Continuous fun x : truncatedTetrahedron I =>
      liftPoint t x.1 := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    have hj : ∀ j, Continuous fun a : truncatedTetrahedron I => a.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    exact ((hj i).sub continuous_const).add
      (continuous_const.mul ((((hj 0).mul (hj 1)).mul (hj 2)).mul (hj 3)))
  exact (hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (liftPoint_ne_zero t (mem_doublePiece x))).smul hc

/-- Two points with the same image have the same coordinates, and are on the same half or on the
common boundary. -/
theorem coords_eq_of_doublePoint_eq (p q : Σ _ : Fin 2, truncatedTetrahedron I)
    (h : doublePoint I (Quot.mk _ p) = doublePoint I (Quot.mk _ q)) :
    p.2.1 = q.2.1 ∧ (p.1 = q.1 ∨ ∃ i, p.2.1 i = 0) := by
  have key : ∀ (p q : Σ _ : Fin 2, truncatedTetrahedron I),
      doublePoint I (Quot.mk _ p) = doublePoint I (Quot.mk _ q) →
      ‖liftPoint p.1 p.2.1‖ ≤ ‖liftPoint q.1 q.2.1‖ →
      p.2.1 = q.2.1 ∧ (p.1 = q.1 ∨ ∃ i, p.2.1 i = 0) := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h hle
    have hv := congrArg Subtype.val h
    have h0 : 0 < ‖liftPoint t x.1‖ := norm_pos_iff.2 (liftPoint_ne_zero t (mem_doublePiece x))
    have h0' : 0 < ‖liftPoint t' x'.1‖ :=
      norm_pos_iff.2 (liftPoint_ne_zero t' (mem_doublePiece x'))
    have e : liftPoint t' x'.1 = (‖liftPoint t' x'.1‖ * ‖liftPoint t x.1‖⁻¹) • liftPoint t x.1 := by
      change ‖liftPoint t x.1‖⁻¹ • liftPoint t x.1 =
        ‖liftPoint t' x'.1‖⁻¹ • liftPoint t' x'.1 at hv
      rw [mul_smul, hv, smul_inv_smul₀ h0'.ne']
    exact liftPoint_eq (mem_doublePiece x) (mem_doublePiece x')
      (by rw [← div_eq_mul_inv, le_div_iff₀ h0, one_mul]; exact hle) e
  rcases le_total ‖liftPoint p.1 p.2.1‖ ‖liftPoint q.1 q.2.1‖ with hle | hle
  · exact key p q h hle
  · obtain ⟨he, ht⟩ := key q p h.symm hle
    exact ⟨he.symm, ht.imp Eq.symm fun ⟨i, hi⟩ => ⟨i, he ▸ hi⟩⟩

theorem injective_doublePoint : Function.Injective (doublePoint I) := by
  intro a b h
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨t', x'⟩, rfl⟩ := Quot.exists_rep b
  obtain ⟨exx, ht⟩ := coords_eq_of_doublePoint_eq _ _ h
  obtain rfl := Subtype.ext exx
  rcases ht with ht | ⟨i, hi⟩
  · cases ht; rfl
  by_cases htt : t = t'
  · rw [htt]
  fin_cases t <;> fin_cases t' <;> simp at htt
  · exact Quot.sound ⟨i, rfl, hi, rfl, rfl⟩
  · exact (Quot.sound ⟨i, rfl, hi, rfl, rfl⟩).symm

theorem isCompact_piece (I : Fin 4 → Prop) : IsCompact (truncatedTetrahedron I) := by
  refine IsCompact.of_isClosed_subset (isCompact_stdSimplex ℝ (Fin 4)) ?_ fun x hx => hx.1
  rw [show truncatedTetrahedron I = stdSimplex ℝ (Fin 4) ∩ ⋂ (a) (_ : I a), {x | x a ≤ 2 / 3} by
    ext x; simp [truncatedTetrahedron]]
  exact (isClosed_stdSimplex ℝ (Fin 4)).inter
    (isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) continuous_const)

/-- The double of a tetrahedron, with the vertices in `I` cut off, as a triangulation by glued
tetrahedra of its image. -/
@[reducible] def doubleGlued (I : Fin 4 → Prop) : GluedTetrahedra ↥(Set.range (doublePoint I)) where
  Tet := Fin 2
  Face := Fin 4
  side := doubleSide
  perm _ := 1
  perm_apex _ := rfl
  ideal _ := I
  ideal_perm _ _ _ := Iff.rfl
  homeo :=
    haveI : CompactSpace (truncatedTetrahedron I) :=
      isCompact_iff_compactSpace.1 (isCompact_piece I)
    haveI : CompactSpace (DoubleSpace I) := inferInstanceAs (CompactSpace (Quot _))
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (doublePoint I) injective_doublePoint)
      (continuous_doublePoint.subtype_mk _)

/-- The sum of the coordinates. -/
def coordSum : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
  ∑ i, EuclideanSpace.proj i

theorem coordSum_apply (y : EuclideanSpace ℝ (Fin 4)) : coordSum y = ∑ i, y i := by
  simp [coordSum]

/-- The lifted point of a point of the cone, scaled by the sum of its coordinates. -/
def liftCone (t : Fin 2) (y : EuclideanSpace ℝ (Fin 4)) : (EuclideanSpace ℝ (Fin 4)) :=
  y + (-(coordSum y / 4) + ![1, -1] t * height y.ofLp / coordSum y ^ 3) •
    WithLp.toLp 2 fun _ => (1 : ℝ)

/-- The radial extension of the map of one half of the double. -/
def doubleExtension (t : Fin 2) (y : EuclideanSpace ℝ (Fin 4)) : (EuclideanSpace ℝ (Fin 4)) :=
  (coordSum y * (Real.sqrt (‖liftCone t y‖ ^ 2))⁻¹) • liftCone t y

theorem liftCone_eq (t : Fin 2) (y : EuclideanSpace ℝ (Fin 4)) (hy : coordSum y ≠ 0) :
    liftCone t y = coordSum y • liftPoint t fun i => y i / coordSum y := by
  ext i
  simp [liftCone, liftPoint, height]
  field_simp
  ring

theorem doubleExtension_eq (t : Fin 2) (y : EuclideanSpace ℝ (Fin 4)) (hy : 0 < coordSum y) :
    doubleExtension t y = coordSum y • (‖liftPoint t fun i => y i / coordSum y‖⁻¹ •
      liftPoint t fun i => y i / coordSum y) := by
  rw [doubleExtension, liftCone_eq t y hy.ne', Real.sqrt_sq (norm_nonneg _), norm_smul,
    Real.norm_eq_abs, abs_of_pos hy, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The barycentre. -/
def centre : (EuclideanSpace ℝ (Fin 4)) :=
  WithLp.toLp 2 fun _ => 1 / 4

/-- The derivative of `liftCone` at the barycentre. -/
def liftDeriv (t : Fin 2) : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] (EuclideanSpace ℝ (Fin 4)) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) +
    (((-1 / 4 + ![1, -1] t / 256) : ℝ) • coordSum).smulRight (WithLp.toLp 2 fun _ => (1 : ℝ))

theorem hasFDerivAt_liftCone (t : Fin 2) : HasFDerivAt (liftCone t) (liftDeriv t) centre := by
  have hp : ∀ i : Fin 4, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y i)
      (EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ) centre := fun i =>
    (EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ).hasFDerivAt
  have hS : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => coordSum y) coordSum centre :=
      coordSum.hasFDerivAt
  have hS1 : coordSum centre = 1 := by simp [coordSum_apply, centre]
  have hh := (((hp 0).mul (hp 1)).mul (hp 2)).mul (hp 3)
  have hq := ((hS.mul_const (4⁻¹ : ℝ)).neg.add
    ((hh.const_mul (![1, -1] t)).mul
      ((hasDerivAt_inv (by simp [hS1])).comp_hasFDerivAt centre (hS.pow 3))))
  have := (hasFDerivAt_id centre).add (hq.smul_const (WithLp.toLp 2 fun _ => (1 : ℝ)))
  refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · ext v i
    simp [liftDeriv, centre, coordSum_apply, Fin.sum_univ_four]
    ring
  · simp [liftCone, height, div_eq_mul_inv]

theorem liftCone_centre (t : Fin 2) :
    liftCone t centre = (![1, -1] t / 256 : ℝ) • WithLp.toLp 2 fun _ => (1 : ℝ) := by
  ext i
  simp [liftCone, centre, coordSum_apply, height]
  ring

theorem norm_sq_liftCone_centre (t : Fin 2) : ‖liftCone t centre‖ ^ 2 = (1 / 128) ^ 2 := by
  rw [liftCone_centre, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq]
  fin_cases t <;> simp <;> norm_num

theorem hasFDerivAt_doubleExtension (t : Fin 2) :
    HasFDerivAt (doubleExtension t) ((128 : ℝ) • liftDeriv t) centre := by
  have hu := hasFDerivAt_liftCone t
  have hN := norm_sq_liftCone_centre t
  have hr := (hasDerivAt_inv (by rw [hN, Real.sqrt_sq] <;> norm_num :
    Real.sqrt (‖liftCone t centre‖ ^ 2) ≠ 0)).comp_hasFDerivAt centre
    (hu.norm_sq.sqrt (by rw [hN]; norm_num))
  have hk := (coordSum.hasFDerivAt (x := centre)).mul hr
  refine (hk.smul hu).congr_fderiv ?_
  have hS1 : coordSum centre = 1 := by simp [coordSum_apply, centre]
  have hrt : Real.sqrt (‖liftCone t centre‖ ^ 2) = 1 / 128 := by
    rw [hN, Real.sqrt_sq]; norm_num
  have hi : ∀ v, inner ℝ (liftCone t centre) (liftDeriv t v) = coordSum v / 16384 := fun v => by
    rw [liftCone_centre, inner_smul_left]
    fin_cases t <;>
      simp [liftDeriv, PiLp.inner_apply, coordSum_apply, Fin.sum_univ_four] <;> ring
  ext v i
  have hn : ‖liftCone t centre‖ = 1 / 128 := by rw [← hrt, Real.sqrt_sq (norm_nonneg _)]
  simp [hS1, hn, hi, innerSL_apply_apply]
  ring_nf
  simp

theorem eventually_continuousAt_doubleExtension (t : Fin 2) :
    ∀ᶠ y in 𝓝 centre, ContinuousAt (doubleExtension t) y := by
  have h1 : ∀ᶠ y in 𝓝 centre, coordSum y ≠ 0 :=
    coordSum.continuous.continuousAt.eventually_ne (by simp [coordSum_apply, centre])
  have h2 : ∀ᶠ y in 𝓝 centre, liftCone t y ≠ 0 :=
    (hasFDerivAt_liftCone t).continuousAt.eventually_ne fun h => by
      have := norm_sq_liftCone_centre t
      rw [h] at this
      norm_num at this
  filter_upwards [h1, h2] with y hy1 hy2
  have hu : ContinuousAt (liftCone t) y := by
    unfold liftCone height
    fun_prop (disch := positivity)
  exact (coordSum.continuous.continuousAt.mul ((hu.norm.pow 2).sqrt.inv₀
    (by simp [Real.sqrt_sq, hy2]))).smul hu

/-- The determinant of the derivative on each half. -/
theorem det_liftDeriv (t : Fin 2) :
    ((128 : ℝ) • liftDeriv t).det = 128 ^ 4 * (![1, -1] t / 64) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_conj _ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)),
    ← LinearMap.det_toMatrix', Matrix.det_succ_row_zero]
  fin_cases t <;>
    simp [Matrix.det_fin_three, Fin.sum_univ_four, LinearMap.toMatrix'_apply, liftDeriv,
      coordSum_apply, Fin.succAbove] <;> norm_num

/-- The map of one half of the double in barycentric coordinates at the vertices `1`, `2`, `3`,
outside the piece the image of the barycentre. -/
def halfMap (I : Fin 4 → Prop) (t : Fin 2) (y : EuclideanSpace ℝ (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  haveI := Classical.propDecidable ((ConeSign.bary y).ofLp ∈ truncatedTetrahedron I)
  if h : (ConeSign.bary y).ofLp ∈ truncatedTetrahedron I then
    (doubleGlued I).homeo (Quot.mk _ ⟨t, ⟨_, h⟩⟩)
  else (doubleGlued I).homeo (Quot.mk _ ⟨t, ⟨fun _ => 1 / 4,
    ⟨fun _ => by norm_num, by simp⟩, fun _ _ => by norm_num⟩⟩)

theorem halfMap_eq (t : Fin 2) (y : EuclideanSpace ℝ (Fin 3))
    (x : truncatedTetrahedron ((doubleGlued I).ideal t))
    (hx : ∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) :
    halfMap I t y = (doubleGlued I).homeo (Quot.mk _ ⟨t, x⟩) := by
  have hb : (ConeSign.bary y).ofLp = (x : Fin 4 → ℝ) := by
    have hs := x.2.1.2
    rw [Fin.sum_univ_four] at hs
    have h1 : (x : Fin 4 → ℝ) 1 = y 0 := hx 0
    have h2 : (x : Fin 4 → ℝ) 2 = y 1 := hx 1
    have h3 : (x : Fin 4 → ℝ) 3 = y 2 := hx 2
    funext i
    fin_cases i <;> simp [ConeSign.bary, h1, h2, h3]
    linarith
  have hmem : (ConeSign.bary y).ofLp ∈ truncatedTetrahedron I := hb ▸ x.2
  rw [halfMap, dif_pos hmem]
  have key : ∀ z : truncatedTetrahedron I, z = x →
      ((doubleGlued I).homeo (Quot.mk _ ⟨t, z⟩) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (doubleGlued I).homeo (Quot.mk _ ⟨t, x⟩) := fun z hz => by rw [hz]
  exact key _ (Subtype.ext hb)

/-- The interior of a piece, in the coordinates of the vertices `1`, `2`, `3`. -/
def innerPiece : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ i, 0 < ConeSign.bary y i ∧ ConeSign.bary y i < 2 / 3}

theorem isOpen_innerPiece : IsOpen innerPiece := by
  have h : ∀ i, Continuous fun y => ConeSign.bary y i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp ConeSign.continuous_bary
  rw [show innerPiece = ⋂ i : Fin 4,
      {y | 0 < ConeSign.bary y i} ∩ {y | ConeSign.bary y i < 2 / 3} by ext y; simp [innerPiece]]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (h i)).inter (isOpen_lt (h i) continuous_const)

theorem centre_mem_innerPiece : (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)) ∈ innerPiece := by
  intro i
  rw [ConeSign.bary_centre]
  norm_num

theorem mem_piece_of_mem_inner {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ innerPiece) :
    (ConeSign.bary y).ofLp ∈ truncatedTetrahedron I :=
  ⟨⟨fun i => (hy i).1.le, by simp [ConeSign.bary, Fin.sum_univ_four]; ring⟩,
    fun i _ => (hy i).2.le⟩

theorem halfMap_inner (t : Fin 2) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ innerPiece) :
    (halfMap I t y : EuclideanSpace ℝ (Fin 4)) = doubleExtension t (ConeSign.bary y) := by
  have e1 : coordSum (ConeSign.bary y) = 1 := by
    simp [coordSum_apply, ConeSign.bary, Fin.sum_univ_four]; ring
  rw [doubleExtension_eq t _ (e1 ▸ one_pos), halfMap, dif_pos (mem_piece_of_mem_inner hy)]
  simp only [e1, div_one, one_smul]
  rfl

theorem injOn_halfMap (t : Fin 2) : Set.InjOn (halfMap I t) innerPiece := by
  intro a ha b hb h
  have h' : doublePoint I (Quot.mk _ ⟨t, ⟨_, mem_piece_of_mem_inner ha⟩⟩) =
      doublePoint I (Quot.mk _ ⟨t, ⟨_, mem_piece_of_mem_inner hb⟩⟩) := by
    rw [halfMap, halfMap, dif_pos (mem_piece_of_mem_inner ha),
      dif_pos (mem_piece_of_mem_inner hb)] at h
    exact h
  have he := (coords_eq_of_doublePoint_eq _ _ h').1
  ext i
  have := congrFun he i.succ
  fin_cases i <;> simpa [ConeSign.bary] using this

theorem continuousOn_halfMap (t : Fin 2) : ContinuousOn (halfMap I t) innerPiece := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun y : innerPiece => doublePoint I
      (Quot.mk _ ⟨t, ⟨(ConeSign.bary y.1).ofLp, mem_piece_of_mem_inner y.2⟩⟩) :=
    continuous_doublePoint.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
      (Continuous.subtype_mk ((PiLp.continuous_ofLp 2 _).comp
        (ConeSign.continuous_bary.comp continuous_subtype_val)) _)))
  convert hc using 1
  funext y
  simp only [Set.domRestrict_apply, halfMap, dif_pos (mem_piece_of_mem_inner y.2)]
  rfl

/-- The first half has the sign `1`, the second `-1`. -/
theorem halfMap_hasLocalSign (t : Fin 2) :
    (Manifold.sphereOrientation 3).HasLocalSign (halfMap I t) (WithLp.toLp 2 fun _ => 1 / 4)
      ((![1, -1] : Fin 2 → ℤ) t) := by
  have hg : ∀ᶠ y in 𝓝 (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)),
      (halfMap I t y : EuclideanSpace ℝ (Fin 4)) = doubleExtension t (ConeSign.bary y) := by
    filter_upwards [isOpen_innerPiece.mem_nhds centre_mem_innerPiece] with y hy
    exact halfMap_inner t hy
  have hhom : ∀ᶠ r : ℝ in 𝓝 1, doubleExtension t (r • centre) = r • doubleExtension t centre := by
    filter_upwards [lt_mem_nhds one_pos] with r hr
    have h1 : coordSum centre = 1 := by simp [coordSum_apply, centre]
    rw [doubleExtension_eq t _ (by simp [h1, hr]), doubleExtension_eq t _ (h1 ▸ one_pos)]
    simp [h1, hr.ne', smul_smul]
  fin_cases t
  · exact ConeSign.hasLocalSign_of_det_pos (hasFDerivAt_doubleExtension 0)
      (eventually_continuousAt_doubleExtension 0) hhom hg (by rw [det_liftDeriv]; norm_num)
  · exact ConeSign.hasLocalSign_of_det_neg (hasFDerivAt_doubleExtension 1)
      (eventually_continuousAt_doubleExtension 1) hhom hg (by rw [det_liftDeriv]; norm_num)

end QuantumTeichmuller.DoubledTetrahedron

end
