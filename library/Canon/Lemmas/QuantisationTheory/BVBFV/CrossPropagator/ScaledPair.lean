/-
The cross propagator of a scaled pair at the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CompositeLimit

/-!
# The cross propagator of a scaled pair

Let two kernels be given in coordinates at the seam, the seam point `z` and the difference `u` of a
point from it, with polar extensions.  The integral over the seam of their product at two points is
then the cross propagator in polar coordinates of the pair.  So for the pair `w + r yA`, `w + r yB`
and velocities which scale it up to a bounded multiple of its size, it is bounded and tends, as
`r → 0`, uniformly to the flat cross propagator at `w`.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.physicalProduct`: the product at two points.
* `QuantisationTheory.BVBFV.CrossPropagator.IsPairScaled`: the velocities.
* `QuantisationTheory.BVBFV.CrossPropagator.flatCross`: the flat cross propagator.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.integral_physicalProduct_eq`
* `QuantisationTheory.BVBFV.CrossPropagator.exists_scaledPair_limit`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Function Filter Manifold Manifold.WedgeAlgebra Module
open scoped Topology NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ}

/-- Seam point and difference from it. -/
abbrev SeamPair (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))

/-- The motions of seam point and difference, for motions of the first point and of the seam
point. -/
def seamPairFirst : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
    EuclideanSpace ℝ (Fin n) →L[ℝ] SeamPair n :=
  (ContinuousLinearMap.snd ℝ _ _).prod (((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.fst ℝ _ _)) - seamInclusion.comp (ContinuousLinearMap.snd ℝ _ _))

/-- The motions of seam point and difference, for motions of the second point and of the seam
point. -/
def seamPairSecond : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
    EuclideanSpace ℝ (Fin n) →L[ℝ] SeamPair n :=
  (ContinuousLinearMap.snd ℝ _ _).prod (((ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.fst ℝ _ _)) - seamInclusion.comp (ContinuousLinearMap.snd ℝ _ _))

/-- **The product of two kernels at two points**, contracted with the frame of the seam. -/
def physicalProduct (k k' : SeamPair n → SeamPair n [⋀^Fin n]→L[ℝ] ℝ)
    (x y : EuclideanSpace ℝ (Fin (n + 1))) (z : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
  secondSlot (wedgeAt ((k (z, seamDifference x z)).compContinuousLinearMap seamPairFirst)
    ((k' (z, seamDifference y z)).compContinuousLinearMap seamPairSecond)) seamFrame

/-- The two points with the polar coordinates `p`. -/
def pairPoint (p : PairVector n) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  (seamInclusion p.2.1 + p.1 • p.2.2.1, seamInclusion p.2.1 + p.1 • p.2.2.2)

/-- Their motions. -/
def pairMotion (p : PairVector n) (u : PairVector n) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  (seamInclusion u.2.1 + (u.1 • p.2.2.1 + p.1 • u.2.2.1),
    seamInclusion u.2.1 + (u.1 • p.2.2.2 + p.1 • u.2.2.2))

/-- Kernel in coordinates and polar kernel agree at a point. -/
def HasPolarLaw (k : SeamPair n → SeamPair n [⋀^Fin n]→L[ℝ] ℝ)
    (Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (ε : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p ∈ polarDomain ε z₀, 0 < p.1 → 0 < p.2.2 0 → ∀ u : Fin n → PolarVector n,
    k (p.2.1, p.1 • p.2.2) (fun i => ((u i).2.1, (u i).1 • p.2.2 + p.1 • (u i).2.2)) = Φ p u

variable {k k' : SeamPair n → SeamPair n [⋀^Fin n]→L[ℝ] ℝ}
  {Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ} {ε : ℝ}
  {z₀ : EuclideanSpace ℝ (Fin n)} {χ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The value of a kernel in coordinates at a scaled pair. -/
theorem apply_eq_kernelValue (hk : HasPolarLaw k Φ ε z₀) {ρ : ℝ} (hρ : 0 < ρ)
    {b : EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin (n + 1))}
    {α : EuclideanSpace ℝ (Fin n)} (hv : 0 < v 0)
    (hdom : kernelPoint ρ b v α ∈ polarDomain ε z₀)
    (q : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)) :
    k (b + ρ • α, seamDifference (seamInclusion b + ρ • v) (b + ρ • α))
        (fun i => ((q i).1.2.1 + (q i).1.1 • α + ρ • (q i).2,
          seamInclusion (q i).1.2.1 + ((q i).1.1 • v + ρ • (q i).1.2.2) -
            seamInclusion ((q i).1.2.1 + (q i).1.1 • α + ρ • (q i).2))) =
      kernelValue Φ ρ b v α q := by
  have hne : ‖seamDifference v α‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0) h0
    simp [seamDifference] at this
    linarith
  have hθ : 0 < (‖seamDifference v α‖⁻¹ • seamDifference v α) 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, seamDifference]
    exact mul_pos (inv_pos.2 (lt_of_le_of_ne (norm_nonneg _) hne.symm)) (by simpa using hv)
  rw [kernelValue, ← hk _ hdom (mul_pos hρ (lt_of_le_of_ne (norm_nonneg _) hne.symm)) hθ]
  have hsub : seamDifference (seamInclusion b + ρ • v) (b + ρ • α) = ρ • seamDifference v α := by
    simp only [seamDifference, map_add, map_smul, smul_sub, add_sub_add_left_eq_sub]
  have hunit : ‖seamDifference v α‖ • ‖seamDifference v α‖⁻¹ • seamDifference v α =
      seamDifference v α := smul_inv_smul₀ hne _
  simp only [kernelPoint, kernelVelocity, ← smul_smul, hunit, hsub, smul_inv_smul₀ hne]
  refine congrArg _ (funext fun i => Prod.ext rfl ?_)
  simp only [relativeVelocity, seamDifference, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_add, map_smul]
  module

/-- The product in coordinates is the product in polar coordinates of the pair. -/
theorem physicalProduct_pairPoint (hk : HasPolarLaw k Φ ε z₀) (hk' : HasPolarLaw k' Ψ ε z₀)
    (p : PairVector n) (hρ : 0 < p.1) (hv : 0 < p.2.2.1 0) (hw : 0 < p.2.2.2 0)
    {α : EuclideanSpace ℝ (Fin n)} (hdv : kernelPoint p.1 p.2.1 p.2.2.1 α ∈ polarDomain ε z₀)
    (hdw : kernelPoint p.1 p.2.1 p.2.2.2 α ∈ polarDomain ε z₀) (u : Fin n → PairVector n) :
    p.1 ^ n * physicalProduct k k' (pairPoint p).1 (pairPoint p).2 (p.2.1 + p.1 • α)
        (fun i => pairMotion p (u i)) =
      crossProduct Φ Ψ p α u := by
  classical
  set ω := wedgeAt ((k (p.2.1 + p.1 • α, seamDifference (pairPoint p).1
      (p.2.1 + p.1 • α))).compContinuousLinearMap seamPairFirst)
    ((k' (p.2.1 + p.1 • α, seamDifference (pairPoint p).2
      (p.2.1 + p.1 • α))).compContinuousLinearMap seamPairSecond)
  have hscale : p.1 ^ n * ω (pairFrame (fun i => pairMotion p (u i)) seamFrame) =
      ω (pairFrame (fun i => pairMotion p (u i)) fun j => p.1 • seamFrame j) := by
    set c : Fin (n + n) → ℝ := Fin.append (fun _ : Fin n => (1 : ℝ)) fun _ : Fin n => p.1
    have h1 : pairFrame (fun i => pairMotion p (u i)) (fun j => p.1 • seamFrame j) =
        fun a => c a • pairFrame (fun i => pairMotion p (u i)) seamFrame a := funext fun a => by
      induction a using Fin.addCases with
      | left i => simp only [c, pairFrame, Fin.append_left, one_smul]
      | right j => simp only [c, pairFrame, Fin.append_right, Prod.smul_mk, smul_zero]
    rw [h1]
    erw [ω.toMultilinearMap.map_smul_univ]
    rw [Fin.prod_univ_add]
    simp only [c, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_pow, one_mul, smul_eq_mul]
    rfl
  have hshear : ω (pairFrame (fun i => pairMotion p (u i)) fun j => p.1 • seamFrame j) =
      ω (Fin.append (fun i => (pairMotion p (u i), (u i).2.1 + (u i).1 • α))
        fun j => ((0 : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
          p.1 • seamFrame j)) := by
    have h := map_add_span ω (fun i => (pairMotion p (u i), (0 : EuclideanSpace ℝ (Fin n))))
      (fun j => ((0 : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
        p.1 • seamFrame j)) (fun i => (0, (u i).2.1 + (u i).1 • α)) fun i => by
      have hspan := mem_span_seamFrame (p.1⁻¹ • ((u i).2.1 + (u i).1 • α))
      have := Submodule.smul_mem (Submodule.span ℝ (Set.range fun j : Fin n =>
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
          seamFrame j))) p.1 hspan
      rw [Prod.smul_mk, smul_zero, smul_inv_smul₀ hρ.ne'] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨j, rfl⟩
      have hj := Submodule.smul_mem (Submodule.span ℝ (Set.range fun j : Fin n =>
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
          p.1 • seamFrame j))) p.1⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
      rwa [Prod.smul_mk, smul_zero, inv_smul_smul₀ hρ.ne'] at hj
    refine h.symm.trans (congrArg ω (congrArg (Fin.append · _) (funext fun i => ?_)))
    simp
  show p.1 ^ n * secondSlot ω seamFrame _ = _
  rw [secondSlot_apply, hscale, hshear, crossProduct_apply, wedgeAt_apply, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← apply_eq_kernelValue hk hρ hv hdv]
    congr 1
    funext i
    simp only [comp_apply, termMotion]
    generalize σ (Fin.castAdd n i) = a
    induction a using Fin.addCases with
    | left l =>
      simp only [pairFrame, Fin.append_left]
      simp [seamPairFirst, pairMotion]
    | right l =>
      simp only [pairFrame, Fin.append_right]
      simp [seamPairFirst]
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← apply_eq_kernelValue hk' hρ hw hdw]
    congr 1
    funext i
    simp only [comp_apply, termMotion]
    generalize σ (Fin.natAdd n i) = a
    induction a using Fin.addCases with
    | left l =>
      simp only [pairFrame, Fin.append_left]
      simp [seamPairSecond, pairMotion]
    | right l =>
      simp only [pairFrame, Fin.append_right]
      simp [seamPairSecond]

/-- **The integral in coordinates is the integral in polar coordinates of the pair.** -/
theorem integral_physicalProduct_eq (hε : 0 ≤ ε) (hk : HasPolarLaw k Φ ε z₀)
    (hk' : HasPolarLaw k' Ψ ε z₀) (hχs : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) {B : ℝ}
    {x : PairVector n × (Fin n → PairVector n)} (hx : x ∈ crossOpenDomain ε z₀ B)
    (hρ : 0 < x.1.1) :
    ∫ z, χ z * physicalProduct k k' (pairPoint x.1).1 (pairPoint x.1).2 z
        (fun i => pairMotion x.1 (x.2 i)) =
      ∫ α, crossDensity χ Φ Ψ x.1 x.2 α := by
  obtain ⟨⟨h1, h2, ⟨h3, h3'⟩, ⟨h4, h4'⟩, -, -⟩, hv, hw⟩ := hx
  obtain ⟨⟨ρ, b, v, w⟩, u⟩ := x
  have hne : ∀ {y : EuclideanSpace ℝ (Fin (n + 1))}, 0 < y 0 → ∀ α, seamDifference y α ≠ 0 :=
    fun {y} hy α h0 => by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0) h0
      simp [seamDifference] at this
      linarith
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun z => χ z *
    physicalProduct k k' (pairPoint (ρ, b, v, w)).1 (pairPoint (ρ, b, v, w)).2 z
      (fun i => pairMotion (ρ, b, v, w) (u i))
  have h : ∫ z, f z = ρ ^ n * ∫ α, f (b + ρ • α) := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => f (b + y)) ρ (hR := hρ.le),
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul, integral_add_left_eq_self f b]
  show ∫ z, f z = _
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun α => ?_)
  by_cases hz : b + ρ • α ∈ closedBall z₀ (ε / 4)
  · simp only [f, crossDensity]
    rw [← physicalProduct_pairPoint hk hk' (ρ, b, v, w) hρ hv hw
      (kernelPoint_mem hε h1 h2 h3.1 (norm_le_three h3 h4) hz (hne hv α))
      (kernelPoint_mem hε h1 h2 h3'.1 (norm_le_three h3' h4') hz (hne hw α)) u]
    ring
  · simp [f, crossDensity, hχs _ hz]

/-- The size of a pair on both sides of the seam: horizontal separation or sum of heights. -/
def pairSize (yA yB : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  max ‖horizontal yA - horizontal yB‖ (yA 0 + yB 0)

/-- The pair at unit size, seen from the seam point under the second point. -/
def unitPair (yA yB : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  ((pairSize yA yB)⁻¹ • (yA - seamInclusion (horizontal yB)),
    (pairSize yA yB)⁻¹ • (yB - seamInclusion (horizontal yB)))

/-- A velocity of base and points which scales the pair by `lam` up to `C` times its size. -/
def IsPairScaled (C : ℝ) (yA yB : EuclideanSpace ℝ (Fin (n + 1))) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ‖v.1‖ ≤ C ∧ ‖v.2.2‖ ≤ C ∧ |lam| * pairSize yA yB ≤ C ∧
    ‖horizontal v.2.1 - horizontal v.2.2 - lam • (horizontal yA - horizontal yB)‖ ≤
      C * pairSize yA yB ∧
    |v.2.1 0 - lam * yA 0| ≤ C * pairSize yA yB ∧ |v.2.2 0 - lam * yB 0| ≤ C * pairSize yA yB

/-- The motions of the unit pair left after the scaling. -/
def unitMotion (yA yB : EuclideanSpace ℝ (Fin (n + 1))) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  ((pairSize yA yB)⁻¹ • (v.2.1 - seamInclusion (horizontal v.2.2) -
      lam • (yA - seamInclusion (horizontal yB))),
    (pairSize yA yB)⁻¹ • (v.2.2 - seamInclusion (horizontal v.2.2) -
      lam • (yB - seamInclusion (horizontal yB))))

/-- **The flat cross propagator** at the seam point `w`. -/
def flatCross (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin n))
    (yA yB : EuclideanSpace ℝ (Fin (n + 1))) (lam : Fin n → ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ α, crossDensity χ Φ Ψ (0, (w, unitPair yA yB))
    (fun i => (0, ((v i).1, unitMotion yA yB (lam i) (v i)))) α

/-- The pair at unit size is off the seam, in a bounded set and apart from its mirror image. -/
theorem unitPair_bounds {yA yB : EuclideanSpace ℝ (Fin (n + 1))} (hA : 0 < yA 0) (hB : 0 < yB 0) :
    ((unitPair yA yB).1 0 ∈ Ioc (0 : ℝ) 2 ∧ (unitPair yA yB).2 0 ∈ Ioc (0 : ℝ) 2) ∧
      ‖horizontal (unitPair yA yB).1‖ ≤ 2 ∧ ‖horizontal (unitPair yA yB).2‖ ≤ 2 ∧
      1 ≤ ‖(unitPair yA yB).1 - mirror (unitPair yA yB).2‖ := by
  set m := pairSize yA yB
  have hm : 0 < m := (add_pos hA hB).trans_le (le_max_right _ _)
  have hscale : ∀ {x : ℝ}, x ≤ m → m⁻¹ * x ≤ 1 := fun hx => (inv_mul_le_one₀ hm).2 hx
  set V := unitPair yA yB
  have hVA0 : V.1 0 = m⁻¹ * yA 0 := by simp [V, unitPair, m]
  have hVB0 : V.2 0 = m⁻¹ * yB 0 := by simp [V, unitPair, m]
  have hVAh : horizontal V.1 = m⁻¹ • (horizontal yA - horizontal yB) := by
    ext i; simp [V, unitPair, m]
  have hVBh : horizontal V.2 = 0 := by ext i; simp [V, unitPair]
  refine ⟨?_, ?_, by simp [hVBh], ?_⟩
  · have h1 := hscale (show yA 0 ≤ m from (le_add_of_nonneg_right hB.le).trans (le_max_right _ _))
    have h2 := hscale (show yB 0 ≤ m from (le_add_of_nonneg_left hA.le).trans (le_max_right _ _))
    rw [hVA0, hVB0]
    exact ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩
  · rw [hVAh, norm_smul, norm_inv, Real.norm_of_nonneg hm.le]
    exact (hscale (le_max_left _ _)).trans one_le_two
  · have h0 : (V.1 - mirror V.2) 0 = m⁻¹ * (yA 0 + yB 0) := by simp [hVA0, hVB0]; ring
    have h1 : horizontal (V.1 - mirror V.2) = m⁻¹ • (horizontal yA - horizontal yB) := by
      rw [← hVAh]; ext i
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hVBh
      simp only [horizontal_apply, PiLp.zero_apply] at this
      simp [this]
    rw [← one_le_sq_iff₀ (norm_nonneg _), norm_sq_height_horizontal, h0, h1, norm_smul, norm_inv,
      Real.norm_of_nonneg hm.le]
    rcases max_choice ‖horizontal yA - horizontal yB‖ (yA 0 + yB 0) with h | h
    · rw [← h, show max ‖horizontal yA - horizontal yB‖ (yA 0 + yB 0) = m from rfl,
        inv_mul_cancel₀ hm.ne']
      nlinarith [sq_nonneg (m⁻¹ * (yA 0 + yB 0))]
    · rw [← h, show max ‖horizontal yA - horizontal yB‖ (yA 0 + yB 0) = m from rfl,
        inv_mul_cancel₀ hm.ne']
      nlinarith [sq_nonneg (m⁻¹ * ‖horizontal yA - horizontal yB‖)]

/-- **The cross propagator of a scaled pair is bounded and tends uniformly to the flat one.** -/
theorem exists_scaledPair_limit {L L' : ℝ} (hΦ : IsPolarKernel Φ ε z₀ L)
    (hΨ : IsPolarKernel Ψ ε z₀ L') (hk : HasPolarLaw k Φ ε z₀) (hk' : HasPolarLaw k' Ψ ε z₀)
    (hn : 0 < n) (hε : 0 < ε) {Kχ : ℝ≥0} (hχ : LipschitzWith Kχ χ)
    (hχs : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ (M : ℝ) (κ : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ w ∈ closedBall z₀ (ε / 8), ∀ yA yB : EuclideanSpace ℝ (Fin (n + 1)),
        0 < yA 0 → 0 < yB 0 → ‖yA‖ ≤ R → ‖yB‖ ≤ R →
        ∀ (lam : Fin n → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
          (∀ i, IsPairScaled C yA yB (lam i) (v i)) →
          |flatCross χ Φ Ψ w yA yB lam v| ≤ M ∧
          ∀ r ∈ Ioc (0 : ℝ) r₀, |(∫ z, χ z * physicalProduct k k' (seamInclusion w + r • yA)
              (seamInclusion w + r • yB) z fun i =>
                (seamInclusion (v i).1 + r • (v i).2.1, seamInclusion (v i).1 + r • (v i).2.2)) -
            flatCross χ Φ Ψ w yA yB lam v| ≤ κ r := by
  obtain ⟨M, μ, hμ, hmod⟩ :=
    exists_crossPropagator_modulus hΦ hΨ hn hε.le hχ hχs (B := 2 * C + 1) (by linarith)
  set K := 2 * R + C + 1
  set r₀ := min 1 (ε / (8 * K))
  have hK : 0 < K := by positivity
  refine ⟨M, fun r => μ (r * K), r₀, lt_min one_pos (by positivity), hμ.comp
    (tendsto_nhdsWithin_iff.2 ⟨((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0
        (zero_mul K)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos hr hK⟩),
    fun w hw yA yB hA hB hAR hBR lam v hv => ?_⟩
  set m := pairSize yA yB
  have hm : 0 < m := (add_pos hA hB).trans_le (le_max_right _ _)
  have hhor : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ‖horizontal y‖ ≤ ‖y‖ := fun y => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_height_horizontal y]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hmR : m ≤ 2 * R := by
    refine max_le ((norm_sub_le _ _).trans ?_) ?_
    · linarith [hhor yA, hhor yB]
    · linarith [abs_apply_zero_le yA, abs_apply_zero_le yB, le_abs_self (yA 0),
        le_abs_self (yB 0)]
  -- the unit pair
  have hscale : ∀ {x : ℝ}, x ≤ m → m⁻¹ * x ≤ 1 := fun hx => (inv_mul_le_one₀ hm).2 hx
  set V := unitPair yA yB
  have hVA0 : V.1 0 = m⁻¹ * yA 0 := by simp [V, unitPair, m]
  have hVB0 : V.2 0 = m⁻¹ * yB 0 := by simp [V, unitPair, m]
  have hVAh : horizontal V.1 = m⁻¹ • (horizontal yA - horizontal yB) := by
    ext i; simp [V, unitPair, m]
  have hVBh : horizontal V.2 = 0 := by ext i; simp [V, unitPair]
  obtain ⟨hheights, hVh, -, hsep⟩ := unitPair_bounds hA hB
  choose hv1 hv2 hlam hvh hvA hvB using hv
  have hunit : ∀ i, ‖(unitMotion yA yB (lam i) (v i)).1‖ ≤ 2 * C ∧
      ‖(unitMotion yA yB (lam i) (v i)).2‖ ≤ 2 * C := fun i => by
    have hb : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))), |x 0| ≤ C * m → ‖horizontal x‖ ≤ C * m →
        ‖m⁻¹ • x‖ ≤ 2 * C := fun x h0 h1 => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm]
      refine (le_of_eq (congrArg norm (eq_height_add_horizontal x))).trans
        ((norm_add_le _ _).trans ?_)
      rw [norm_smul, norm_normalVector, norm_seamInclusion, mul_one, Real.norm_eq_abs]
      linarith
    refine ⟨hb _ (by simpa using hvA i) ?_, hb _ (by simpa using hvB i) ?_⟩
    · refine le_of_eq_of_le (congrArg norm ?_) (hvh i)
      ext j; simp
    · rw [show horizontal ((v i).2.2 - seamInclusion (horizontal (v i).2.2) -
        lam i • (yB - seamInclusion (horizontal yB))) = 0 by ext j; simp, norm_zero]
      exact mul_nonneg hC hm.le
  set x₀ : PairVector n × (Fin n → PairVector n) :=
    ((0, (w, V)), fun i => (0, ((v i).1, unitMotion yA yB (lam i) (v i))))
  have hwε : w ∈ closedBall z₀ (ε / 4) := closedBall_subset_closedBall (by linarith) hw
  have hdom : ∀ {ρ ρ' : ℝ} {b : EuclideanSpace ℝ (Fin n)} {b' : Fin n → EuclideanSpace ℝ (Fin n)}
      {a : Fin n → ℝ}, ρ ∈ Icc 0 (ε / 8) → b ∈ closedBall z₀ (ε / 4) →
      (∀ i, ‖b' i‖ ≤ 2 * C + 1 ∧ |a i| ≤ 2 * C + 1) → ρ' = ρ →
      ((ρ', (b, V)), fun i => (a i, (b' i, unitMotion yA yB (lam i) (v i)))) ∈
        crossOpenDomain ε z₀ (2 * C + 1) := by
    intro ρ ρ' b b' a hρ hb hb' he
    subst he
    refine ⟨⟨hρ, hb, ⟨⟨hheights.1.1.le, hheights.1.2⟩, ⟨hheights.2.1.le, hheights.2.2⟩⟩,
      ⟨hVh, by simp [hVBh]⟩, hsep, fun i => ?_⟩, hheights.1.1, hheights.2.1⟩
    exact max_le (by simpa using (hb' i).2) (max_le (hb' i).1
        (max_le ((hunit i).1.trans (by linarith)) ((hunit i).2.trans (by linarith))))
  have hx₀ : x₀ ∈ crossOpenDomain ε z₀ (2 * C + 1) := hdom ⟨le_rfl, by linarith⟩ hwε
    (fun i => ⟨(hv1 i).trans (by linarith), by simp; linarith⟩) rfl
  refine ⟨(hmod x₀ hx₀).2.1, fun r hr => ?_⟩
  obtain ⟨hr0, hr1⟩ := hr
  have hrK : r * K ≤ ε / 8 := by
    have := hr1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hrle : r ≤ 1 := hr1.trans (min_le_left _ _)
  set x : PairVector n × (Fin n → PairVector n) :=
    ((r * m, (w + r • horizontal yB, V)), fun i => (r * (lam i * m),
      ((v i).1 + r • horizontal (v i).2.2, unitMotion yA yB (lam i) (v i))))
  have hx : x ∈ crossOpenDomain ε z₀ (2 * C + 1) := by
    refine hdom ⟨by positivity, (mul_le_mul_of_nonneg_left (hmR.trans (by linarith : 2 * R ≤ K))
      hr0.le).trans hrK⟩ ?_ (fun i => ⟨?_, ?_⟩) rfl
    · rw [mem_closedBall, dist_eq_norm] at hw ⊢
      rw [show w + r • horizontal yB - z₀ = (w - z₀) + r • horizontal yB by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      have := mul_le_mul_of_nonneg_left ((hhor yB).trans (hBR.trans (by linarith : R ≤ K))) hr0.le
      linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      nlinarith [hv1 i, hhor (v i).2.2, hv2 i, norm_nonneg (horizontal (v i).2.2)]
    · rw [abs_mul, abs_of_pos hr0, abs_mul, abs_of_pos hm]
      nlinarith [hlam i, abs_nonneg (lam i)]
  have hdist : dist x x₀ ≤ r * K := by
    rw [dist_eq_norm]
    have hrK0 : 0 ≤ r * K := by positivity
    refine max_le (max_le ?_ (max_le ?_ (by simpa [x, x₀] using hrK0)))
      ((pi_norm_le_iff_of_nonneg hrK0).2 fun i => max_le ?_ (max_le ?_
        (by simpa [x, x₀] using hrK0)))
    · simp only [x, x₀, Prod.fst_sub, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hr0,
        abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left (hmR.trans (by linarith)) hr0.le
    · simp only [x, x₀, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0.le]
      exact mul_le_mul_of_nonneg_left ((hhor yB).trans (hBR.trans (by linarith))) hr0.le
    · simp only [x, x₀, Pi.sub_apply, Prod.snd_sub, Prod.fst_sub, sub_zero, Real.norm_eq_abs,
        abs_mul, abs_of_pos hr0, abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left ((hlam i).trans (by linarith)) hr0.le
    · simp only [x, x₀, Pi.sub_apply, Prod.snd_sub, Prod.fst_sub, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0.le]
      exact mul_le_mul_of_nonneg_left (((hhor _).trans (hv2 i)).trans (by linarith)) hr0.le
  have heq : (∫ z, χ z * physicalProduct k k' (seamInclusion w + r • yA)
        (seamInclusion w + r • yB) z fun i =>
          (seamInclusion (v i).1 + r • (v i).2.1, seamInclusion (v i).1 + r • (v i).2.2)) =
      ∫ α, crossDensity χ Φ Ψ x.1 x.2 α := by
    rw [← integral_physicalProduct_eq hε.le hk hk' hχs hx (mul_pos hr0 hm)]
    have hp : pairPoint x.1 = (seamInclusion w + r • yA, seamInclusion w + r • yB) := by
      simp only [pairPoint, x, V, unitPair, map_add, map_smul]
      rw [show pairSize yA yB = m from rfl]
      refine Prod.ext ?_ ?_ <;> match_scalars <;> field_simp <;> ring
    have hu : (fun i => pairMotion x.1 (x.2 i)) = fun i =>
        (seamInclusion (v i).1 + r • (v i).2.1, seamInclusion (v i).1 + r • (v i).2.2) :=
      funext fun i => by
        simp only [pairMotion, x, V, unitPair, unitMotion, map_add, map_smul]
        rw [show pairSize yA yB = m from rfl]
        refine Prod.ext ?_ ?_ <;> match_scalars <;> field_simp <;> ring
    rw [hp, hu]
  rw [heq]
  exact (hmod x hx).2.2 (r * K) x₀ hx₀ hdist

end QuantisationTheory.BVBFV.CrossPropagator

end
