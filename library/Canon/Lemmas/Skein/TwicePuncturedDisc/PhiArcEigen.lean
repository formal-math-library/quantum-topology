/-
Links over the regions that the arcs miss are eigenvectors of the curves `Φ₀`, `Φ₁`, `Φ₃`.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.TwicePuncturedDisc.LoopInvariants
import Canon.Lemmas.Skein.TwicePuncturedDisc.OuterLinear
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcUnit
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiThreeLinear
import Canon.Lemmas.Skein.TwicePuncturedDisc.RightBoxLinear

/-!
# Links that the curves `Φ₀`, `Φ₁`, `Φ₃` pass

A framed link of the thickened twice-punctured disc that lies over a region which the arc `αᵢ`
does not cross can be lifted above the pushed-in curve `Φᵢ`.  The curve is then alone below the
link, where it bounds a disc, so inserting it multiplies the class of the link by
`-(A² + A⁻²)`.  This holds for `Φ₁` and `Φ₃` over the box about the right hole, for `Φ₃` over
the box about the left hole and for `Φ₀` over the outer annulus.  The round loops `x₂`, `x₁` and
`y` lie over these three regions.

## Main results

* `Skein.TwicePuncturedDisc.mk_eq_neg_smul_of_mk_stack_eq`: the algebraic step, for any
  insertion that respects isotopy.
* `Skein.TwicePuncturedDisc.mk_phiOneInsert_of_rightBox`, `mk_phiThreeInsert_of_rightBox`,
  `mk_phiThreeInsert_of_leftBox`, `mk_phiZeroInsert_of_outer`: the four eigenvalue identities.
* `Skein.TwicePuncturedDisc.secondLoop_mem_rightBox`, `firstLoop_mem_leftBox`,
  `outerLoop_sq_ge`: the regions of the three round loops.
-/

open scoped Manifold ContDiff
open Set Real TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The algebraic step.  Let `ins` be an operation on framed links whose class depends only on
the isotopy class of the link and whose value on the empty link has the class `-(c [∅])`.  If
the stack of the empty link on `ins (L₀ ∅)` has the class of the stack of `L₀` on `ins (∅ ∅)`,
where `L₀ ∅` and `∅ ∅` are stacks on the empty link, then `ins L₀` has the class `-(c [L₀])`. -/
theorem mk_eq_neg_smul_of_mk_stack_eq
    {ins : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) →
      FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hiso : ∀ {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)},
      L.IsotopicB L' → SkeinModule.mk (thickenedOrientation orientation) R A (ins L) =
        SkeinModule.mk (thickenedOrientation orientation) R A (ins L'))
    {c : R}
    (hempty : SkeinModule.mk (thickenedOrientation orientation) R A (ins ∅) =
      -(c • SkeinModule.mk (thickenedOrientation orientation) R A ∅))
    {L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hstack : SkeinModule.mk (thickenedOrientation orientation) R A
        ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack (ins (L₀.stack ∅))) =
      SkeinModule.mk (thickenedOrientation orientation) R A
        (L₀.stack (ins ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack ∅)))) :
    SkeinModule.mk (thickenedOrientation orientation) R A (ins L₀) =
      -(c • SkeinModule.mk (thickenedOrientation orientation) R A L₀) := by
  have : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
  rw [hiso (Relation.EqvGen.symm _ _ (FramedLink.stack_empty_isotopic L₀)),
    ← SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.empty_stack_isotopic (ins (L₀.stack ∅))),
    hstack, ← SkeinAlgebra.mk_mul_mk, hiso (FramedLink.stack_empty_isotopic ∅), hempty,
    ← SkeinAlgebra.one_def, mul_neg, mul_smul_comm, mul_one]

/-- **A link over the box about the right hole is an eigenvector of the curve `Φ₁`.**  For a
framed link `L₀` over the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`, inserting the curve `Φ₁`
multiplies the class by `-(A² + A⁻²)`. -/
theorem mk_phiOneInsert_of_rightBox
    {L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiOneInsert L₀) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A L₀) :=
  mk_eq_neg_smul_of_mk_stack_eq R A (mk_phiOneInsert_eq_of_isotopic R A)
    (mk_phiOneInsert_empty R A)
    (mk_stack_phiOne_right_eq R A hL₀ (coe_phiOneInsert _) (coe_phiOneInsert _))

/-- **A link over the box about the right hole is an eigenvector of the curve `Φ₃`.**  For a
framed link `L₀` over the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`, inserting the curve `Φ₃`
multiplies the class by `-(A² + A⁻²)`. -/
theorem mk_phiThreeInsert_of_rightBox
    {L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L₀) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A L₀) :=
  mk_eq_neg_smul_of_mk_stack_eq R A (mk_phiThreeInsert_eq_of_isotopic R A)
    (mk_phiThreeInsert_empty R A)
    (mk_stack_phiThree_right_eq R A hL₀ (coe_phiThreeInsert _) (coe_phiThreeInsert _))

/-- **A link over the box about the left hole is an eigenvector of the curve `Φ₃`.**  For a
framed link `L₀` over the box `[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]`, inserting the curve `Φ₃`
multiplies the class by `-(A² + A⁻²)`. -/
theorem mk_phiThreeInsert_of_leftBox
    {L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiThreeInsert L₀) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A L₀) :=
  mk_eq_neg_smul_of_mk_stack_eq R A (mk_phiThreeInsert_eq_of_isotopic R A)
    (mk_phiThreeInsert_empty R A)
    (mk_stack_phiThree_eq R A hL₀ (coe_phiThreeInsert _) (coe_phiThreeInsert _))

/-- **A link over the outer annulus is an eigenvector of the curve `Φ₀`.**  For a framed link
`L₀` over the points of the disc at distance at least `7 / 2` from the centre, inserting the
curve `Φ₀` multiplies the class by `-(A² + A⁻²)`. -/
theorem mk_phiZeroInsert_of_outer
    {L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (7 / 2 : ℝ) ^ 2 ≤ (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) :
    SkeinModule.mk (thickenedOrientation orientation) R A (phiZeroInsert L₀) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A L₀) :=
  mk_eq_neg_smul_of_mk_stack_eq R A (mk_phiZeroInsert_eq_of_isotopic R A)
    (mk_phiZeroInsert_empty R A)
    (mk_stack_phiZero_outer_eq R A hL₀ (coe_phiZeroInsert _) (coe_phiZeroInsert _))

/-! ### The regions of the round loops -/

/-- The loop `x₂` around the right hole lies over the box `[3 / 4, 13 / 4] × [-5 / 4, 5 / 4]`
about that hole. -/
theorem secondLoop_mem_rightBox (t s : ℝ) :
    ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧
      ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4) := by
  rw [coe_secondLoop]
  have hc := neg_one_le_cos (2 * π * t)
  have hc' := cos_le_one (2 * π * t)
  have hs := neg_one_le_sin (2 * π * t)
  have hs' := sin_le_one (2 * π * t)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change 3 / 4 ≤ 2 + 5 / 4 * cos (2 * π * t)
    linarith
  · change 2 + 5 / 4 * cos (2 * π * t) ≤ 13 / 4
    linarith
  · change -5 / 4 ≤ 5 / 4 * sin (2 * π * t)
    linarith
  · change 5 / 4 * sin (2 * π * t) ≤ 5 / 4
    linarith

/-- The loop `x₁` around the left hole lies over the box `[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]`
about that hole. -/
theorem firstLoop_mem_leftBox (t s : ℝ) :
    ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4) ∧
      ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4) := by
  rw [coe_firstLoop]
  have hc := neg_one_le_cos (2 * π * t)
  have hc' := cos_le_one (2 * π * t)
  have hs := neg_one_le_sin (2 * π * t)
  have hs' := sin_le_one (2 * π * t)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change -13 / 4 ≤ -2 + 5 / 4 * cos (2 * π * t)
    linarith
  · change -2 + 5 / 4 * cos (2 * π * t) ≤ -3 / 4
    linarith
  · change -5 / 4 ≤ 5 / 4 * sin (2 * π * t)
    linarith
  · change 5 / 4 * sin (2 * π * t) ≤ 5 / 4
    linarith

/-- The loop `y` around both holes lies over the points of the disc at distance at least `7 / 2`
from the centre: it is the circle of radius `15 / 4`. -/
theorem outerLoop_sq_ge (t s : ℝ) :
    (7 / 2 : ℝ) ^ 2 ≤ ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 := by
  rw [coe_outerLoop]
  change (7 / 2 : ℝ) ^ 2 ≤ (0 + 15 / 4 * cos (2 * π * t)) ^ 2 + (15 / 4 * sin (2 * π * t)) ^ 2
  nlinarith [sin_sq_add_cos_sq (2 * π * t)]

end Skein.TwicePuncturedDisc
