import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.VisualMeasure

/-!
# Couplings of two boundary spheres

A homomorphism to the isometries is followed on the sphere at infinity by a probability measure on
the product of two spheres with round first marginal, which moves as the Poisson kernel does when a
group element acts on the first factor and its image on the second. Weighting it by the kernel of a
point and projecting to the second factor gives the measure of that point.

## Main definitions

* `Canon.UpperHalfSpace3.IsBoundaryCoupling`
* `Canon.UpperHalfSpace3.targetMeasure`

## Main results

* `Canon.UpperHalfSpace3.IsBoundaryCoupling.isProbabilityMeasure_targetMeasure`
-/

noncomputable section

open MeasureTheory Set

namespace Canon.UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A probability measure on pairs of ideal points with round first marginal that the pairs
`(γ, φ γ)` move by the Poisson kernel. -/
structure IsBoundaryCoupling (φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (P : Measure (IdealSphere × IdealSphere)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  map_fst : P.map Prod.fst = visualMeasure
  map_smul : ∀ γ : Γ, P.map (fun z => (γ.1 • z.1, φ γ • z.2)) =
    P.withDensity fun z => ENNReal.ofReal (poisson (γ.1 default) z.1)

/-- The measure that a point of the source gives to the target sphere. -/
def targetMeasure (P : Measure (IdealSphere × IdealSphere)) (x : UpperHalfSpace3) :
    Measure IdealSphere :=
  (P.withDensity fun z => ENNReal.ofReal (poisson x z.1)).map Prod.snd

/-- The mass that a point gives to a set of the target sphere. -/
theorem targetMeasure_apply (P : Measure (IdealSphere × IdealSphere)) (x : UpperHalfSpace3)
    {A : Set IdealSphere} (hA : MeasurableSet A) :
    targetMeasure P x A = ∫⁻ z in Prod.snd ⁻¹' A, ENNReal.ofReal (poisson x z.1) ∂P := by
  rw [targetMeasure, Measure.map_apply measurable_snd hA, withDensity_apply _ (measurable_snd hA)]

variable {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- The measure of a point is a probability measure. -/
theorem IsBoundaryCoupling.isProbabilityMeasure_targetMeasure (hP : IsBoundaryCoupling φ P)
    (x : UpperHalfSpace3) : IsProbabilityMeasure (targetMeasure P x) := by
  refine ⟨?_⟩
  have hm : Measurable fun θ : IdealSphere => ENNReal.ofReal (poisson x θ) := by fun_prop
  rw [targetMeasure_apply P x MeasurableSet.univ, preimage_univ, Measure.restrict_univ,
    ← lintegral_map hm measurable_fst, hP.map_fst, lintegral_poisson]

end Canon.UpperHalfSpace3

end
