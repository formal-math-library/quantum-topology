/-
The readings of the joined propagator near the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.FstPairReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamPairReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SndPairReadings

/-!
# The joined propagator near the seam

Continued to pairs with a point on the seam by the propagators of the pieces at the copies of the
seam, the joined propagator and the kernel of the joined representatives have readings of less
than half the orders near all such pairs off the diagonal of the seam.

## Main results

* `QuantisationTheory.BVBFV.hasHalfReadings_joinedEta`
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ : ℝ}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n}

/-- **The joined propagator has readings near the seam.** -/
theorem hasHalfReadings_joinedEta (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (hflux : HasUnitFlux G B gf₁ gf₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) :
    HasHalfReadings G.seam p t (seamExtendedEta G c₁ c₂ p eta)
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) :=
  { both := fun _ _ hne => isHalfReading_joinedEta_both c₁ c₂ hC hpos hneg hflux hJ hval hne
    fst := fun s _ hy => isHalfReading_joinedEta_fst c₁ c₂ hC hpos hneg hflux hJ hval s hy
    snd := fun _ s hx => isHalfReading_joinedEta_snd c₁ c₂ hC hpos hneg hflux hJ hval hx s }

end QuantisationTheory.BVBFV

end
