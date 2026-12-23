/-
The proof of the cyclic surgery theorem of Culler, Gordon, Luecke and Shalen.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.Boundary
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.Main
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FromInputs
import Canon.Manifold3.CyclicSurgery.Statements
import Canon.Manifold3.Hyperbolisation.Proofs

/-!
# The cyclic surgery theorem

Two slopes with cyclic fillings on the boundary torus of an irreducible manifold without Seifert
fibration are at distance at most one.  Its two consequences are in
`Canon.Manifold3.CyclicSurgery.Proofs.ThreeSlopes` and
`Canon.Manifold3.CyclicSurgery.Proofs.Integrality`.

## Main results

* `Manifold3.slopeDistance_le_one_of_isCyclic_proved`: the distance bound.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Manifold3

open Manifold3.CyclicSurgery

universe u

/-- **Cyclic surgery theorem (Culler–Gordon–Luecke–Shalen).**

Route: the proof of Culler, Gordon, Luecke and Shalen, with these departures.  Two cyclic
fillings bound the first Betti number, and the toroidal case replaces far sides by solid tori,
with no use of the Poincaré conjecture or the knot complement theorem
(`CyclicSurgery.slopeDistance_le_one_of_atoroidalBound`).  An atoroidal manifold has a hyperbolic
interior by `homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`.  The
norm of the curve of characters through its holonomy bounds the distance
(`Hyperbolic.CompleteStructure.exists_curve_slopeDistance_le_one`), unless the tree of an ideal
point gives an essential system that is no fibre, with one of the slopes
(`CyclicSurgery.exists_essentialSystem_of_pole` and
`CyclicSurgery.exists_essentialSystem_of_peripheralAction`, together
`CyclicSurgery.atoroidalBound_of_boundarySlope`).  At such a slope handle addition is
proved on the groups of the stages of a split, by local indicability
(`CyclicSurgery.slopeDistance_le_one_of_essentialSystem`); a slope killed by a class onto the
integers is treated on a doubled coherent surface
(`CyclicSurgery.slopeDistance_le_one_of_longitude`). -/
theorem slopeDistance_le_one_of_isCyclic_proved {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1) (r₁ r₂ : ℤ × ℤ)
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ : Type u) [TopologicalSpace W₁] (W₂ : Type u) [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) (hc₁ : IsCyclic (FundamentalGroup W₁ x₁))
    (x₂ : W₂) (hc₂ : IsCyclic (FundamentalGroup W₂ x₂)) :
    slopeDistance r₁ r₂ ≤ 1 :=
  slopeDistance_le_one_of_inputs
    (fun N _ _ _ _ _ _ _ =>
      homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved N)
    (slopeDistance_le_one_of_essentialSystem
      fun {_} _ _ _ _ _ _ _ hM hirr hsf _ T C hvol hrank {_} {_} h₁ h₂ _ _ _ _ hW₁ hW₂
          x₁ _ x₂ _ _ _ _ _ _ _ _ hφ hslope hfg =>
        slopeDistance_le_one_of_longitude hM hirr hsf T hrank C hvol h₁ h₂ hW₁ hW₂ x₁ x₂ hφ
          hslope hfg)
    hM hirr hsf T r₁ r₂ h₁ h₂ W₁ W₂ hW₁ hW₂ x₁ hc₁ x₂ hc₂

end Manifold3

end
