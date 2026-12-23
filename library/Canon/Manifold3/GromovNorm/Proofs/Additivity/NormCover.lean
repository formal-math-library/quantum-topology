/-
The universal covering computes the norm along injective tori and the boundary.
-/
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.Manifold3.ToriComponents
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Cover
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Setting
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Lifts
import Canon.Manifold3.ToroidalBoundary
import Canon.TopManifold.RelativeFundamentalClass

/-!
# The universal covering as a norm covering

For a compact orientable irreducible 3-manifold with toroidal boundary and infinite fundamental
group the universal covering satisfies `Manifold3.Additivity.IsNormCover` for every set whose
components are tori and for the boundary.

## Main results

* `Manifold3.Additivity.exists_normCover`: the covering.
-/

open Set Topology TopManifold SingularSubdivision
open scoped Manifold ContDiff Pointwise

noncomputable section

universe u

namespace Manifold3.Additivity

/-- The deck transformations that keep a component over a torus commute. -/
theorem commute_of_component_torus {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    {T : Set X} {e : E} (he : p e ∈ T) (φ : ↥(connectedComponentIn T (p e)) ≃ₜ Circle × Circle)
    {g h : deckTransformations p}
    (hg : (g : E ≃ₜ E) '' connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e)
    (hh : (h : E ≃ₜ E) '' connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e) :
    Commute g h := by
  have hθ : IsCoveringMap (φ.symm ∘ Prod.map Circle.exp Circle.exp) :=
    (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).homeomorph_comp φ.symm
  have : LocallyPathConnectedSpace ↥(connectedComponentIn T (p e)) :=
    (hθ.isQuotientMap (φ.symm.surjective.comp
      (Circle.exp_surjective.prodMap Circle.exp_surjective))).locallyPathConnectedSpace
  rw [connectedComponentIn_preimage hp.continuous he] at hg hh
  exact hp.commute_of_image_component (fun t a b => torus_loops_commute φ t a b)
    (mem_connectedComponentIn he) hg hh

variable {M : Type u} [TopologicalSpace M]

/-- **The universal covering computes the norm.** -/
theorem exists_normCover [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : HasToroidalBoundary M) {S : Set M}
    (hS : ∀ y ∈ S, Nonempty (↥(connectedComponentIn S y) ≃ₜ Circle × Circle))
    (x : M) (hinf : Infinite (FundamentalGroup M x)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, M)),
      IsNormCover p S (manifoldBoundary (2 + 1) M) ∧ SimplyConnectedSpace E ∧
        LocallyPathConnectedSpace E ∧ NormalSpace E := by
  obtain ⟨E, _, p, hp, hs, hsc, hlpc, -, hn⟩ := exists_universalCover (M := M)
  have := noncompactSpace_of_infinite hp hs hinf
  obtain ⟨k, ⟨eA⟩⟩ := hbd
  refine ⟨E, inferInstance, ⟨p, hp.continuous⟩, ⟨hp, fun e e' h => ?_, fun g e h => ?_,
    fun {n} ρ => ?_, hasFillings_cover hor hirr hp, cocyclesVanish hp, ?_⟩, hsc, hlpc, hn⟩
  · exact (hp.existsUnique_deck h).exists
  · exact hp.deck_eq_of_apply_eq (h := 1) h
  · obtain ⟨e, he⟩ := hs (ρ (stdSimplex.vertex 0))
    obtain ⟨τ, -, hτ⟩ := hp.exists_lift_simplex ρ (stdSimplex.vertex 0) he
    exact ⟨τ, ContinuousMap.ext hτ⟩
  · intro T hT e he g h hg hh
    have hφ : Nonempty (↥(connectedComponentIn T (p e)) ≃ₜ Circle × Circle) := by
      rcases hT with rfl | rfl
      · exact hS _ he
      · exact nonempty_homeomorph_component_tori eA he
    exact commute_of_component_torus hp he hφ.some hg hh

end Manifold3.Additivity
