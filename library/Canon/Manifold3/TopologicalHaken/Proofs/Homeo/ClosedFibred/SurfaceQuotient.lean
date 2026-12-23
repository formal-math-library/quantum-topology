/-
The group of a closed orientable surface that is no sphere maps onto a lattice of rank two.
-/
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup

/-!
# Abelian quotients of surface groups

The group of a closed connected orientable surface of positive genus maps onto the free abelian
group of rank two, by the first two generators of its presentation.

## Main results

* `LowDimensionalTopology.ClosedFibred.exists_surjective_surface`: the homomorphism.
-/

open Set Function Metric Topology

namespace LowDimensionalTopology.ClosedFibred

/-- The group of a closed connected orientable surface that is no sphere maps onto the free abelian
group of rank two. -/
theorem exists_surjective_surface {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (h : Canon.IsOrientableManifold 2 X)
    (hint : Canon.manifoldInterior 2 X = univ)
    (hsph : IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : X) :
    ∃ f : FundamentalGroup X x →* Multiplicative (ℤ × ℤ), Surjective f := by
  have := h.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, -, hg⟩ := h.exists_surfaceGroup hint
  obtain ⟨e⟩ := hg x
  cases g with
  | zero =>
    refine (hsph.false (Canon.nonempty_homeomorph_sphere_of_homTwoCard_eq_one h.1
      (Canon.manifoldBoundary_eq_empty_iff.2 hint) ?_).some).elim
    rw [Canon.homTwoCard_eq x,
      Nat.card_congr (e.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2))),
      Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun φ ψ => PresentedGroup.ext fun i => i.1.elim0⟩, inferInstance⟩
  | succ g =>
    let v : Fin (g + 1) × Fin 2 → Multiplicative (ℤ × ℤ) := fun i =>
      if i = (0, 0) then Multiplicative.ofAdd (1, 0)
      else if i = (0, 1) then Multiplicative.ofAdd (0, 1) else 1
    have hv : ∀ r ∈ ({Canon.SurfaceWord.orientableWord (g + 1)} :
        Set (FreeGroup (Fin (g + 1) × Fin 2))), FreeGroup.lift v r = 1 := by
      rintro r rfl
      simp [Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn, Function.comp_def,
        commutatorElement_def]
    refine ⟨(PresentedGroup.toGroup hv).comp e.toMonoidHom,
      Function.Surjective.comp (g := PresentedGroup.toGroup hv)
        (fun z => ⟨PresentedGroup.of (0, 0) ^ z.toAdd.1 *
        PresentedGroup.of (0, 1) ^ z.toAdd.2, ?_⟩) e.surjective⟩
    rw [map_mul, map_zpow, map_zpow, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
    refine Multiplicative.toAdd.injective ?_
    simp [v, toAdd_zpow]

end LowDimensionalTopology.ClosedFibred
