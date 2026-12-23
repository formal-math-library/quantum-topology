import Canon.InfinityFoundations.MappingSpace.Proofs.FatFibres

/-!
# The fibres of the two fat slices

The fat slice `C^{x/}` under a vertex `x` of a simplicial set and the fat slice `C^{/y}` over a
vertex `y` are different simplicial sets, but the fibre of the first over `y` and the fibre of the
second over `x` are the same: a simplex of either is a prism of arrows from `x` to `y`.

## Main results

* `SharedLemmasB.FatSliceFibres.exists_iso_fatSliceOverFibre`: the two fibres are isomorphic, with
  the same maps to the mapping space.
-/

universe u

open CategoryTheory Limits Simplicial

namespace SharedLemmasB.FatSliceFibres

open InfinityFoundations

/-- The fibre over `y` of the fat slice under `x` is the fibre over `x` of the fat slice over `y`,
by an isomorphism that keeps the arrow from `x` to `y` which a simplex describes. -/
theorem exists_iso_fatSliceOverFibre {C : SSet.{u}} (x y : C _⦋0⦌) :
    ∃ e : pullback (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ C))
        (SSet.const y : Δ[0] ⟶ C) ≅ fatSliceOverFibre x y,
      e.hom ≫ fatSliceOverFibreToMapSpace x y = fatSliceUnderFibreToMapSpace x y := by
  have h1 := isIso_fatSliceOverFibreToMapSpace (x := x) (y := y)
  have h2 := isIso_fatSliceUnderFibreToMapSpace (x := x) (y := y)
  have h : ∃ e : fatSliceUnderFibre x y ≅ fatSliceOverFibre x y,
      e.hom ≫ fatSliceOverFibreToMapSpace x y = fatSliceUnderFibreToMapSpace x y :=
    ⟨asIso (fatSliceUnderFibreToMapSpace x y) ≪≫
      (asIso (fatSliceOverFibreToMapSpace x y)).symm, by simp⟩
  exact h

end SharedLemmasB.FatSliceFibres
