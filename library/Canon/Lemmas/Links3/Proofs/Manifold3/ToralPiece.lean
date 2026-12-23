import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Lemmas.Links3.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents
import Canon.Lemmas.Manifold3.ToroidalBoundaryTori
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Cut
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Published3.Manifold3.ToralPiece
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Toral pieces and bicollared annuli in the proofs about torus decompositions

The pieces of a 3-manifold cut along tori are described there by the components of the boundary and
not by a list of tori. A product neighbourhood of a properly embedded annulus is a bicollar of the
annulus.

## Main results

* `isToralPiece_iff`: toral pieces.
* `isBand_iff`: product neighbourhoods of properly embedded annuli.
-/

open scoped unitInterval

namespace Published3.Links.ToralPiece

/-- A space is a **toral piece** in the sense of the proofs if and only if it is one officially and
has a boundary. -/
theorem isToralPiece_iff {X : Type} [TopologicalSpace X] :
    NormalSurfaces.TorusUniqueness.IsToralPiece X ↔
      IsToralPiece X ∧ (TopManifold.boundary 3 X).Nonempty := by
  have hor' := Export.isOrientableManifold_iff_orientation (M := X) (n := 3) (by norm_num)
  constructor
  · rintro ⟨hc, hconn, hor, hirr, hne, htor, hinj⟩
    obtain ⟨hm, ho⟩ := hor'.1 hor
    rw [← hm.boundary_eq_other] at hne htor hinj
    exact ⟨⟨hc, hconn, hm, ho, (isIrreducible_iff.1 hirr).2,
      Manifold3.hasToroidalBoundary_of_forall_component hm htor, hinj⟩, hne⟩
  · rintro ⟨⟨hc, hconn, hm, ho, hirr, htor, hinj⟩, hne⟩
    refine ⟨hc, hconn, hor'.2 ⟨hm, ho⟩, isIrreducible_iff.2 ⟨hm, hirr⟩, ?_, ?_, ?_⟩ <;>
      rw [← hm.boundary_eq_other]
    exacts [hne, fun x hx => htor.nonempty_homeomorph_torus hx, hinj]

/-- In a 3-manifold, a map is a **product neighbourhood of a properly embedded annulus** if and only
if it is the bicollar of an annulus that meets the boundary of the manifold in its two rims. -/
theorem isBand_iff {X : Type} [TopologicalSpace X] (hX : TopManifold.IsTopologicalManifold 3 X)
    (c : (Circle × I) × ℝ → X) :
    NormalSurfaces.AnnulusCut.IsBand c ↔ ∃ (f : C(Circle × I, X)) (C : f.Bicollar),
      ⇑C.toFun = c ∧ ∀ p, f p ∈ TopManifold.boundary 3 X ↔ p.2 = 0 ∨ p.2 = 1 := by
  rw [hX.boundary_eq_other]
  constructor
  · intro h
    have hc := h.isOpenEmbedding.continuous
    exact ⟨⟨fun p => c (p, 0), by fun_prop⟩, ⟨⟨c, hc⟩, h.isOpenEmbedding, fun _ => rfl⟩, rfl,
      fun p => h.mem_boundary (p, 0)⟩
  · rintro ⟨f, C, rfl, h⟩
    exact .of_collar C.isOpenEmbedding fun p => C.zero p ▸ h p

end Published3.Links.ToralPiece
