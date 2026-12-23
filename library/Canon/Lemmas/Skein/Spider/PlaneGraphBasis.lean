/-
The free morphisms of the web category are combinations of plane graphs.
-/
import Canon.Lemmas.Skein.Spider.PlaneGraph
import Canon.Lemmas.WebCategory.FreeSpan

/-!
# The free category of webs consists of plane graphs

With no relations besides isotopy, the webs from the unit object to a word of colours are the formal
linear combinations of labelled plane graphs with these ends, up to isotopy. Relations are applied
inside such graphs.

## Main results

* `Skein.PlanarWebCategory.exists_basis_planeGraph`.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Skein.PlanarWebCategory

open PlanarWebSignature WebDrawing PresentedBicategory

/-- **The labelled plane graphs up to isotopy are a basis of the free webs** from the unit object to
a word of colours: the web made of the layers `d` is its drawing, with the labels that one sees. -/
theorem exists_basis_planeGraph (K : Type u) [CommRing K] (S : PlanarWebSignature)
    (s : List S.Colour) :
    ∃ b : Module.Basis (Quot (@SamePlaneGraph S s)) K
        (𝟙_ (PlanarWebCategory S fun _ _ => (∅ : Set (S.Diagram K))) ⟶ ⟨s⟩),
      ∀ d : S.Web [] s, b (Quot.mk _ ⟨(drawing d.1, view d.1), isPlaneGraph_drawing d⟩) =
        homMk (layerProd K d.1) (prod_mem_cells d.2) := by
  obtain ⟨e, he⟩ := exists_equiv_planeGraph S s
  refine ⟨(Module.Basis.ofRepr freeEquiv).reindex e, fun d => ?_⟩
  rw [Module.Basis.reindex_apply, e.symm_apply_eq.2 (he d).symm]
  exact freeEquiv.injective ((freeEquiv.apply_symm_apply _).trans
    (freeEquiv_ofWebClass (Quot.mk _ d)).symm)

end Skein.PlanarWebCategory
