/-
The morphisms that the vertices of basis webs of the B2 spider stand for.
-/
import Canon.Skein.Spider.B2Web

/-!
# The vertices of basis webs

## Main results

* `Skein.B2.expandClass_vertex`: in the pictures of basis webs the vertex with four legs stands for
  the tetravalent vertex, and the others stand for the trivalent vertex in its three positions.
-/

namespace Skein.B2

open CategoryTheory PresentedBicategory PlanarWebSignature Strand

universe u

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- **What the vertices of basis webs stand for.**  In the drawings by `extendedSignature` the
vertex with four legs is the tetravalent vertex, the web of a double edge less two arcs, and the
vertex `some i` is the trivalent vertex in the position `i`. -/
theorem expandClass_vertex :
    expandClass v (Quot.mk _ (⟨[([], .vertex none, [])], by repeat' constructor⟩ :
      extendedSignature.Web [] [single, single, single, single])) = tetravalentVertex v ∧
    ∀ i : Fin 3, expandClass v (Quot.mk _ (⟨[([], .vertex (some i), [])],
        ⟨rfl, rfl, rfl, List.append_nil _⟩⟩ : extendedSignature.Web [] (signature.legs i))) =
      PlanarWebCategory.homMk (layer K [] (.vertex i) [])
        (by exact ι_mem_cells ⟨rfl, rfl, rfl, List.append_nil _⟩) :=
  ⟨PlanarWebCategory.homMk_congr (by simp [expand, expandPiece, layer]),
    fun i => PlanarWebCategory.homMk_congr (by simp [expand, expandPiece, layer])⟩

end Skein.B2
