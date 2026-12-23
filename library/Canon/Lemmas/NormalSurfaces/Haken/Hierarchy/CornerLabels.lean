/-
The labels of the corners of a listed complex of tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.LabelledNumbers
import Canon.Manifold3.SphereRecognition

/-!
# Labels of corners

## Main results

* `NormalSurfaces.Haken.exists_cornerLabels`.
-/

open Set Function Topology NormalSurface AbstractSimplicialComplex Manifold3
open NormalSurfaces.Retriangulate TetrahedralGluing

namespace NormalSurfaces.Haken

/-- The labels of the corners of a list of tetrahedra, read as numbers of labels. -/
theorem exists_cornerLabels {c : ℕ × List (List ℕ)} (hc : IsTetrahedronList c) :
    ∃ V : Fin (tetraList c).length → Fin 4 → Fin (c.1 + 1),
      (∀ (t : Fin (tetraList c).length) (b : Fin 4), cornerLabel (tetraList c) t b = V t b) ∧
      (∀ t, Injective (V t)) ∧ (∀ t u, range (V t) = range (V u) → t = u) ∧
      (∀ t b, 1 ≤ (V t b : ℕ)) ∧
      (∀ t : Fin (tetraList c).length, (tetraList c)[(t : ℕ)].length = 4) ∧
      tetrahedraSpace c = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ := by
  classical
  obtain ⟨V, hlab, hinj, hset, hmem, hspace⟩ := exists_memberLabels hc
  refine ⟨V, hlab, hinj, hset, fun t b => ?_, fun t => ?_, ?_⟩
  · obtain ⟨l, hl, h⟩ := hmem t
    exact ((hc l hl).2.2 _ ((h _).1 ⟨b, rfl⟩)).1
  · obtain ⟨k, hk, e⟩ := mem_tetraList.1 (List.getElem_mem t.isLt)
    obtain ⟨h4, hnd, hle⟩ := hc k hk
    rw [← e, ← h4]
    refine ((List.perm_ext_iff_of_nodup (nodup_sortLabels _ _) hnd).2 fun v => ?_).length_eq
    rw [mem_sortLabels]
    exact ⟨And.right, fun h => ⟨(hle v h).2, h⟩⟩
  · ext x
    simp only [hspace, mem_iUnion, image_univ, Set.mem_range]

end NormalSurfaces.Haken
