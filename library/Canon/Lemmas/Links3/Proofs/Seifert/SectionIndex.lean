/-
The indices of a section of a Seifert fibration in the proofs.
-/
import Canon.Lemmas.Links3.Seifert.LocalSection
import Canon.Lemmas.Manifold3.SeifertFibred.IndexSum
import Canon.Published3.Seifert.SectionIndex

/-!
# The indices of a section

The proofs define the index of a section of a Seifert fibration at a point of the base as a winding
number in a positive open tube over a disc of the base.  This is the official index, which is read
from the meridian of a positive fibred solid torus.

## Main results

* `Published3.Links.SectionIndex.hasIndex_iff`: the relations agree.
* `Published3.Links.SectionIndex.sectionIndex_eq`: the numbers agree.
-/

open Manifold3
open scoped Manifold

namespace Published3.Links.SectionIndex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {s : Quotient S.fibres → M} {b : Quotient S.fibres}

/-- The index of the proofs is the official index. -/
theorem hasIndex_iff {d : ℤ} : S.HasIndex o s b d ↔ Seifert.HasSectionIndex S o s b d := by
  constructor
  · intro h
    obtain ⟨V, hV, hb, hsc, hs, hd⟩ := Seifert.exists_fibredTube_of_hasIndex h
    subst hb
    exact ⟨V, hV, rfl, ⟨hsc, hs⟩, hd⟩
  · rintro ⟨V, hV, rfl, hs, h⟩
    exact neg_neg d ▸ (Seifert.hasBoundaryPair_iff_hasIndex hV hs.1 hs.2).1 h

/-- The index as a number is the official one, also where it is zero for want of an index. -/
theorem sectionIndex_eq : S.sectionIndex o s b = Seifert.sectionIndex S o s b := by
  by_cases h : ∃ d, Seifert.HasSectionIndex S o s b d
  · rw [Seifert.sectionIndex, dif_pos h]
    exact (hasIndex_iff.2 h.choose_spec).sectionIndex_eq
  · rw [SeifertFibration.sectionIndex, Seifert.sectionIndex, dif_neg h,
      dif_neg fun ⟨d, hd⟩ => h ⟨d, hasIndex_iff.1 hd⟩]

end Published3.Links.SectionIndex
