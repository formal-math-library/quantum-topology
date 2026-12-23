/-
The codes of the darts of a cut complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCore
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeCodes

/-!
# The darts of a cut on codes

Each dart of a cut complex has its code, and the maps computed on codes are those of the cut. The
core on codes consists of the cells that are not between parallel discs.

## Main definitions

* `PatternedComplex.Pattern.cutCode`: the code of a dart of the cut.

## Main results

* `IsCompressedBy.rotCode_cutCode` and the like: the maps on codes.
* `IsCompressedBy.inCore_cutCode_iff`, `IsCompressedBy.isQuad_cutCode_iff`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

variable {C : PatternedComplex} (P : C.Pattern)

/-- The code of a dart of the cut. -/
noncomputable def cutCode (d : Fin (C.cut P).size) : CutCode :=
  P.code ((cutEquiv P).symm d)

/-- The code of a dart given by its kind and place. -/
@[simp]
theorem cutCode_cutEquiv (u : P.CutDart) : P.cutCode (cutEquiv P u) = P.code u := by
  simp [cutCode]

/-- Different darts of the cut have different codes. -/
theorem cutCode_injective : Function.Injective P.cutCode :=
  P.code_injective.comp (cutEquiv P).symm.injective

namespace IsCompressedBy

variable {P} {m : CompressedPattern} (h : P.IsCompressedBy m)
include h

/-- The rotation of the cut on codes. -/
theorem rotCode_cutCode (d : Fin (C.cut P).size) :
    m.rotCode (P.cutCode d) = P.cutCode ((C.cut P).rot d) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_rot, cutCode_cutEquiv, cutCode_cutEquiv, h.rotCode_code]

/-- The flip of the cut on codes. -/
theorem flipCode_cutCode (d : Fin (C.cut P).size) :
    m.flipCode (P.cutCode d) = P.cutCode ((C.cut P).flip d) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_flip, cutCode_cutEquiv, cutCode_cutEquiv, h.flipCode_code]

/-- The gluing of the cut on codes. -/
theorem glueCode_cutCode (d : Fin (C.cut P).size) :
    m.glueCode (P.cutCode d) = P.cutCode ((C.cut P).glue d) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_glue, cutCode_cutEquiv, cutCode_cutEquiv, h.glueCode_code]

/-- The rims of the cut on codes. -/
theorem next_cutCode (d : Fin (C.cut P).size) :
    m.cutMaps.next (P.cutCode d) = P.cutCode ((C.cut P).next d) := by
  rw [CodeMaps.next, next_apply]
  show m.rotCode (m.flipCode (P.cutCode d)) = _
  rw [h.flipCode_cutCode, h.rotCode_cutCode]

/-- The kinds of the cut on codes. -/
theorem kindCode_cutCode (d : Fin (C.cut P).size) :
    m.kindCode (P.cutCode d) = ((C.cut P).kind d).code := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_kind, cutCode_cutEquiv, h.kindCode_code]

/-- A code says a dart is of a glued region exactly when it is. -/
theorem kindCode_cutCode_eq_zero_iff (d : Fin (C.cut P).size) :
    m.kindCode (P.cutCode d) = 0 ↔ (C.cut P).kind d = .glued := by
  rw [h.kindCode_cutCode]
  cases (C.cut P).kind d <;> decide

/-- The marks of the cut on codes. -/
theorem markCode_cutCode (d : Fin (C.cut P).size) :
    m.markCode (P.cutCode d) = (C.cut P).mark d := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_mark, cutCode_cutEquiv, h.markCode_code]

/-- A region has four edges on codes exactly when it has in the cut. -/
theorem isQuad_cutCode_iff (d : Fin (C.cut P).size) :
    m.cutMaps.isQuad (P.cutCode d) = true ↔
      (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next d))) = d := by
  rw [CodeMaps.isQuad, decide_eq_true_iff, h.next_cutCode, h.next_cutCode, h.next_cutCode,
    h.next_cutCode, (P.cutCode_injective).eq_iff]

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

/-- A code of the core is that of a dart. -/
theorem exists_cutCode_of_inCore {a : CutCode} (ha : m.inCore a = true) :
    ∃ d, P.cutCode d = a := by
  obtain ⟨L, -, hLM, -, -, -⟩ := h.exists_core hedge
  rw [CompressedPattern.inCore, decide_eq_true_iff, ← hLM, List.mem_map] at ha
  obtain ⟨d, -, rfl⟩ := ha
  exact ⟨d, rfl⟩

/-- **The core on codes** holds exactly the cells outside the parallelity bundle. -/
theorem inCore_cutCode_iff (d : Fin (C.cut P).size) :
    m.inCore (P.cutCode d) = true ↔ ¬ P.IsParallelGap (dartGap ((cutEquiv P).symm d)) := by
  obtain ⟨L, -, hLM, hiff, -, -⟩ := h.exists_core hedge
  rw [CompressedPattern.inCore, decide_eq_true_iff, ← hLM, ← hiff]
  exact List.mem_map_of_injective (f := fun e => P.cutCode e) P.cutCode_injective

/-- The core on codes lists each of its darts once. -/
theorem nodup_coreCodes : m.coreCodes.Nodup := by
  obtain ⟨L, hL, hLM, -, -, -⟩ := h.exists_core hedge
  rw [← hLM]
  exact hL.map P.cutCode_injective

end IsCompressedBy

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
