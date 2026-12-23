import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.CkMonotone

/-!
# The replacement of a braid, read backwards

If one link carries a pure braid in a ball and another one straight strands, then after an
isotopy the second carries the inverse braid in a smaller ball and the first straight strands
there: the braid and its inverse, one above the other, cancel.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.BraidWord

open Layer

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {c a m : ℕ} {L L' : ProperLink J M c a} {o : ManifoldOrientation J M} {w : BraidWord m}

/-- A replacement of a pure braid by straight strands is, up to isotopy, a replacement of the
inverse braid in the opposite direction. -/
theorem exists_replacesBraid_invWord (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)
    (hr : L.ReplacesBraid o w L') :
    ∃ g g', L'.IsIsotopic g' ∧ g.IsIsotopic L ∧ g'.ReplacesBraid o (invWord w) g := by
  obtain ⟨e, hpos, hin, hin', hag⟩ := hr
  have h : SeesBraidIn e w L := ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, hw, hin⟩
  have hnil : (h.relinkLink isStrands_nil).IsIsotopic L' :=
    h.isIsotopic_relinkLink_nil hin' hag isStrands_nil
  have hwS : IsStrands (strand w) := strand_eq_strands w ▸ isStrands_strands (Layer.ofWord w)
    (by rw [bottom_ofWord, hw, inv_one]) (isSigned_ofWord w)
  have eL : h.relinkLink hwS = L := by
    obtain ⟨circle, arc, hL⟩ := L
    simp only [SeesBraidIn.relinkLink, SeesBraidIn.relink_self]
  rcases eq_or_ne w [] with rfl | hne
  · have hLL' : L.IsIsotopic L' := eL ▸ hnil
    exact ⟨L', L, .symm _ _ hLL', .symm _ _ hLL', e, hpos, hin, hin', hag⟩
  set X := widen le_rfl w with hX
  have hXs : IsSigned X := isSigned_ofWord _
  have hXb : bottom X = 1 := bottom_widen le_rfl hw
  have hw' : Layer.strands X = strand w := by rw [← strand_eq_strands, hX]; simp [widen]
  have hX' : widen le_rfl (invWord w) = inv X := widen_invWord le_rfl w
  have hlen : (invWord w).length = w.length := by simp [invWord]
  have h₁ : IsStrands (Layer.strands ([] ++ widen le_rfl (invWord w) ++ X)) := by
    rw [hX']
    exact isStrands_strands _ (by simp [bottom_append, bottom_inv, hXb]) (hXs.inv.append hXs)
  have h₀ : IsStrands (Layer.strands ([] ++ List.replicate (invWord w).length none ++ X)) :=
    isStrands_strands _ (by simp [bottom_append, bottom_replicate, hXb])
      ((isSigned_replicate _).append hXs)
  refine ⟨h.relinkLink h₀, h.relinkLink h₁, ?_, ?_,
    h.replacesBraid_block hpos le_rfl (toPerm_invWord hw) (invWord_ne_nil hne) [] X h₁ h₀⟩
  · refine isIsotopic_of_type_eq ?_
    have hn := h.relinkClass_nested (pre := []) (post := []) (y := inv X)
      (fun l hl => by simp at hl) hXs.inv (fun l hl => by simp at hl) (by simp [bottom]) 0
    simp only [inv_inv, List.replicate_zero, List.append_nil, List.nil_append] at hn
    rw [← h.relinkClass_eq h₁, List.nil_append, hX', hn, strands_replicate,
      h.relinkClass_eq isStrands_nil]
    exact (Quot.eqvGen_sound (.rel _ _ hnil)).symm
  · refine isIsotopic_of_type_eq ?_
    rw [← h.relinkClass_eq h₀, List.nil_append, h.relinkClass_replicate_append hXb hXs,
      hw', h.relinkClass_eq hwS, eL]

end Canon.BraidWord
