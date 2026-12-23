import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix

/-!
# Sums over the crossings of a labelled closed braid

On a labelled closure the sum over the crossings of the sign times a symmetric function of the
labels of the strands that meet is the sum over pairs of components of the linking matrix times
that function, the framings on the diagonal.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.crossingLabelSum_eq`
-/

noncomputable section

namespace Canon.BraidGroup

open BraidWord

variable {n : ℕ} {F : SpatialFramedLink} {κ M : Type*} [AddCommGroup M] [IsAddTorsionFree M]

/-- A symmetric sum over the crossings of a labelled closure is the sum weighted by the linking
matrix. -/
theorem IsLabelledClosure.crossingLabelSum_eq {w : BraidWord n} {f : Fin n → Fin F.numComponents}
    (h : IsLabelledClosure (ofWord w) F f) {G : κ → κ → M} (hG : ∀ x y, G x y = G y x)
    (v : Fin F.numComponents → κ) :
    crossingLabelSum G w (v ∘ f) = ∑ j, ∑ k, F.linkingMatrix j k • G (v j) (v k) := by
  classical
  obtain ⟨w', hw, L, hg, strand, e, hs, hf, he⟩ := h
  rw [crossingLabelSum_eq_of_ofWord_eq hG hw.symm]
  let V : w'.closureDiagram.Visits L := ⟨hg, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1,
    fun c => (hs.2.2.1 c).2.1, fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩
  have hlk : ∀ i j : Fin L.numComponents, F.linkingMatrix (e i) (e j) =
      ∑ c : Fin w'.length, if (strand (c, true)).1 = i ∧ (strand (c, false)).1 = j then
        w'.closureDiagram.sign c else 0 := by
    intro i j
    refine (he.linkingMatrix_eq i j).trans ?_
    by_cases hij : i = j
    · subst hij
      exact (dif_pos rfl).trans (V.framingNumber_blackboard i)
    · exact (dif_neg hij).trans (V.linkingNumber_eq_sum_sign hij)
  rw [crossingLabelSum_eq_sum, ← e.sum_comp]
  conv_rhs =>
    enter [2, i]
    rw [← e.sum_comp]
  simp only [hlk, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const_zero]
  have hlab : ∀ b, e (strand (c, b)).1 =
      f (topOf w' c (w'.slotPos (c, w'.closureDiagram.inSlot c b))) := fun b => by
    refine e.eq_symm_apply.1 ?_
    exact ((component_inSlot c b).symm.trans
      (hf.component_eq_slotTop hs (c, w'.closureDiagram.inSlot c b))).trans
        (congrArg (fun p => e.symm (f p)) (slotTop_inSlot c b))
  have hsign : (if (w'.get c).2 then (1 : ℤ) else -1) = w'.closureDiagram.sign c := rfl
  rw [← ite_smul, hsign, hlab, hlab]
  obtain ⟨b₁, hb₁⟩ := exists_inSlot c (show w'.Touches c (left (w'.get c).1) from .inl rfl)
  obtain ⟨b₂, hb₂⟩ := exists_inSlot c (show w'.Touches c (right (w'.get c).1) from .inr rfl)
  have hb : b₁ ≠ b₂ := fun hb => left_ne_right (w'.get c).1 (hb₁.symm.trans (hb ▸ hb₂))
  simp only [Function.comp_apply]
  rw [← hb₁, ← hb₂]
  cases b₁ <;> cases b₂ <;> first | exact absurd rfl hb | rfl | rw [hG]

end Canon.BraidGroup
