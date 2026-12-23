import Canon.Other.Proofs.Lemmas.Combinatorics.FormPerm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Diagram
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rotation of closed braid words

A cyclic rotation of a word renumbers the crossings of the closed-up diagram, so it does not
change the skein value.
-/

noncomputable section

namespace Canon

namespace BraidWord

open BraidGroup SkeinState

variable {n : ℕ}

/-- Moving the first letter to the end renumbers the letters, keeping which follows which. -/
lemma exists_equiv_rotate (a : Fin (n - 1) × Bool) (w : BraidWord n) :
    ∃ e : Fin (w ++ [a]).length ≃ Fin (w.length + 1),
      (∀ c, (a :: w).get (e c) = (w ++ [a]).get c) ∧
      ∀ p c, Touches (w ++ [a]) c p →
        nextCrossing (a :: w) p (e c) = e (nextCrossing (w ++ [a]) p c) := by
  classical
  let e : Fin (w ++ [a]).length ≃ Fin (w.length + 1) :=
    (finCongr (by simp)).trans (finRotate (w.length + 1))
  have hval : ∀ c, (e c : ℕ) = ((c : ℕ) + 1) % (w.length + 1) := fun c => by
    simp [e, finRotate_apply, Fin.val_add]
  have hget : ∀ c, (a :: w).get (e c) = (w ++ [a]).get c := fun c => by
    have hlt : (c : ℕ) < w.length + 1 := by simpa using c.isLt
    simp only [List.get_eq_getElem, hval]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hc | hc
    · simp [hc]
    · simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hc), List.getElem_append_left hc]
  refine ⟨e, hget, fun p c hc => ?_⟩
  unfold nextCrossing
  have hmap : (List.finRange (w ++ [a]).length).map e = (List.finRange (w.length + 1)).rotate 1 :=
    List.ext_getElem (by simp) fun k h₁ h₂ => by
      simp [List.getElem_rotate, Fin.ext_iff, hval]
  have hT : ∀ d, Touches (a :: w) (e d) p ↔ Touches (w ++ [a]) d p := fun d => by
    unfold Touches
    rw [hget]
  set l := (List.finRange (w ++ [a]).length).filter fun d => Touches (w ++ [a]) d p
  have hl : l.map e = ((List.finRange (w.length + 1)).rotate 1).filter
      fun d => decide (Touches (a :: w) d p) := by
    rw [← hmap, List.filter_map]
    refine congrArg (List.map e) (List.filter_congr fun d _ => ?_)
    simp [hT]
  have hkey : (((List.finRange (w.length + 1)).rotate 1).filter
      fun d => decide (Touches (a :: w) d p)).formPerm =
      ((List.finRange (w.length + 1)).filter
        fun d => decide (Touches (a :: w) d p)).formPerm := by
    rw [List.finRange_succ, List.rotate_cons_succ, List.rotate_zero, List.filter_append]
    conv_rhs => rw [List.filter_cons]
    by_cases h0 : Touches (a :: w) (0 : Fin (w.length + 1)) p
    · rw [if_pos (by simpa using h0)]
      have hnd := (List.nodup_finRange (w.length + 1)).filter
        fun d => decide (Touches (a :: w) d p)
      rw [List.finRange_succ, List.filter_cons, if_pos (by simpa using h0)] at hnd
      have := List.formPerm_rotate_one _ hnd
      rw [List.rotate_cons_succ, List.rotate_zero] at this
      rw [List.filter_cons, if_pos (by simpa using h0), List.filter_nil]
      exact this
    · rw [if_neg (by simpa using h0), List.filter_cons, if_neg (by simpa using h0),
        List.filter_nil, List.append_nil]
  have hmem : c ∈ l := by simpa [l] using hc
  rw [← List.formPerm_map_apply_o e.injective ((List.nodup_finRange _).filter _) hmem, hl, hkey]
  rfl

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R} {g : ℕ → R}
  (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)

/-- Renumbering the crossings does not change the skein value. -/
theorem skeinValue_closureDiagram_eq_of_equiv {w w' : BraidWord n}
    (e : Fin w'.length ≃ Fin w.length) (he : ∀ c, w.get (e c) = w'.get c)
    (hnext : ∀ p c, w'.Touches c p → w.nextCrossing p (e c) = e (w'.nextCrossing p c)) :
    w'.closureDiagram.skeinValue hg = w.closureDiagram.skeinValue hg := by
  classical
  have hcard : w.length = w'.length := by simpa using Fintype.card_congr e.symm
  have hT : ∀ c p, w.Touches (e c) p ↔ w'.Touches c p := fun c p => by
    unfold Touches
    rw [he]
  have hfree : w.closureDiagram.numFreeCircles = w'.closureDiagram.numFreeCircles := by
    simp only [closureDiagram]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h c => (hT c p).not.1 (h (e c)), fun h c =>
      e.apply_symm_apply c ▸ (hT (e.symm c) p).not.2 (h _)⟩
  have hperm : ∀ u : Fin w'.length × Bool,
      w.closureDiagram.visitPerm (e u.1, u.2) =
        (e (w'.closureDiagram.visitPerm u).1, (w'.closureDiagram.visitPerm u).2) := fun u => by
    have hx : w.exitPos (e u.1, u.2) = w'.exitPos u := by
      unfold exitPos
      simp only [he]
    have h₁ := w.visitPerm_closureDiagram (e u.1, u.2)
    simp only [hx, hnext _ _ (w'.touches_exitPos u), he] at h₁
    exact h₁.trans (congrArg (fun x : Fin w'.length × Bool => (e x.1, x.2))
      (w'.visitPerm_closureDiagram u)).symm
  have hS : (Finset.univ : Finset (Fin w'.length)).map ⟨e, e.injective⟩ = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun x => Finset.mem_map.2 ⟨e.symm x, by simp, by simp⟩
  have h := (LinkDiagram.isSkeinFunction_skeinFunction hg w.length
    w.closureDiagram.numFreeCircles).eq_of_isReturn
    (LinkDiagram.isSkeinFunction_skeinFunction hg w'.length w'.closureDiagram.numFreeCircles)
    e.injective (E := []) (fun c => by simp [hfree]) (by simp) (by simp) (by simp)
    (fun a _ => ⟨(e.symm a.1, a.2), [], Prod.ext (e.apply_symm_apply a.1).symm rfl, by simp⟩)
    (σ := w.closureDiagram.visitPerm) (σ' := w'.closureDiagram.visitPerm)
    (fun u => ⟨[], (hperm u : _), by simp⟩) (hS.symm ▸ w.isFlat_visitPerm_closureDiagram)
    w'.isFlat_visitPerm_closureDiagram
    (Finset.card_univ.trans (Fintype.card_fin _) |>.le.trans hcard.ge)
    (Finset.card_univ.trans (Fintype.card_fin _)).le w.closureDiagram.upperVisit
  erw [hS] at h
  unfold LinkDiagram.skeinValue
  refine Eq.trans ?_ h.symm
  congr 1
  funext c
  exact congrArg (fun a => !a.2) (he c).symm

/-- The first letter may be moved to the end. -/
theorem skeinValue_closureDiagram_rotate (a : Fin (n - 1) × Bool) (w : BraidWord n) :
    (closureDiagram (w ++ [a])).skeinValue hg = (closureDiagram (a :: w)).skeinValue hg :=
  have ⟨e, hget, hnext⟩ := exists_equiv_rotate a w
  skeinValue_closureDiagram_eq_of_equiv hg (w := a :: w) e hget hnext

end BraidWord

end Canon
