import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Moves

/-!
# Stabilisation of closed braids

A letter that joins a new last strand to the old ones, with either sign, is ascending wherever
the other crossings are, so it does not change the skein value.
-/

noncomputable section

namespace Canon

namespace BraidWord

open BraidGroup SkeinState

/-- The same word read on one more strand. -/
def addStrand {n : ℕ} (w : BraidWord (n + 1)) : BraidWord (n + 1 + 1) :=
  w.map (Prod.map Fin.castSucc id)

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R} {g : ℕ → R}
  (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)

/-- Stabilisation, with either sign. -/
theorem skeinValue_closureDiagram_stabilisation {n : ℕ} (b : Bool) (w : BraidWord (n + 1)) :
    (closureDiagram ((Fin.last n, b) :: addStrand w)).skeinValue hg =
      w.closureDiagram.skeinValue hg := by
  classical
  have hlen : (addStrand w).length = w.length := List.length_map ..
  let G : Fin (n + 1 - 1) → Fin (n + 1 + 1 - 1) := Fin.castSucc
  set i : Fin (n + 1 + 1 - 1) := Fin.last n
  let e : Fin ((i, b) :: addStrand w).length ≃ Fin (w.length + 1) :=
    finCongr (by simp [hlen])
  obtain ⟨F, hF⟩ :=
    exists_isSkeinFunction (X := Fin (w.length + 1) ⊕ Fin (n + 1 + 1)) hg (w.length + 1)
  set l : List (Fin (w.length + 1) × Fin (n + 1 + 1 - 1)) :=
    (0, i) :: w.letters.map (Prod.map Fin.succ G) with hl
  let o : Fin (w.length + 1) ⊕ Fin (n + 1 + 1) → Bool :=
    Sum.elim (Fin.cases (!b) fun c => !(w.get c).2) fun _ => false
  have hletters : l = (letters ((i, b) :: addStrand w)).map (Prod.map e id) := by
    refine List.ext_getElem (by simp [hl, letters, hlen]) fun k h₁ h₂ => ?_
    cases k <;> simp [hl, letters, e, addStrand, G, Fin.ext_iff] <;> rfl
  have ho : ∀ c, o (.inl (e c)) = !(((i, b) :: addStrand w).get c).2 := fun c => by
    refine Fin.cases ?_ (fun c => ?_) c
    · simp [o, e]
    · have : e c.succ = (Fin.cast hlen c).succ := rfl
      rw [this]
      show (!(w.get (Fin.cast hlen c)).2) = !((addStrand w).get c).2
      exact congrArg (fun a => !a.2)
        (List.getElem_map (Prod.map Fin.castSucc id) (l := w) (h := c.isLt)).symm
  rw [← skeinValue_closureDiagram_eq ((i, b) :: addStrand w) hg hF e (by simp [hlen]) hletters ho]
  set τ := closedPerm (w.letters.map (Prod.map (Fin.succ : _ → Fin (w.length + 1))
    G))
  have hnot : (0 : Fin (w.length + 1)) ∉
      (w.letters.map (Prod.map (Fin.succ : _ → Fin (w.length + 1)) G)).map Prod.fst := by
    simp [List.mem_map, letters, Fin.succ_ne_zero]
  have hτ : ∀ c, τ (.inl 0, c) = (.inl 0, c) := closedPerm_apply_of_notMem hnot
  have hlast : ∀ c, τ (.inr (Fin.last (n + 1)), c) = (.inr (Fin.last (n + 1)), !c) := by
    intro c
    cases c
    · exact closedPerm_apply_false _ _
    refine closedPerm_apply_untouched fun a ha => ?_
    obtain ⟨⟨c, j⟩, -, rfl⟩ := List.mem_map.1 ha
    simp [left, right, G, Fin.ext_iff]
    omega
  obtain ⟨hret, hval⟩ := eq_skeinValue_of_strands hg w (Fin.succ_injective _)
    (P := Fin.castSucc) (Fin.castSucc_injective _) (G := G) (fun _ => rfl) (fun _ => rfl)
    (σ := closedPerm l) hF (by omega) (o := o) (fun c => by simp [o])
    (fun p => if p = Fin.last n then [(.inl 0, true), (.inr (Fin.last (n + 1)), false),
      (.inr (Fin.last (n + 1)), true), (.inl 0, false)] else [])
    (fun u hu => by
      refine closedPerm_cons_of_ne _ _ ?_ ?_ ?_ <;> rcases u with ⟨c | p, _ | _⟩ <;> simp_all)
    (fun p => by
      have hL : left i = (Fin.last n).castSucc := rfl
      have hR : right i = Fin.last (n + 1) := rfl
      rcases eq_or_ne p (Fin.last n) with rfl | hp
      · rw [if_pos rfl, hl]
        have e₁ : closedPerm l (.inr (Fin.last n).castSucc, true) = (.inl 0, true) := by
          rw [hl, ← hL, closedPerm_cons_left (a := (0, i)) hnot]
        have e₂ : closedPerm l (.inl 0, true) = (.inr (Fin.last (n + 1)), false) := by
          rw [hl, closedPerm_cons_visit (0, i), if_pos rfl, hR]
          exact hlast true
        have e₃ : closedPerm l (.inr (Fin.last (n + 1)), false) =
            (.inr (Fin.last (n + 1)), true) := closedPerm_apply_false _ _
        have e₄ : closedPerm l (.inr (Fin.last (n + 1)), true) = (.inl 0, false) := by
          rw [hl, ← hR, closedPerm_cons_right (a := (0, i)) hnot]
        have e₅ : closedPerm l (.inl 0, false) = τ (.inr (Fin.last n).castSucc, true) := by
          rw [hl, closedPerm_cons_visit (0, i), if_neg Bool.false_ne_true, hL]
        rw [← hl]
        simp [IsPath, e₁, e₂, e₃, e₄, e₅, τ]
      · rw [if_neg hp]
        refine closedPerm_cons_of_ne _ _ (by simp) ?_ ?_
        · simpa [hL] using hp
        · simp [hR, Fin.castSucc_ne_last])
    (fun p a ha => by
      split_ifs at ha <;> simp at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl <;> simp [Fin.castSucc_ne_last])
    (fun a => by
      rcases a with ⟨c | p, c'⟩
      · refine Fin.cases (Or.inr ⟨Fin.last n, ?_⟩) (fun c => Or.inl ⟨.inl c, rfl⟩) c
        cases c' <;> simp
      · refine Fin.lastCases (Or.inr ⟨Fin.last n, ?_⟩) (fun p => Or.inl ⟨.inr p, rfl⟩) p
        cases c' <;> simp)
  rw [← hval]
  have hflat : IsFlat (closedPerm l) (Finset.univ.map .inl) := by
    have h := isFlat_closedPerm (n := n + 1 + 1) (l := l) ?_
    · rwa [show (l.map Prod.fst).toFinset = Finset.univ from ?_] at h
      refine Finset.eq_univ_iff_forall.2 fun c => ?_
      refine Fin.cases ?_ (fun c => ?_) c <;> simp [hl, letters]
    simp [hl, letters, List.map_map, Function.comp_def]
    exact (List.nodup_finRange _).map (Fin.succ_injective _)
  refine hF.eq_deaden hflat (IsFlat.of_isReturn hret _ w.isFlat_closedPerm_letters) ?_ (by simp)
    fun σ' _ => exists_isAscending_of_isPath (l := [(.inl 0, !o (.inl 0))])
      (v := (.inl 0, !o (.inl 0))) ⟨rfl, rfl⟩ (List.nodup_singleton _) ?_ (by simp)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hy
    simp
  · intro x hx
    simp at hx
    obtain ⟨⟨c, rfl⟩, hc⟩ := hx
    refine Fin.cases ?_ (fun c => ?_) c hc <;> simp

end BraidWord

end Canon
