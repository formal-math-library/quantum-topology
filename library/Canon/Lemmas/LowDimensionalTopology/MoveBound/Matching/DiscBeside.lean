/-
On a tight surface paths side by side cut off discs of one kind.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.LadderCochain
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.PairShift
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.ReplaceOpposite

/-!
# The discs of paths side by side on a tight surface

When a point of the second path is in the disc of the first and the paths are disjoint, all of the
second path and its disc are in that disc, so a copy of the second disc would make the surface
lighter.  Otherwise either disc can be copied into the place of the other, so that they are as
heavy, lie on the same side, and have equally many flags away from bigons.

## Main results

* `LowDimensionalTopology.Matching.Sheet.Path.IsBeside.card_innerPts_add_le`: the nested case.
* `LowDimensionalTopology.Matching.Sheet.IsTight.sameSector_card_eq`: **the discs of paths side by side**.
-/

namespace LowDimensionalTopology.Matching.Sheet

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ} [NeZero n] {R : Rim n} {S : Sheet R} {m : ℕ}

/-- **A disjoint path with a point in the disc of the other is in it with its disc**: the points
of that disc and of the path are inner points of the first. -/
theorem Path.IsBeside.card_innerPts_add_le {P Q : S.Path m} (hc : S.IsConnected)
    (hPQ : ∀ i j, P.pt i ≠ Q.pt j) {A B : Set (R.Flag S.pts)}
    (hA : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ A)
    (hB : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ B)
    (hAf : ∀ x, ¬ (x ∈ A ↔ R.changePolygon S.pts x ∈ A) ↔ x ∈ P.flags)
    (hBf : ∀ x, ¬ (x ∈ B ↔ R.changePolygon S.pts x ∈ B) ↔ x ∈ Q.flags) {i₀ : Fin (m + 2)}
    (h₀ : Q.pt i₀ ∈ S.piecePts A) :
    (∀ i, P.pt i ∉ S.piecePts B) ∧
      (S.innerPts Q B).card + (m + 2) ≤ (S.innerPts P A).card := by
  classical
  have hsubA : ∀ x, ¬ (x ∈ A ↔ R.changePolygon S.pts x ∈ A) → x ∈ P.flags := fun x => (hAf x).1
  -- all of the second path is inside
  have hstep : ∀ i, Q.pt i ∈ S.piecePts A → Q.pt (i + 1) ∈ S.piecePts A := by
    intro i h
    have hin := flagAt_mem_of_mem_innerPts hA.mem₁ hsubA
      (mem_innerPts.2 ⟨h, fun j => hPQ j i⟩) (Q.pt_mem i) (Q.level i) true
    rw [← hA.mem₀, show S.changeEnd (S.flagAt (Q.pt i) (Q.pt_mem i) (Q.level i) true) =
      S.flagAt (Q.pt (i + 1)) (Q.pt_mem _) (Q.level i) true from
      Subtype.ext (by simp [flagAt, changeEnd_val, Q.mate_pt])] at hin
    exact mem_piecePts.2 ⟨_, mem_chordPts.2 ⟨Q.pt_mem _, true, hin⟩⟩
  have hall : ∀ i, Q.pt i ∈ S.piecePts A := fun i => by
    have : ∀ t : ℕ, Q.pt (cyc m (i₀.val + t)) ∈ S.piecePts A := fun t => by
      induction t with
      | zero => rwa [add_zero, cyc_val]
      | succ t ih => rw [← add_assoc, cyc_succ]; exact hstep _ ih
    simpa [show i₀.val + (i.val + (m + 2) - i₀.val) = i.val + (m + 2) by omega, cyc_add_self,
      cyc_val] using this (i.val + (m + 2) - i₀.val)
  have hQA : ∀ i k b, S.flagAt (Q.pt i) (Q.pt_mem i) k b ∈ A := fun i =>
    flagAt_mem_of_mem_innerPts hA.mem₁ hsubA (mem_innerPts.2 ⟨hall i, fun j => hPQ j i⟩)
      (Q.pt_mem i)
  have hflags : ∀ x ∈ Q.flags, x ∈ A := by
    rintro ⟨⟨k, p, b⟩, hp⟩ ⟨i, -, hp'⟩
    dsimp only at hp'
    rcases hp' with rfl | rfl <;> exact hQA _ k b
  -- the second disc is inside
  have hBA : B ⊆ A := by
    have hW : A ∪ B = A := by
      refine P.eq_of_frontier_subset hc hA hAf (fun x => or_congr (hA.mem₀ x) (hB.mem₀ x))
        (fun x => or_congr (hA.mem₁ x) (hB.mem₁ x))
        (fun x hx => hx.elim (hA.interior x) (hB.interior x)) Set.subset_union_left fun x hx => ?_
      by_contra hne
      have eA : x ∈ A ↔ R.changePolygon S.pts x ∈ A := not_not.1 fun e => hne (hsubA x e)
      by_cases hxA : x ∈ A
      · exact hx (iff_of_true (Or.inl hxA) (Or.inl (eA.1 hxA)))
      · refine hxA (hflags x ((hBf x).1 fun eB => hx ?_))
        simp only [Set.mem_union, ← eA, hxA, false_or]
        exact eB
    exact Set.union_eq_left.1 hW
  have hpts : ∀ x ∈ S.piecePts B, x ∈ S.piecePts A := fun x hx => by
    obtain ⟨k, hk⟩ := mem_piecePts.1 hx
    obtain ⟨hx', b, hb⟩ := mem_chordPts.1 hk
    exact mem_piecePts.2 ⟨k, mem_chordPts.2 ⟨hx', b, hBA hb⟩⟩
  have hP : ∀ i, P.pt i ∉ S.piecePts B := fun i hi => by
    have hin := flagAt_mem_of_mem_innerPts hB.mem₁ (fun x => (hBf x).1)
      (mem_innerPts.2 ⟨hi, fun j => (hPQ i j).symm⟩) (P.pt_mem i) (P.level i)
    refine (hAf _).2 ⟨i, rfl, Or.inl rfl⟩ (iff_of_true (hBA (hin true)) ?_)
    rw [changePolygon_flagAt]
    exact hBA (hin _)
  refine ⟨hP, ?_⟩
  have hcard : (Finset.univ.image Q.pt).card = m + 2 := by
    rw [Finset.card_image_of_injective _ Q.pt_injective, Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← Finset.card_union_of_disjoint (by
    simp only [innerPts]
    exact Finset.sdiff_disjoint)]
  refine Finset.card_le_card fun x hx => mem_innerPts.2 ?_
  rcases Finset.mem_union.1 hx with h | h
  · exact ⟨hpts x (mem_innerPts.1 h).1, fun i e => hP i (e ▸ (mem_innerPts.1 h).1)⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨hall j, fun i => hPQ i j⟩

/-- **A disc is no lighter than one beside it that can take its copy**, and if as light it is on
the same side and has no fewer flags away from bigons. -/
theorem IsTight.card_innerPts_le (hS : S.IsTight) {σ : Fin n × ℤ → Bool}
    (hσ : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → σ y = !σ x) {P Q : S.Path m}
    {A B : Set (R.Flag S.pts)}
    (hA : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ A)
    (hB : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ B)
    (hAf : ∀ x, ¬ (x ∈ A ↔ R.changePolygon S.pts x ∈ A) ↔ x ∈ P.flags)
    (hBf : ∀ x, ¬ (x ∈ B ↔ R.changePolygon S.pts x ∈ B) ↔ x ∈ Q.flags)
    (hAc : FlagSurface.IsConnected (S.changeEnd.subtypePerm hA.mem₀)
      ((R.changeSide S.pts).subtypePerm hA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ A).subtypePerm (cutPerm_mem_iff _)))
    (hA₁ : eulerChar (S.changeEnd.subtypePerm hA.mem₀) ((R.changeSide S.pts).subtypePerm hA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ A).subtypePerm (cutPerm_mem_iff _)) = 1)
    (hB₁ : eulerChar (S.changeEnd.subtypePerm hB.mem₀) ((R.changeSide S.pts).subtypePerm hB.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ B).subtypePerm (cutPerm_mem_iff _)) = 1)
    (h : P.IsBeside Q) (hm : ∀ i, Q.pt i ∈ S.piecePts A → σ (Q.pt i) = σ (P.pt i)) :
    (S.innerPts Q B).card ≤ (S.innerPts P A).card ∧
      ((S.innerPts P A).card = (S.innerPts Q B).card →
        (S.flagAt (P.pt 0) (P.pt_mem 0) (P.level 0) true ∈ A ↔
          S.flagAt (Q.pt 0) (Q.pt_mem 0) (Q.level 0) true ∈ B) ∧
        Nat.card {x // x ∈ B ∧ ¬ S.InBigon x} ≤ Nat.card {x // x ∈ A ∧ ¬ S.InBigon x}) := by
  obtain ⟨D, rfl, rfl, rfl, rfl⟩ : ∃ D : S.PiecePair m, D.P = P ∧ D.Q = Q ∧ D.A = A ∧ D.B = B :=
    ⟨⟨P, Q, A, B, σ, hσ, hA, hB, hAf, hBf, h, hm⟩, rfl, rfl, rfl, rfl⟩
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ D.A) fun x => ¬ S.InBigon x),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ D.B) fun x => ¬ S.InBigon x)]
  by_cases hs : D.SameSector
  · exact (D.card_innerPts_le hs hS hAc hA₁ hB₁).imp_right fun f e => ⟨hs, f e⟩
  · obtain ⟨S', hS', hle⟩ :=
      D.exists_replace_opposite hS.isMinimal.1 hS.isConnected hAc hA₁ hB₁ hs
    have := hS.isMinimal.2 S' hS'
    exact ⟨by omega, fun e => absurd e (by omega)⟩

/-- **On a tight surface paths side by side cut off discs on the same side with equally many flags
away from bigons.** -/
theorem IsTight.sameSector_card_eq (hS : S.IsTight) {σ : Fin n × ℤ → Bool}
    (hσ : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → σ y = !σ x) {P Q : S.Path m}
    {A B : Set (R.Flag S.pts)}
    (hA : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ A)
    (hB : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ B)
    (hAf : ∀ x, ¬ (x ∈ A ↔ R.changePolygon S.pts x ∈ A) ↔ x ∈ P.flags)
    (hBf : ∀ x, ¬ (x ∈ B ↔ R.changePolygon S.pts x ∈ B) ↔ x ∈ Q.flags)
    (hAc : FlagSurface.IsConnected (S.changeEnd.subtypePerm hA.mem₀)
      ((R.changeSide S.pts).subtypePerm hA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ A).subtypePerm (cutPerm_mem_iff _)))
    (hBc : FlagSurface.IsConnected (S.changeEnd.subtypePerm hB.mem₀)
      ((R.changeSide S.pts).subtypePerm hB.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ B).subtypePerm (cutPerm_mem_iff _)))
    (hA₁ : eulerChar (S.changeEnd.subtypePerm hA.mem₀) ((R.changeSide S.pts).subtypePerm hA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ A).subtypePerm (cutPerm_mem_iff _)) = 1)
    (hB₁ : eulerChar (S.changeEnd.subtypePerm hB.mem₀) ((R.changeSide S.pts).subtypePerm hB.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ B).subtypePerm (cutPerm_mem_iff _)) = 1)
    (h : P.IsBeside Q) (hsame : (∀ i, σ (Q.pt i) = σ (P.pt i)) ∨ ∀ i j, P.pt i ≠ Q.pt j) :
    (S.flagAt (P.pt 0) (P.pt_mem 0) (P.level 0) true ∈ A ↔
        S.flagAt (Q.pt 0) (Q.pt_mem 0) (Q.level 0) true ∈ B) ∧
      Nat.card {x // x ∈ A ∧ ¬ S.InBigon x} = Nat.card {x // x ∈ B ∧ ¬ S.InBigon x} := by
  by_cases hm : (∀ i, Q.pt i ∈ S.piecePts A → σ (Q.pt i) = σ (P.pt i)) ∧
      ∀ i, P.pt i ∈ S.piecePts B → σ (P.pt i) = σ (Q.pt i)
  · have h₁ := hS.card_innerPts_le hσ hA hB hAf hBf hAc hA₁ hB₁ h hm.1
    have h₂ := hS.card_innerPts_le hσ hB hA hBf hAf hBc hB₁ hA₁ h.symm hm.2
    have e := le_antisymm h₂.1 h₁.1
    exact ⟨(h₁.2 e).1, le_antisymm (h₂.2 e.symm).2 (h₁.2 e).2⟩
  · exfalso
    rcases not_and_or.1 hm with hm | hm <;> push Not at hm <;> obtain ⟨i₀, hi₀, hne⟩ := hm
    · have hPQ := hsame.resolve_left fun e => hne (e i₀)
      obtain ⟨hP, hlt⟩ := Path.IsBeside.card_innerPts_add_le hS.isConnected hPQ hA hB hAf hBf hi₀
      have := (hS.card_innerPts_le hσ hB hA hBf hAf hBc hB₁ hA₁ h.symm
        (fun i hi => absurd hi (hP i))).1
      omega
    · have hPQ := hsame.resolve_left fun e => hne (e i₀).symm
      obtain ⟨hQ, hlt⟩ := Path.IsBeside.card_innerPts_add_le hS.isConnected
        (fun i j => (hPQ j i).symm) hB hA hBf hAf hi₀
      have := (hS.card_innerPts_le hσ hA hB hAf hBf hAc hA₁ hB₁ h
        (fun i hi => absurd hi (hQ i))).1
      omega

end LowDimensionalTopology.Matching.Sheet
