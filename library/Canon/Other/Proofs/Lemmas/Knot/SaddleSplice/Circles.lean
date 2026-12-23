import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Sides

/-!
# Saddles that make or use up a free circle

If the arcs of a splice lie in one edge, in an edge and a free circle, or in free circles, the
edges of the code stay and its drawing on the second link has a free circle more or less.

## Main results

* `Link.IsSplice.exists_saddle_onEdge`, `Link.IsSplice.exists_saddle_edgeCircle`;
* `Link.IsSplice.exists_saddle_betweenCircles`, `Link.IsSplice.exists_saddle_onCircle`.
-/

noncomputable section

open Set Function

namespace Canon.Link.IsSplice

open LinkDiagram

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L K : Link} {centre : ℝ × ℝ} {radius : ℝ} {e₁ x₁ e₂ x₂ : R3} {A₁ A₂ B₁ B₂ : Set R3}
  (h : IsSplice L K centre radius e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂)
include h

/-- Where one component carries both arcs, a stretch between them is a run of the second link. -/
theorem exists_run_between {i : Fin L.numComponents} {α₁ β₁ α₂ β₂ p q : ℝ}
    (hA₁ : L.curve i '' Icc α₁ β₁ = A₁) (hA₂ : L.curve i '' Icc α₂ β₂ = A₂)
    (hclear : ∀ v ∈ Ioo p q, ¬ L.IsDoublePoint (i, v)) (hpq : p < q) (h₁ : β₁ ≤ p + 1)
    (h₁' : q ≤ α₁ + 1) (out₁ : q ≤ α₁ ∨ β₁ ≤ p) (h₂ : β₂ ≤ p + 1) (h₂' : q ≤ α₂ + 1)
    (out₂ : q ≤ α₂ ∨ β₂ ≤ p) : K.IsRun (L.curve i p) (L.curve i q) (L.curve i '' Icc p q) := by
  refine h.exists_run_of_avoids hpq hclear fun v hv => ?_
  rintro (hm | hm)
  · exact Link.not_mem_image_Icc (by linarith [hv.1]) (by linarith [hv.2])
      (out₁.imp hv.2.trans_le fun e => e.trans_lt hv.1) (hA₁ ▸ hm)
  · exact Link.not_mem_image_Icc (by linarith [hv.1]) (by linarith [hv.2])
      (out₂.imp hv.2.trans_le fun e => e.trans_lt hv.1) (hA₂ ▸ hm)

/-- A free circle with the first arc only gives a run from its exit round to its entry. -/
theorem exists_run_of_circle {D : LinkDiagram} (V : D.Drawing L) {k : Fin D.numFreeCircles}
    {α β : ℝ} (hαβ : α < β) (hβ : β < α + 1) (he : L.curve (V.freeCircle k).1 α = e₁)
    (hx : L.curve (V.freeCircle k).1 β = x₁)
    (hA : L.curve (V.freeCircle k).1 '' Icc α β = A₁)
    (havoid : ∀ v, L.curve (V.freeCircle k).1 v ∉ A₂) :
    K.IsRun x₁ e₁ (L.curve (V.freeCircle k).1 '' Icc β (α + 1)) ∧
      range (L.curve (V.freeCircle k).1) \ cylinderOver (openRoundDisc centre radius) ⊆
        L.curve (V.freeCircle k).1 '' Icc β (α + 1) := by
  set i : Fin L.numComponents := (V.freeCircle k).1
  have hend : L.curve i (α + 1) = e₁ := (L.periodic i α).trans he
  refine ⟨hx ▸ hend ▸ h.exists_run_of_avoids hβ (fun v _ => V.not_isDoublePoint_free k v)
    fun v hv => ?_, ?_⟩
  · rintro (hm | hm)
    exacts [Link.not_mem_image_Icc (by linarith [hv.1]) hv.2 (.inr hv.1) (hA ▸ hm), havoid v hm]
  · rintro y ⟨hy, hout⟩
    rw [← (L.periodic i).image_Icc one_pos α] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    rcases h.le_or_le_of_diff hA he hx hβ hout with e | e
    · obtain rfl : v = α := le_antisymm e hv.1
      exact ⟨v + 1, ⟨hβ.le, le_rfl⟩, L.periodic i v⟩
    · exact ⟨v, ⟨e, hv.2⟩, rfl⟩

/-- A splice of two arcs in one edge cuts a circle off it. -/
theorem exists_saddle_onEdge (hK : K.IsGeneric) {D : LinkDiagram} (V : D.Drawing L)
    {z₁ z₁' : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s t α₁ β₁ α₂ β₂ : ℝ}
    (hE : V.IsEdge z₁ z₁' i s t) (hs : s < α₁) (h₁ : α₁ < β₁) (h₁₂ : β₁ < α₂) (h₂ : α₂ < β₂)
    (ht : β₂ < t) (he₁ : L.curve i α₁ = e₁) (hx₁ : L.curve i β₁ = x₁)
    (hA₁ : L.curve i '' Icc α₁ β₁ = A₁) (he₂ : L.curve i α₂ = e₂) (hx₂ : L.curve i β₂ = x₂)
    (hA₂ : L.curve i '' Icc α₂ β₂ = A₂) :
    ∃ (band : D.SaddleBand) (W : (D.saddle band).Drawing K),
      V.IsSaddleOver W centre radius := by
  classical
  choose nx tp hnx using fun z => V.exists_isEdge z
  have hle := hE.le
  set S0 := L.curve i '' Icc s α₁
  set S1 := L.curve i '' Icc β₁ α₂
  set S2 := L.curve i '' Icc β₂ t
  have r0 : K.IsRun (L.curve (V.strand z₁).1 (V.strand z₁).2) e₁ S0 :=
    hE.start ▸ he₁ ▸ h.exists_run_between hA₁ hA₂
      (fun v hv => hE.clear v ⟨hv.1, by linarith [hv.2]⟩) hs (by linarith) (by linarith)
      (.inl le_rfl) (by linarith) (by linarith) (.inl (by linarith))
  have r1 : K.IsRun x₁ e₂ S1 :=
    hx₁ ▸ he₂ ▸ h.exists_run_between hA₁ hA₂
      (fun v hv => hE.clear v ⟨by linarith [hv.1], by linarith [hv.2]⟩) h₁₂ (by linarith)
      (by linarith) (.inr le_rfl) (by linarith) (by linarith) (.inl le_rfl)
  have r2 : K.IsRun x₂ (L.curve (V.strand z₁').1 (V.strand z₁').2) S2 :=
    hx₂ ▸ hE.finish ▸ h.exists_run_between hA₁ hA₂
      (fun v hv => hE.clear v ⟨by linarith [hv.1], hv.2⟩) ht (by linarith) (by linarith)
      (.inr (by linarith)) (by linarith) (by linarith) (.inr le_rfl)
  have hB₁ := h.arcB₁.isRun
  have hB₂ := h.arcB₂.isRun
  have R := (r0.trans hB₁ fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.1)).trans r2
    fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.2)
  have hloop := r1.trans hB₂ fun _ _ => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.1)
  have havoid : ∀ k v, L.curve (V.freeCircle k).1 v ∉ A₁ ∪ A₂ := by
    intro k v hv
    rw [← hA₁, ← hA₂] at hv
    rcases hv with ⟨w, -, hw⟩ | ⟨w, -, hw⟩ <;> exact hE.not_mem_free w k ⟨v, hw.symm⟩
  let x : Fin D.numCrossings × Fin 4 := (z₁.1, D.outSlot z₁.1 z₁.2)
  let Q : Fin D.numCrossings × Bool → Set R3 := fun z =>
    if z = z₁ then S0 ∪ B₁ ∪ S2 else L.curve (V.strand z).1 '' Icc (V.strand z).2 (tp z)
  let g : Fin (D.numFreeCircles + 1) → R3 :=
    Fin.lastCases x₁ fun k => L.curve (V.freeCircle k).1 0
  let P : Fin (D.numFreeCircles + 1) → Set R3 :=
    Fin.lastCases (S1 ∪ B₂) fun k => range (L.curve (V.freeCircle k).1)
  have hQ₁ : Q z₁ = S0 ∪ B₁ ∪ S2 := if_pos rfl
  have hPlast : P (Fin.last _) = S1 ∪ B₂ := Fin.lastCases_last
  have hPold : ∀ k, P (Fin.castSucc k) = range (L.curve (V.freeCircle k).1) := fun k =>
    Fin.lastCases_castSucc k
  obtain ⟨W, hW, hWfree⟩ := h.exists_drawing hK V (D.saddle (.onEdge x)) (Equiv.refl _)
    (fun _ => rfl) Q (fun c b => by
      by_cases hz : ((c, b) : Fin D.numCrossings × Bool) = z₁
      · refine ⟨z₁'.1, z₁'.2, ?_, ?_⟩
        · have he := hE.edge_eq
          rw [← hz] at he
          exact he
        · show K.IsRun (L.curve (V.strand (c, b)).1 (V.strand (c, b)).2) _ (Q (c, b))
          rw [hz, hQ₁]
          exact R
      refine ⟨(nx (c, b)).1, (nx (c, b)).2, (hnx (c, b)).edge_eq, ?_⟩
      show K.IsRun _ _ (Q (c, b))
      rw [show Q (c, b) = _ from if_neg hz]
      refine h.exists_run_edge (hnx (c, b)) fun v hv => ?_
      rintro (hm | hm)
      exacts [hE.not_mem_of_ne hs (by linarith) (hnx _) hz hv (hA₁ ▸ hm),
        hE.not_mem_of_ne (by linarith) ht (hnx _) hz hv (hA₂ ▸ hm)])
    g P (fun n => by
      induction n using Fin.lastCases with
      | last => simpa [g, P] using hloop
      | cast k => simpa [g, P] using (h.exists_loop V k (havoid k)).1)
    (fun n => by
      induction n using Fin.lastCases with
      | last => simpa [g] using fun j v => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.2)
      | cast k => simpa [g] using (h.exists_loop V k (havoid k)).2.2)
    (fun n n' hn => by
      induction n using Fin.lastCases with
      | last =>
        induction n' using Fin.lastCases with
        | last => rfl
        | cast k =>
          simp only [g, P, Fin.lastCases_last, Fin.lastCases_castSucc] at hn
          rcases hn with ⟨v, -, hv⟩ | hm
          · exact absurd ⟨0, hv.symm⟩ (hE.not_mem_free v k)
          · exact absurd (h.mem_arc_of_mem (.inr hm) (mem_iUnion.2 ⟨_, 0, rfl⟩)) (havoid k 0)
      | cast k =>
        induction n' using Fin.lastCases with
        | last =>
          simp only [g, P, Fin.lastCases_last, Fin.lastCases_castSucc, ← hx₁] at hn
          exact absurd hn (hE.not_mem_free β₁ k)
        | cast k' =>
          simp only [g, P, Fin.lastCases_castSucc] at hn
          exact congrArg Fin.castSucc (V.freeCircle.injective
            (Subtype.ext (V.liesOn_free (k := k) (p := ((V.freeCircle k').1, 0)) hn))))
    (by
      refine union_subset (union_subset ?_ ?_) ?_
      · refine V.diff_subset_of_pieces (fun z => .inl ?_) (fun z z' j s' t' hE' v hv hout => ?_)
          fun k v _ => .inr (mem_iUnion.2 ⟨Fin.castSucc k, by rw [hPold]; exact ⟨v, rfl⟩⟩)
        · refine mem_iUnion.2 ⟨z, show _ ∈ Q z from ?_⟩
          by_cases hz : z = z₁
          · rw [hz, hQ₁]
            exact .inl (.inl r0.left_mem.1)
          · rw [show Q z = _ from if_neg hz]
            exact ⟨(V.strand z).2, left_mem_Icc.2 (hnx z).lt.le, rfl⟩
        by_cases hz : z = z₁
        · subst hz
          obtain ⟨rfl, -, k, rfl, rfl⟩ := hE.exists_shift hE'
          have hsh : L.curve j v = L.curve j (v - k) := by
            rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
          rw [hsh] at hout ⊢
          rcases h.le_or_le_of_diff hA₁ he₁ hx₁ (by linarith) hout with e | e
          · exact .inl (mem_iUnion.2
              ⟨z, hQ₁.symm ▸ .inl (.inl ⟨v - k, ⟨by linarith [hv.1], e⟩, rfl⟩)⟩)
          rcases h.symm.le_or_le_of_diff hA₂ he₂ hx₂ (by linarith) hout with e' | e'
          · exact .inr (mem_iUnion.2
              ⟨Fin.last _, hPlast.symm ▸ .inl ⟨v - k, ⟨e, e'⟩, rfl⟩⟩)
          · exact .inl (mem_iUnion.2
              ⟨z, hQ₁.symm ▸ .inr ⟨v - k, ⟨e', by linarith [hv.2]⟩, rfl⟩⟩)
        obtain ⟨rfl, -, k, rfl, rfl⟩ := (hnx z).exists_shift hE'
        refine .inl (mem_iUnion.2 ⟨z, show _ ∈ Q z from ?_⟩)
        rw [show Q z = _ from if_neg hz]
        refine ⟨v - k, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
        rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
      · exact fun y hy => .inl (mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ .inl (.inr hy)⟩)
      · exact fun y hy => .inr (mem_iUnion.2 ⟨Fin.last _, hPlast.symm ▸ .inr hy⟩))
  refine ⟨.onEdge x, W, h.isSaddleOver V W (fun c b => hW (c, b)) (fun k => ?_) ?_ ?_⟩
  · obtain ⟨⟨j, a, b, -, ha, -⟩, hout, -⟩ := h.exists_loop V k (havoid k)
    exact ⟨0, hout, (j, a), hWfree (Fin.castSucc k) (j, a)
      ((hPold k).symm ▸ ha ▸ mem_range_self 0), ha⟩
  · refine V.hasTwoArcsOver_of_arcs h.interA h.disjA h.arcA₁ h.arcA₂ h.innerA₁ h.innerA₂
      (fun p hp => ?_) fun p hp => ?_
    · exact V.liesOn_of_isRun (c := z₁.1) (b := z₁.2)
        (q := L.curve i t) (P := L.curve i '' Icc s t)
        ⟨i, s, t, hE.lt, hE.start, rfl, rfl, hE.clear⟩
        (image_mono (Icc_subset_Icc hs.le (by linarith)) (hA₁.symm ▸ hp))
        (h.arcA₁.not_isDoublePoint hp)
    · exact V.liesOn_of_isRun (c := z₁.1) (b := z₁.2)
        (q := L.curve i t) (P := L.curve i '' Icc s t)
        ⟨i, s, t, hE.lt, hE.start, rfl, rfl, hE.clear⟩
        (image_mono (Icc_subset_Icc (by linarith) ht.le) (hA₂.symm ▸ hp))
        (h.arcA₂.not_isDoublePoint hp)
  · refine W.hasTwoArcsOver_of_arcs h.interB h.disjB h.arcB₁ h.arcB₂ h.innerB₁ h.innerB₂
      (fun p hp => ?_) fun p hp => hWfree (Fin.last _) p (hPlast.symm ▸ .inr hp)
    refine W.liesOn_of_isRun (c := z₁.1) (b := z₁.2)
      (q := L.curve (V.strand z₁').1 (V.strand z₁').2) (P := Q z₁) ?_ (hQ₁.symm ▸ .inl (.inr hp))
      (h.arcB₁.not_isDoublePoint hp)
    rw [hQ₁, hW]
    exact R

/-- A splice of an arc in an edge and one in a free circle joins the circle to the edge. -/
theorem exists_saddle_edgeCircle (hK : K.IsGeneric) {D : LinkDiagram} (V : D.Drawing L)
    {z₁ z₁' : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s t α₁ β₁ α₂ β₂ : ℝ}
    {j : Fin D.numFreeCircles} (hE : V.IsEdge z₁ z₁' i s t) (hs : s < α₁) (h₁ : α₁ < β₁)
    (ht : β₁ < t) (he₁ : L.curve i α₁ = e₁) (hx₁ : L.curve i β₁ = x₁)
    (hA₁ : L.curve i '' Icc α₁ β₁ = A₁) (h₂ : α₂ < β₂) (h₂' : β₂ < α₂ + 1)
    (he₂ : L.curve (V.freeCircle j).1 α₂ = e₂) (hx₂ : L.curve (V.freeCircle j).1 β₂ = x₂)
    (hA₂ : L.curve (V.freeCircle j).1 '' Icc α₂ β₂ = A₂) :
    ∃ (band : D.SaddleBand) (W : (D.saddle band).Drawing K),
      V.IsSaddleOver W centre radius := by
  classical
  choose nx tp hnx using fun z => V.exists_isEdge z
  have hsub : A₂ ⊆ range (L.curve (V.freeCircle j).1) := hA₂ ▸ image_subset_range _ _
  obtain ⟨ra, rb, hc⟩ := h.exists_runs_of_edge hE hs h₁ ht he₁ hx₁ hA₁
    fun v _ hm => hE.not_mem_free v j (hsub hm)
  obtain ⟨rj, hcj⟩ := h.symm.exists_run_of_circle V h₂ h₂' he₂ hx₂ hA₂ fun v hm => by
    rw [← hA₁] at hm
    obtain ⟨w, -, hw⟩ := hm
    exact hE.not_mem_free w j ⟨v, hw.symm⟩
  set Sa := L.curve i '' Icc s α₁
  set Sb := L.curve i '' Icc β₁ t
  set Sj := L.curve (V.freeCircle j).1 '' Icc β₂ (α₂ + 1)
  have hB₁ := h.arcB₁.isRun
  have hB₂ := h.arcB₂.isRun
  have R := (((ra.trans hB₁ fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.1)).trans rj
    fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.2)).trans hB₂
    fun _ _ => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.1)).trans rb
    fun _ _ => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.2)
  have havoid : ∀ k, k ≠ j → ∀ v, L.curve (V.freeCircle k).1 v ∉ A₁ ∪ A₂ := by
    intro k hk v hv
    rw [← hA₁] at hv
    rcases hv with ⟨w, -, hw⟩ | hm
    · exact hE.not_mem_free w k ⟨v, hw.symm⟩
    · obtain ⟨w, hw⟩ := hsub hm
      exact hk (V.freeCircle.injective (Subtype.ext (L.eq_imp _ _ _ _ hw).1.symm))
  let x : Fin D.numCrossings × Fin 4 := (z₁.1, D.outSlot z₁.1 z₁.2)
  let Q : Fin D.numCrossings × Bool → Set R3 := fun z =>
    if z = z₁ then Sa ∪ B₁ ∪ Sj ∪ B₂ ∪ Sb
    else L.curve (V.strand z).1 '' Icc (V.strand z).2 (tp z)
  let old : Fin (D.numFreeCircles - 1) → Fin D.numFreeCircles := fun n => ((skipEquiv j).symm n).1
  have hold : ∀ n, old n ≠ j := fun n => ((skipEquiv j).symm n).2
  let g : Fin (D.numFreeCircles - 1) → R3 := fun n => L.curve (V.freeCircle (old n)).1 0
  let P : Fin (D.numFreeCircles - 1) → Set R3 := fun n => range (L.curve (V.freeCircle (old n)).1)
  have hQ₁ : Q z₁ = Sa ∪ B₁ ∪ Sj ∪ B₂ ∪ Sb := if_pos rfl
  have hPnew : ∀ k (hk : k ≠ j),
      P (skipEquiv j ⟨k, hk⟩) = range (L.curve (V.freeCircle k).1) := fun k hk => by
    simp [P, old]
  obtain ⟨W, hW, hWfree⟩ := h.exists_drawing hK V (D.saddle (.edgeCircle x j)) (Equiv.refl _)
    (fun _ => rfl) Q (fun c b => by
      by_cases hz : ((c, b) : Fin D.numCrossings × Bool) = z₁
      · refine ⟨z₁'.1, z₁'.2, ?_, ?_⟩
        · have he := hE.edge_eq
          rw [← hz] at he
          exact he
        · show K.IsRun (L.curve (V.strand (c, b)).1 (V.strand (c, b)).2) _ (Q (c, b))
          rw [hz, hQ₁]
          exact R
      refine ⟨(nx (c, b)).1, (nx (c, b)).2, (hnx (c, b)).edge_eq, ?_⟩
      show K.IsRun _ _ (Q (c, b))
      rw [show Q (c, b) = _ from if_neg hz]
      refine h.exists_run_edge (hnx (c, b)) fun v hv => ?_
      rintro (hm | hm)
      exacts [hE.not_mem_of_ne hs ht (hnx _) hz hv (hA₁ ▸ hm),
        (hnx _).not_mem_free v j (hsub hm)])
    g P (fun n => (h.exists_loop V _ (havoid _ (hold n))).1)
    (fun n => (h.exists_loop V _ (havoid _ (hold n))).2.2)
    (fun n n' hn => (skipEquiv j).symm.injective (Subtype.ext (V.freeCircle.injective
      (Subtype.ext (V.liesOn_free (k := old n) (p := ((V.freeCircle (old n')).1, 0)) hn)))))
    (by
      refine union_subset (union_subset ?_ ?_) ?_
      · refine V.diff_subset_of_pieces (fun z => .inl ?_) (fun z z' l s' t' hE' v hv hout => ?_)
          fun k v hout => ?_
        · refine mem_iUnion.2 ⟨z, show _ ∈ Q z from ?_⟩
          by_cases hz : z = z₁
          · rw [hz, hQ₁]
            exact .inl (.inl (.inl (.inl ra.left_mem.1)))
          · rw [show Q z = _ from if_neg hz]
            exact ⟨(V.strand z).2, left_mem_Icc.2 (hnx z).lt.le, rfl⟩
        · by_cases hz : z = z₁
          · rcases hc z' l s' t' (hz ▸ hE') v hv hout with hm | hm
            exacts [.inl (mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ .inl (.inl (.inl (.inl hm)))⟩),
              .inl (mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ .inr hm⟩)]
          obtain ⟨rfl, -, k, rfl, rfl⟩ := (hnx z).exists_shift hE'
          refine .inl (mem_iUnion.2 ⟨z, show _ ∈ Q z from ?_⟩)
          rw [show Q z = _ from if_neg hz]
          refine ⟨v - k, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
          rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
        · by_cases hk : k = j
          · subst hk
            exact .inl (mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ .inl (.inl (.inr (hcj ⟨⟨v, rfl⟩, hout⟩)))⟩)
          · exact .inr (mem_iUnion.2 ⟨skipEquiv j ⟨k, hk⟩, hPnew k hk ▸ ⟨v, rfl⟩⟩)
      · exact fun y hy => .inl (mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ .inl (.inl (.inl (.inr hy)))⟩)
      · exact fun y hy => .inl (mem_iUnion.2 ⟨z₁, hQ₁.symm ▸ .inl (.inr hy)⟩))
  have hon : ∀ p : Fin K.numComponents × ℝ, K.curve p.1 p.2 ∈ Q z₁ →
      ¬ K.IsDoublePoint p → W.LiesOn (.inl x) p := fun p hp hd => by
    refine W.liesOn_of_isRun (c := z₁.1) (b := z₁.2)
      (q := L.curve (V.strand z₁').1 (V.strand z₁').2) (P := Q z₁) ?_ hp hd
    rw [hQ₁, hW]
    exact R
  refine ⟨.edgeCircle x j, W, h.isSaddleOver V W (fun c b => hW (c, b)) (fun k => ?_) ?_ ?_⟩
  · by_cases hk : k = j
    · subst hk
      obtain ⟨m, w, hw⟩ := mem_iUnion.1 (hB₁.subset_image hB₁.left_mem.2)
      refine ⟨β₂, hx₂.symm ▸ h.exit_out.2, (m, w), ?_, hw.trans hx₂.symm⟩
      simp only [SaddleBand.point, Sum.elim_inr, dite_true]
      exact hon (m, w) (hQ₁.symm ▸ .inl (.inl (.inl (.inr (hw.symm ▸ hB₁.left_mem.2)))))
        (h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.2) hw)
    · obtain ⟨⟨m, a, b, -, ha, -⟩, hout, -⟩ := h.exists_loop V k (havoid k hk)
      refine ⟨0, hout, (m, a), ?_, ha⟩
      simp only [SaddleBand.point, Sum.elim_inr, dif_neg hk]
      exact hWfree (skipEquiv j ⟨k, hk⟩) (m, a) (hPnew k hk ▸ ha ▸ mem_range_self 0)
  · refine V.hasTwoArcsOver_of_arcs h.interA h.disjA h.arcA₁ h.arcA₂ h.innerA₁ h.innerA₂
      (fun p hp => ?_) fun p hp => V.liesOn_free (hsub hp)
    exact V.liesOn_of_isRun (c := z₁.1) (b := z₁.2)
      (q := L.curve i t) (P := L.curve i '' Icc s t) ⟨i, s, t, hE.lt, hE.start, rfl, rfl, hE.clear⟩
      (image_mono (Icc_subset_Icc hs.le ht.le) (hA₁.symm ▸ hp)) (h.arcA₁.not_isDoublePoint hp)
  · exact W.hasTwoArcsOver_of_arcs h.interB h.disjB h.arcB₁ h.arcB₂ h.innerB₁ h.innerB₂
      (fun p hp => hon p (hQ₁.symm ▸ .inl (.inl (.inl (.inr hp))))
        (h.arcB₁.not_isDoublePoint hp))
      fun p hp => hon p (hQ₁.symm ▸ .inl (.inr hp)) (h.arcB₂.not_isDoublePoint hp)

/-- A splice of arcs in two free circles makes one circle of them. -/
theorem exists_saddle_betweenCircles (hK : K.IsGeneric) {D : LinkDiagram} (V : D.Drawing L)
    {k₁ k₂ : Fin D.numFreeCircles} {α₁ β₁ α₂ β₂ : ℝ} (hne : k₁ ≠ k₂) (h₁ : α₁ < β₁)
    (h₁' : β₁ < α₁ + 1) (he₁ : L.curve (V.freeCircle k₁).1 α₁ = e₁)
    (hx₁ : L.curve (V.freeCircle k₁).1 β₁ = x₁)
    (hA₁ : L.curve (V.freeCircle k₁).1 '' Icc α₁ β₁ = A₁) (h₂ : α₂ < β₂) (h₂' : β₂ < α₂ + 1)
    (he₂ : L.curve (V.freeCircle k₂).1 α₂ = e₂) (hx₂ : L.curve (V.freeCircle k₂).1 β₂ = x₂)
    (hA₂ : L.curve (V.freeCircle k₂).1 '' Icc α₂ β₂ = A₂) :
    ∃ (band : D.SaddleBand) (W : (D.saddle band).Drawing K),
      V.IsSaddleOver W centre radius := by
  classical
  choose nx tp hnx using fun z => V.exists_isEdge z
  have hsub₁ : A₁ ⊆ range (L.curve (V.freeCircle k₁).1) := hA₁ ▸ image_subset_range _ _
  have hsub₂ : A₂ ⊆ range (L.curve (V.freeCircle k₂).1) := hA₂ ▸ image_subset_range _ _
  have hcirc : ∀ {k k' v}, L.curve (V.freeCircle k).1 v ∈ range (L.curve (V.freeCircle k').1) →
      k = k' := fun {k k' v} hm =>
    V.freeCircle.injective (Subtype.ext (V.liesOn_free (k := k') (p := ((V.freeCircle k).1, v)) hm))
  obtain ⟨r₁, hc₁⟩ := h.exists_run_of_circle V h₁ h₁' he₁ hx₁ hA₁
    fun v hm => hne (hcirc (hsub₂ hm))
  obtain ⟨r₂, hc₂⟩ := h.symm.exists_run_of_circle V h₂ h₂' he₂ hx₂ hA₂
    fun v hm => hne.symm (hcirc (hsub₁ hm))
  set S₁ := L.curve (V.freeCircle k₁).1 '' Icc β₁ (α₁ + 1)
  set S₂ := L.curve (V.freeCircle k₂).1 '' Icc β₂ (α₂ + 1)
  have hB₁ := h.arcB₁.isRun
  have hB₂ := h.arcB₂.isRun
  have R := ((r₁.trans hB₁ fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.1)).trans r₂
    fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.2)).trans hB₂
    fun _ _ => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.1)
  have havoid : ∀ k, k ≠ k₁ → k ≠ k₂ → ∀ v, L.curve (V.freeCircle k).1 v ∉ A₁ ∪ A₂ :=
    fun k hk hk' v hv =>
      hv.elim (fun hm => hk (hcirc (hsub₁ hm))) fun hm => hk' (hcirc (hsub₂ hm))
  let M : Fin (D.numFreeCircles - 1) := skipEquiv k₂ ⟨k₁, hne⟩
  let old : Fin (D.numFreeCircles - 1) → Fin D.numFreeCircles := fun n => ((skipEquiv k₂).symm n).1
  have hold : ∀ n, n ≠ M → old n ≠ k₁ ∧ old n ≠ k₂ := fun n hn =>
    ⟨fun e => hn ((Equiv.symm_apply_eq _).1 (Subtype.ext e)), ((skipEquiv k₂).symm n).2⟩
  let Q : Fin D.numCrossings × Bool → Set R3 := fun z =>
    L.curve (V.strand z).1 '' Icc (V.strand z).2 (tp z)
  let g : Fin (D.numFreeCircles - 1) → R3 := fun n =>
    if n = M then x₁ else L.curve (V.freeCircle (old n)).1 0
  let P : Fin (D.numFreeCircles - 1) → Set R3 := fun n =>
    if n = M then S₁ ∪ B₁ ∪ S₂ ∪ B₂ else range (L.curve (V.freeCircle (old n)).1)
  have hPM : P M = S₁ ∪ B₁ ∪ S₂ ∪ B₂ := if_pos rfl
  have hPnew : ∀ k (hk : k ≠ k₂), k ≠ k₁ →
      P (skipEquiv k₂ ⟨k, hk⟩) = range (L.curve (V.freeCircle k).1) := fun k hk hk' => by
    rw [show P (skipEquiv k₂ ⟨k, hk⟩) = _ from
      if_neg fun e => hk' (congrArg Subtype.val ((skipEquiv k₂).injective e))]
    simp [old]
  have hloops : ∀ n : Fin (D.numFreeCircles - 1), K.IsRun (g n) (g n) (P n) ∧
      ∀ j v, K.curve j v = g n → ¬ K.IsDoublePoint (j, v) := fun n => by
    by_cases hn : n = M
    · rw [show g n = x₁ from if_pos hn, show P n = _ from if_pos hn]
      exact ⟨R, fun _ _ => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.2)⟩
    · rw [show g n = _ from if_neg hn, show P n = _ from if_neg hn]
      obtain ⟨hr, -, hd⟩ := h.exists_loop V _ (havoid _ (hold n hn).1 (hold n hn).2)
      exact ⟨hr, hd⟩
  have huniq : ∀ n n' : Fin (D.numFreeCircles - 1), g n' ∈ P n → n' = n := fun n n' hm => by
    by_cases hn : n = M <;> by_cases hn' : n' = M
    · exact hn'.trans hn.symm
    · obtain ⟨hk, hk'⟩ := hold n' hn'
      rw [show g n' = _ from if_neg hn', show P n = _ from if_pos hn] at hm
      rcases hm with ((hm | hm) | hm) | hm
      · exact absurd (hcirc (image_subset_range _ _ hm)) hk
      · exact absurd (h.mem_arc_of_mem (.inl hm) (mem_iUnion.2 ⟨_, 0, rfl⟩)) (havoid _ hk hk' 0)
      · exact absurd (hcirc (image_subset_range _ _ hm)) hk'
      · exact absurd (h.mem_arc_of_mem (.inr hm) (mem_iUnion.2 ⟨_, 0, rfl⟩)) (havoid _ hk hk' 0)
    · rw [show g n' = x₁ from if_pos hn', show P n = _ from if_neg hn, ← hx₁] at hm
      exact absurd (hcirc hm).symm (hold n hn).1
    · rw [show g n' = _ from if_neg hn', show P n = _ from if_neg hn] at hm
      exact (skipEquiv k₂).symm.injective (Subtype.ext (hcirc hm))
  obtain ⟨W, hW, hWfree⟩ := h.exists_drawing hK V (D.saddle (.betweenCircles k₁ k₂ hne))
    (Equiv.refl _) (fun _ => rfl) Q (fun c b =>
      ⟨(nx (c, b)).1, (nx (c, b)).2, (hnx (c, b)).edge_eq,
        h.exists_run_edge (hnx (c, b)) fun v hv hm => hm.elim
          (fun hm => (hnx _).not_mem_free v k₁ (hsub₁ hm))
          fun hm => (hnx _).not_mem_free v k₂ (hsub₂ hm)⟩)
    g P (fun n => (hloops n).1) (fun n => (hloops n).2) huniq
    (by
      refine union_subset (union_subset ?_ ?_) ?_
      · refine V.diff_subset_of_pieces (fun z => .inl (mem_iUnion.2 ⟨z, (V.strand z).2,
          left_mem_Icc.2 (hnx z).lt.le, rfl⟩)) (fun z z' l s' t' hE' v hv _ => ?_)
          fun k v hout => .inr ?_
        · obtain ⟨rfl, -, k, rfl, rfl⟩ := (hnx z).exists_shift hE'
          refine .inl (mem_iUnion.2 ⟨z, v - k, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩)
          rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
        · by_cases hk : k = k₂
          · subst hk
            exact mem_iUnion.2 ⟨M, hPM.symm ▸ .inl (.inr (hc₂ ⟨⟨v, rfl⟩, hout⟩))⟩
          by_cases hk' : k = k₁
          · subst hk'
            exact mem_iUnion.2 ⟨M, hPM.symm ▸ .inl (.inl (.inl (hc₁ ⟨⟨v, rfl⟩, hout⟩)))⟩
          · exact mem_iUnion.2 ⟨skipEquiv k₂ ⟨k, hk⟩, hPnew k hk hk' ▸ ⟨v, rfl⟩⟩
      · exact fun y hy => .inr (mem_iUnion.2 ⟨M, hPM.symm ▸ .inl (.inl (.inr hy))⟩)
      · exact fun y hy => .inr (mem_iUnion.2 ⟨M, hPM.symm ▸ .inr hy⟩))
  refine ⟨.betweenCircles k₁ k₂ hne, W,
    h.isSaddleOver V W (fun c b => hW (c, b)) (fun k => ?_) ?_ ?_⟩
  · by_cases hk : k = k₂
    · subst hk
      obtain ⟨m, w, hw⟩ := mem_iUnion.1 (hB₁.subset_image hB₁.left_mem.2)
      refine ⟨β₂, hx₂.symm ▸ h.exit_out.2, (m, w), ?_, hw.trans hx₂.symm⟩
      refine (congrArg (fun r => W.LiesOn r (m, w)) (congrArg Sum.inr (dif_pos rfl))).mpr ?_
      exact hWfree M (m, w) (hPM.symm ▸ .inl (.inl (.inr (hw.symm ▸ hB₁.left_mem.2))))
    by_cases hk' : k = k₁
    · subst hk'
      obtain ⟨m, w, hw⟩ := mem_iUnion.1 (hB₂.subset_image hB₂.left_mem.2)
      refine ⟨β₁, hx₁.symm ▸ h.exit_out.1, (m, w), ?_, hw.trans hx₁.symm⟩
      refine (congrArg (fun r => W.LiesOn r (m, w)) (congrArg Sum.inr (dif_neg hk))).mpr ?_
      exact hWfree M (m, w) (hPM.symm ▸ .inr (hw.symm ▸ hB₂.left_mem.2))
    · obtain ⟨⟨m, a, b, -, ha, -⟩, hout, -⟩ := h.exists_loop V k (havoid k hk' hk)
      refine ⟨0, hout, (m, a), ?_, ha⟩
      refine (congrArg (fun r => W.LiesOn r (m, a)) (congrArg Sum.inr (dif_neg hk))).mpr ?_
      exact hWfree (skipEquiv k₂ ⟨k, hk⟩) (m, a) (hPnew k hk hk' ▸ ha ▸ mem_range_self 0)
  · exact V.hasTwoArcsOver_of_arcs h.interA h.disjA h.arcA₁ h.arcA₂ h.innerA₁ h.innerA₂
      (fun p hp => V.liesOn_free (hsub₁ hp)) fun p hp => V.liesOn_free (hsub₂ hp)
  · exact W.hasTwoArcsOver_of_arcs h.interB h.disjB h.arcB₁ h.arcB₂ h.innerB₁ h.innerB₂
      (fun p hp => hWfree M p (hPM.symm ▸ .inl (.inl (.inr hp))))
      fun p hp => hWfree M p (hPM.symm ▸ .inr hp)

/-- A splice of two arcs in one free circle divides it in two. -/
theorem exists_saddle_onCircle (hK : K.IsGeneric) {D : LinkDiagram} (V : D.Drawing L)
    {k : Fin D.numFreeCircles} {α₁ β₁ α₂ β₂ : ℝ} (h₁ : α₁ < β₁) (h₁₂ : β₁ < α₂) (h₂ : α₂ < β₂)
    (h₂' : β₂ < α₁ + 1) (he₁ : L.curve (V.freeCircle k).1 α₁ = e₁)
    (hx₁ : L.curve (V.freeCircle k).1 β₁ = x₁)
    (hA₁ : L.curve (V.freeCircle k).1 '' Icc α₁ β₁ = A₁)
    (he₂ : L.curve (V.freeCircle k).1 α₂ = e₂) (hx₂ : L.curve (V.freeCircle k).1 β₂ = x₂)
    (hA₂ : L.curve (V.freeCircle k).1 '' Icc α₂ β₂ = A₂) :
    ∃ (band : D.SaddleBand) (W : (D.saddle band).Drawing K),
      V.IsSaddleOver W centre radius := by
  classical
  choose nx tp hnx using fun z => V.exists_isEdge z
  set S₁ := L.curve (V.freeCircle k).1 '' Icc β₁ α₂
  set S₂ := L.curve (V.freeCircle k).1 '' Icc β₂ (α₁ + 1)
  have hend : L.curve (V.freeCircle k).1 (α₁ + 1) = e₁ := (L.periodic _ α₁).trans he₁
  have hsub₁ : A₁ ⊆ range (L.curve (V.freeCircle k).1) := hA₁ ▸ image_subset_range _ _
  have hsub₂ : A₂ ⊆ range (L.curve (V.freeCircle k).1) := hA₂ ▸ image_subset_range _ _
  have hcirc : ∀ {l l' v}, L.curve (V.freeCircle l).1 v ∈ range (L.curve (V.freeCircle l').1) →
      l = l' := fun {l l' v} hm =>
    V.freeCircle.injective (Subtype.ext (V.liesOn_free (k := l') (p := ((V.freeCircle l).1, v)) hm))
  have r₁ : K.IsRun x₁ e₂ S₁ := hx₁ ▸ he₂ ▸ h.exists_run_between hA₁ hA₂
    (fun v _ => V.not_isDoublePoint_free k v) h₁₂ (by linarith) (by linarith) (.inr le_rfl)
    (by linarith) (by linarith) (.inl le_rfl)
  have r₂ : K.IsRun x₂ e₁ S₂ := hx₂ ▸ hend ▸ h.exists_run_between hA₁ hA₂
    (fun v _ => V.not_isDoublePoint_free k v) h₂' (by linarith) le_rfl (.inr (by linarith))
    (by linarith) (by linarith) (.inr le_rfl)
  have hB₁ := h.arcB₁.isRun
  have hB₂ := h.arcB₂.isRun
  have R₁ := r₁.trans hB₂ fun _ _ => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.1)
  have R₂ := r₂.trans hB₁ fun _ _ => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.1)
  have havoid : ∀ l, l ≠ k → ∀ v, L.curve (V.freeCircle l).1 v ∉ A₁ ∪ A₂ := fun l hl v hv =>
    hv.elim (fun hm => hl (hcirc (hsub₁ hm))) fun hm => hl (hcirc (hsub₂ hm))
  have hxne : x₁ ∉ S₂ ∪ B₁ ∧ x₂ ∉ S₁ ∪ B₂ := by
    refine ⟨?_, ?_⟩ <;> rintro (hm | hm)
    · exact Link.not_mem_image_Icc (by linarith) (by linarith) (.inl (by linarith)) (hx₁ ▸ hm)
    · exact Set.disjoint_left.1 h.disjB hm hB₂.left_mem.2
    · exact Link.not_mem_image_Icc (by linarith) (by linarith) (.inr (by linarith)) (hx₂ ▸ hm)
    · exact Set.disjoint_left.1 h.disjB hB₁.left_mem.2 hm
  let Q : Fin D.numCrossings × Bool → Set R3 := fun z =>
    L.curve (V.strand z).1 '' Icc (V.strand z).2 (tp z)
  let g : Fin (D.numFreeCircles + 1) → R3 :=
    Fin.lastCases x₂ fun l => if l = k then x₁ else L.curve (V.freeCircle l).1 0
  let P : Fin (D.numFreeCircles + 1) → Set R3 :=
    Fin.lastCases (S₂ ∪ B₁) fun l =>
      if l = k then S₁ ∪ B₂ else range (L.curve (V.freeCircle l).1)
  have hPlast : P (Fin.last _) = S₂ ∪ B₁ := Fin.lastCases_last
  have hPk : P (Fin.castSucc k) = S₁ ∪ B₂ := by simp [P]
  have hPold : ∀ l, l ≠ k → P (Fin.castSucc l) = range (L.curve (V.freeCircle l).1) :=
    fun l hl => by simp [P, hl]
  obtain ⟨W, hW, hWfree⟩ := h.exists_drawing hK V (D.saddle (.onCircle k)) (Equiv.refl _)
    (fun _ => rfl) Q (fun c b =>
      ⟨(nx (c, b)).1, (nx (c, b)).2, (hnx (c, b)).edge_eq,
        h.exists_run_edge (hnx (c, b)) fun v hv hm => hm.elim
          (fun hm => (hnx _).not_mem_free v k (hsub₁ hm))
          fun hm => (hnx _).not_mem_free v k (hsub₂ hm)⟩)
    g P (fun n => by
      induction n using Fin.lastCases with
      | last => simpa [g, P] using R₂
      | cast l =>
        by_cases hl : l = k
        · simpa [g, P, hl] using R₁
        · simpa [g, P, hl] using (h.exists_loop V l (havoid l hl)).1)
    (fun n => by
      induction n using Fin.lastCases with
      | last => simpa [g] using fun j v => h.not_isDoublePoint_of_mem (.inl hB₁.left_mem.2)
      | cast l =>
        by_cases hl : l = k
        · simpa [g, hl] using fun j v => h.not_isDoublePoint_of_mem (.inr hB₂.left_mem.2)
        · simpa [g, hl] using (h.exists_loop V l (havoid l hl)).2.2)
    (fun n n' hn => by
      induction n using Fin.lastCases with
      | last =>
        induction n' using Fin.lastCases with
        | last => rfl
        | cast l =>
          simp only [g, P, Fin.lastCases_last, Fin.lastCases_castSucc] at hn
          by_cases hl : l = k
          · rw [if_pos hl] at hn
            exact absurd hn hxne.1
          rw [if_neg hl] at hn
          rcases hn with hm | hm
          · exact absurd (hcirc (image_subset_range _ _ hm)) hl
          · exact absurd (h.mem_arc_of_mem (.inl hm) (mem_iUnion.2 ⟨_, 0, rfl⟩)) (havoid l hl 0)
      | cast l =>
        induction n' using Fin.lastCases with
        | last =>
          simp only [g, P, Fin.lastCases_last, Fin.lastCases_castSucc] at hn
          by_cases hl : l = k
          · rw [if_pos hl] at hn
            exact absurd hn hxne.2
          rw [if_neg hl, ← hx₂] at hn
          exact absurd (hcirc hn).symm hl
        | cast l' =>
          simp only [g, P, Fin.lastCases_castSucc] at hn
          refine congrArg Fin.castSucc ?_
          by_cases hl : l = k <;> by_cases hl' : l' = k
          · exact hl'.trans hl.symm
          · rw [if_pos hl, if_neg hl'] at hn
            rcases hn with hm | hm
            · exact absurd (hcirc (image_subset_range _ _ hm)) hl'
            · exact absurd (h.mem_arc_of_mem (.inr hm) (mem_iUnion.2 ⟨_, 0, rfl⟩))
                (havoid l' hl' 0)
          · rw [if_neg hl, if_pos hl', ← hx₁] at hn
            exact absurd (hcirc hn).symm hl
          · rw [if_neg hl, if_neg hl'] at hn
            exact hcirc hn)
    (by
      refine union_subset (union_subset ?_ ?_) ?_
      · refine V.diff_subset_of_pieces (fun z => .inl (mem_iUnion.2 ⟨z, (V.strand z).2,
          left_mem_Icc.2 (hnx z).lt.le, rfl⟩)) (fun z z' l s' t' hE' v hv _ => ?_)
          fun l v hout => .inr ?_
        · obtain ⟨rfl, -, n, rfl, rfl⟩ := (hnx z).exists_shift hE'
          refine .inl (mem_iUnion.2 ⟨z, v - n, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩)
          rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
        · by_cases hl : l = k
          · subst hl
            obtain ⟨w, hw, hwv⟩ := ((L.periodic _).image_Icc one_pos α₁).superset
              (mem_range_self (f := L.curve (V.freeCircle l).1) v)
            rw [← hwv] at hout ⊢
            rcases h.le_or_le_of_diff hA₁ he₁ hx₁ (by linarith) hout with e | e
            · obtain rfl : w = α₁ := le_antisymm e hw.1
              exact mem_iUnion.2 ⟨Fin.last _, hPlast.symm ▸ .inl
                ⟨w + 1, ⟨h₂'.le, le_rfl⟩, L.periodic _ w⟩⟩
            rcases h.symm.le_or_le_of_diff hA₂ he₂ hx₂ (by linarith) hout with e' | e'
            · exact mem_iUnion.2 ⟨Fin.castSucc l, hPk.symm ▸ .inl ⟨w, ⟨e, e'⟩, rfl⟩⟩
            · exact mem_iUnion.2 ⟨Fin.last _, hPlast.symm ▸ .inl ⟨w, ⟨e', hw.2⟩, rfl⟩⟩
          · exact mem_iUnion.2 ⟨Fin.castSucc l, (hPold l hl).symm ▸ ⟨v, rfl⟩⟩
      · exact fun y hy => .inr (mem_iUnion.2 ⟨Fin.last _, hPlast.symm ▸ .inr hy⟩)
      · exact fun y hy => .inr (mem_iUnion.2 ⟨Fin.castSucc k, hPk.symm ▸ .inr hy⟩))
  refine ⟨.onCircle k, W, h.isSaddleOver V W (fun c b => hW (c, b)) (fun l => ?_) ?_ ?_⟩
  · by_cases hl : l = k
    · subst hl
      obtain ⟨m, w, hw⟩ := mem_iUnion.1 (hB₂.subset_image hB₂.left_mem.2)
      exact ⟨β₁, hx₁.symm ▸ h.exit_out.1, (m, w), hWfree (Fin.castSucc l) (m, w)
        (hPk.symm ▸ .inr (hw.symm ▸ hB₂.left_mem.2)), hw.trans hx₁.symm⟩
    · obtain ⟨⟨m, a, b, -, ha, -⟩, hout, -⟩ := h.exists_loop V l (havoid l hl)
      exact ⟨0, hout, (m, a), hWfree (Fin.castSucc l) (m, a)
        ((hPold l hl).symm ▸ ha ▸ mem_range_self 0), ha⟩
  · exact V.hasTwoArcsOver_of_arcs h.interA h.disjA h.arcA₁ h.arcA₂ h.innerA₁ h.innerA₂
      (fun p hp => V.liesOn_free (hsub₁ hp)) fun p hp => V.liesOn_free (hsub₂ hp)
  · exact W.hasTwoArcsOver_of_arcs (h.interB.trans (union_comm _ _)) h.disjB.symm h.arcB₂
      h.arcB₁ h.innerB₂ h.innerB₁
      (fun p hp => hWfree (Fin.castSucc k) p (hPk.symm ▸ .inr hp))
      fun p hp => hWfree (Fin.last _) p (hPlast.symm ▸ .inr hp)

end Canon.Link.IsSplice
