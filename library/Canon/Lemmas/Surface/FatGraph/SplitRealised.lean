/-
The subdivision of the source of a fat map is realised.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.SubdivisionHomeomorph

/-!
# Realised subdivisions

The blow-up of the subdivision of the source cuts every dart into its strands and leaves the
circles whole, so it is a subdivision of the blown up graphs.

* `Surface.FatGraph.FatMap.edgeWord_split`, `Surface.FatGraph.FatMap.forwardArc_split`: the words.
* `Surface.FatGraph.FatMap.isRealised_split`: the subdivision is realised.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- Words with the same darts have one length and one dart at each place. -/
theorem getElem_congr_list {α : Type*} {l l' : List α} (e : l = l') {i : ℕ} (hi : i < l.length) :
    l[i] = l'[i]'(e ▸ hi) := by
  subst e
  rfl

namespace FatMap

variable (g : FatMap G H)

/-- Strands of the subdivision over unmarked darts have no junctions. -/
theorem junction_split_of_notMem {x y : g.split.Strands}
    (hx : Strand.over x ∉ g.subdivision.marked) (hy : Strand.over y ∉ g.subdivision.marked) :
    g.split.junction x y = [] := by
  unfold junction forwardArc
  split_ifs <;> rfl

/-- A strand of the subdivision lies over the strand at its place. -/
theorem over_split_strand (x : g.split.Strands) :
    Strand.over x = ⟨x.1, ⟨x.2, g.length_splitWord x.1 ▸ x.2.2⟩⟩ :=
  g.over_split x

/-- The junctions at the ends of a dart of the subdivision are empty. -/
theorem junction_split_rep (d : G.Dart) :
    g.split.junction (g.split.first (rep G d)) (g.split.first d) = [] := by
  by_cases hd : d ∈ G.marked
  · rw [rep_of_mem hd]
    exact if_pos rfl
  · refine g.junction_split_of_notMem (fun h => hd ?_) (fun h => hd ?_)
    · rw [over_split_strand] at h
      exact rep_mem_marked.1 h.2
    · rw [over_split_strand] at h
      exact h.2

/-- The blown up image of a dart under the subdivision is made of its strands. -/
theorem edgeWord_split (d : G.Dart) :
    g.split.edgeWord d = (g.splitWord d).map Sum.inl := by
  have hinner : ∀ k, k ≤ (g.splitWord d).length →
      g.split.innerWord d k = ((g.splitWord d).take k).map Sum.inl := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have hk' : k < (g.split.word d).length := hk
      rw [innerWord_succ g.split hk', ih (by omega), List.take_succ_eq_append_getElem (by omega),
        List.map_append]
      congr 1
      rcases k.eq_zero_or_pos with rfl | h0
      · rw [junctionAt_zero]
        rfl
      rw [g.split.junctionAt_of_pos h0 hk', g.junction_split_of_notMem ?_ ?_]
      · rfl
      · rw [over_split_strand]
        refine g.notMem_marked_of_ne_zero ?_
        show (g.split.word d).length - k ≠ 0
        omega
      · rw [over_split_strand]
        exact g.notMem_marked_of_ne_zero h0.ne'
  rw [edgeWord_eq, g.junction_split_rep,
    show (g.split.word d).length = (g.splitWord d).length from rfl, hinner _ le_rfl,
        List.take_length]
  have h' : g.split.junction (g.split.first (G.τ d)) (g.split.first (rep G (G.τ d))) = [] := by
    have h₂ := g.split.revWalk_junction_rep (G.τ d)
    rw [g.junction_split_rep, revWalk_nil] at h₂
    exact h₂.symm
  rw [h']
  exact (List.append_nil _).trans (List.nil_append _)

/-- The subdivision carries the part of a circle at a marked dart to one dart of a circle. -/
theorem forwardArc_split {d : G.Dart} (hd : d ∈ G.marked) :
    g.split.forwardArc (g.split.first d) (g.split.first (G.σ d)) =
      [.inr (⟨g.first d, rfl, hd⟩, true)] := by
  have hx : Strand.over (g.split.first d) = g.first d := over_split g _
  have hy : Strand.over (g.split.first (G.σ d)) = g.first (G.σ d) := over_split g _
  have hm : Strand.over (g.split.first d) ∈ g.subdivision.marked := by
    rw [hx]
    exact ⟨rfl, hd⟩
  rw [forwardArc, dif_pos hm, if_neg fun h => h.2]
  simp only [hx, hy, steps_first, steps_σ_self, List.range_one]
  rfl

/-- **The subdivision of the source is realised.** -/
theorem isRealised_split : g.split.IsRealised := by
  obtain ⟨pb, hw, hb⟩ := g.split.exists_blowUpMap
  let S := g.subdivision
  have hinl : ∀ d, pb.word (.inl d) = (g.splitWord d).map Sum.inl := fun d => by
    rw [hw]
    exact g.edgeWord_split d
  have htrue : ∀ d : {d // d ∈ G.marked},
      pb.word (.inr (d, true)) = [.inr (⟨g.first d.1, rfl, d.2⟩, true)] := fun d => by
    rw [hw]
    exact g.forwardArc_split d.2
  have hfalse : ∀ d : {d // d ∈ G.marked},
      pb.word (.inr (d, false)) = [.inr (⟨g.first d.1, rfl, d.2⟩, false)] := fun d => by
    rw [hw]
    refine (congrArg S.blowUp.revWalk (g.forwardArc_split d.2)).trans ?_
    rfl
  have hone : ∀ (d : {d // d ∈ G.marked}) b,
      pb.word (.inr (d, b)) = [.inr (⟨g.first d.1, rfl, d.2⟩, b)] :=
    fun d b => by cases b; exacts [hfalse d, htrue d]
  have hne : ∀ x, pb.word x ≠ [] := by
    rintro (d | ⟨d, b⟩)
    · rw [hinl]
      exact fun h => g.split.word_ne_nil d (List.map_eq_nil_iff.1 h)
    · rw [hone]
      exact List.cons_ne_nil _ _
  have hlen : ∀ d, (pb.word (.inl d)).length = (g.word d).length := fun d =>
    (congrArg List.length (hinl d)).trans ((List.length_map _).trans (g.length_splitWord d))
  have hover : ∀ d i, (h : i < (pb.word (.inl d)).length) →
      (pb.word (.inl d))[i] = .inl ⟨d, ⟨i, hlen d ▸ h⟩⟩ := fun d i h =>
    (getElem_congr_list (hinl d) h).trans ((List.getElem_map _).trans
      (congrArg Sum.inl (List.getElem_ofFn _)))
  have hlen' : ∀ (d : {d // d ∈ G.marked}) b, (pb.word (.inr (d, b))).length = 1 := fun d b =>
    congrArg List.length (hone d b)
  have hover' : ∀ (d : {d // d ∈ G.marked}) b i, (h : i < (pb.word (.inr (d, b))).length) →
      (pb.word (.inr (d, b)))[i] = .inr (⟨g.first d.1, rfl, d.2⟩, b) := fun d b i h =>
    (getElem_congr_list (hone d b) h).trans (List.getElem_singleton _)
  have hσ' : ∀ d, S.σ⁻¹ (g.first d) = g.first (G.σ⁻¹ d) := fun d => by
    rw [Equiv.Perm.inv_eq_iff_eq, σ_first, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  have hsub : pb.IsSubdivision := by
    refine ⟨hne, ⟨?_, ?_⟩, ?_, ?_⟩
    · -- different places lie over different darts
      rintro ⟨x, i⟩ ⟨y, j⟩ he
      simp only [Strand.over, Fin.getElem_fin] at he
      rcases x with d | ⟨d, b⟩ <;> rcases y with e | ⟨e, c⟩
      · have he' := Sum.inl.inj ((hover d i i.2).symm.trans (he.trans (hover e j j.2)))
        obtain rfl : d = e := congrArg Sigma.fst he'
        exact congrArg (Sigma.mk _) (Fin.ext (congrArg (fun s : g.Strands => (s.2 : ℕ)) he'))
      · cases (hover d i i.2).symm.trans (he.trans (hover' e c j j.2))
      · cases (hover' d b i i.2).symm.trans (he.trans (hover e j j.2))
      · have he' := Prod.ext_iff.1
          (Sum.inr.inj ((hover' d b i i.2).symm.trans (he.trans (hover' e c j j.2))))
        obtain rfl : d = e := Subtype.ext (congrArg (fun s => s.1.1) he'.1)
        obtain rfl : b = c := he'.2
        exact congrArg (Sigma.mk _) (Fin.ext (by
          have := hlen' d b
          have := i.2
          have := j.2
          omega))
    · -- every dart is the image of a place
      rintro (s | ⟨⟨s, hs0, hsm⟩, b⟩)
      · exact ⟨⟨.inl s.1, ⟨s.2, (hlen s.1).symm ▸ s.2.2⟩⟩, hover s.1 s.2 _⟩
      · exact ⟨⟨.inr (⟨s.1, hsm⟩, b), ⟨0, by rw [hlen' ⟨s.1, hsm⟩ b]; exact Nat.one_pos⟩⟩,
          (hover' ⟨s.1, hsm⟩ b 0 _).trans
            (congrArg Sum.inr (Prod.ext (Subtype.ext (g.eq_first hs0).symm) rfl))⟩
    · -- the parts of a dart follow each other
      rintro (d | ⟨d, b⟩) i hi
      swap
      · have := hlen' d b
        omega
      rw [hover, hover]
      have hi' : i + 1 < (g.word d).length := hlen d ▸ hi
      have hne' : ((g.strandRev ⟨d, ⟨i, by omega⟩⟩).2 : ℕ) ≠ 0 := by
        simp only [strandRev]
        omega
      refine (dif_neg (g.notMem_marked_of_ne_zero hne')).trans (congrArg Sum.inl ?_)
      refine (dif_neg hne' : g.strandStep G.σ (g.strandRev _) = _).trans (strand_ext (G.τ_τ d) ?_)
      simp only [strandCross, strandRev, g.length_word_reverse]
      omega
    · -- the last part is followed by the first of the next dart
      rintro (d | ⟨d, b⟩)
      · have hl := List.length_pos_of_ne_nil (g.word_ne_nil d)
        have hlast : (pb.word (.inl d)).getLast (hne _) =
            .inl ⟨d, ⟨(g.word d).length - 1, by omega⟩⟩ := by
          rw [List.getLast_eq_getElem, hover]
          exact congrArg Sum.inl (strand_ext rfl (by simp [hlen]))
        have hrev : g.strandRev ⟨d, ⟨(g.word d).length - 1, by omega⟩⟩ = g.first (G.τ d) :=
          strand_ext rfl (Nat.sub_self _)
        rw [hlast, List.head_eq_getElem]
        show S.blowUp.σ (.inl (g.strandRev _)) = _
        rw [hrev]
        by_cases hd : G.τ d ∈ G.marked
        · have hx : G.blowUp.next (.inl d) = .inr (⟨G.τ d, hd⟩, true) := dif_pos hd
          rw [getElem_congr_list ((congrArg pb.word hx).trans (hone _ _))]
          exact dif_pos ⟨rfl, hd⟩
        · have hx : G.blowUp.next (.inl d) = .inl (G.σ (G.τ d)) := dif_neg hd
          rw [getElem_congr_list ((congrArg pb.word hx).trans (hinl _))]
          refine (dif_neg fun h => hd h.2).trans ?_
          exact (congrArg Sum.inl ((g.σ_first (G.τ d)).trans (List.getElem_ofFn _).symm)).trans
            (List.getElem_map _).symm
      · rw [List.getLast_eq_getElem, List.head_eq_getElem, hover']
        cases b with
        | true =>
          have hx : G.blowUp.next (.inr (d, true)) = .inl (G.σ d.1) := rfl
          rw [getElem_congr_list ((congrArg pb.word hx).trans (hinl _))]
          refine (congrArg Sum.inl (g.σ_first d.1)).trans ?_
          exact (congrArg Sum.inl (List.getElem_ofFn _).symm).trans (List.getElem_map _).symm
        | false =>
          have hm : G.σ⁻¹ d.1 ∈ G.marked := by
            rw [← G.σ_mem_marked]
            simp [d.2]
          have hx : G.blowUp.next (.inr (d, false)) = .inr (⟨G.σ⁻¹ d.1, hm⟩, false) := rfl
          rw [getElem_congr_list ((congrArg pb.word hx).trans (hone _ _))]
          exact congrArg Sum.inr (Prod.ext (Subtype.ext (hσ' d.1)) rfl)
  obtain ⟨Φ, hΦ⟩ := hsub.exists_isInducedBy
  exact (isRealised_iff g.split).2 ⟨Φ, pb, hw, hb, hΦ⟩

end FatMap

end FatGraph

end Surface

end
