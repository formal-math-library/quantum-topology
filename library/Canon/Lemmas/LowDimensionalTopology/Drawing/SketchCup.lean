/-
The cup move of the sweep, sketched.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.Sketch

/-!
# A cup in a sketch

Two new neighbours on the line are joined by one new row between two new columns in the gap.

## Main results

* `LowDimensionalTopology.Sketch.IsValid.cup`: the move.
* `LowDimensionalTopology.Sketch.IsValid.hold_self`: the old end that stays where it is.
-/

open Diagram.Realization

noncomputable section

namespace LowDimensionalTopology.Sketch

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {over : Fin n → Bool}
  {A A₀ : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)} {s s' : Sketch n}

/-- Every direction of a sketch is one of the four directions. -/
theorem exists_dir_eq (s : Sketch n) (A : Finset (Fin n)) (d : Fin n × ZMod 4) :
    ∃ r, s.dir A d = dirVec r := by
  unfold dir
  split_ifs <;> exact ⟨_, rfl⟩

/-- An old end without new corners, at the same point with the same direction, continues. -/
theorem hold_self {d : Fin n × ZMod 4} {T : ℝ} {pre : Fin n × ZMod 4 → List (ℝ × ℝ)}
    (hT : s.height < T) (hst : s'.start A d T = s.start A₀ d T) (hdir : s'.dir A d = s.dir A₀ d)
    (hpre : pre d = []) :
    ∃ y, s.height < y ∧ ∃ l, s'.start A d T :: pre d = l ++ [s.start A₀ d y] ∧
      Leaves (s'.dir A d) (l ++ [s.start A₀ d y, s.start A₀ d y + s.dir A₀ d]) := by
  obtain ⟨r, hr⟩ := s.exists_dir_eq A₀ d
  refine ⟨T, hT, [], by rw [hpre, hst]; rfl, ?_⟩
  rw [hdir, hr]
  exact leaves_step _ r

/-- **A cup.** -/
theorem IsValid.cup {p q : Fin n × ZMod 4} (hs : IsState edge A (L₁ ++ p :: q :: L₂))
    (hee : ∀ d, edge (edge d) = d) (hpq : edge p = q)
    (h : s.IsValid edge over A (L₁ ++ L₂)) :
    ∃ s', Sketch.IsValid edge over A (L₁ ++ p :: q :: L₂) s' := by
  classical
  have hs₀ := hs.cup hee hpq
  have hqp : edge q = p := by rw [← hpq, hee]
  have hnd := hs.nodup
  rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons] at hnd
  have hne : p ≠ q := fun e => hnd.1 (by simp [e])
  have hold : ∀ d ∈ L₁ ++ L₂, d ≠ p ∧ d ≠ q := fun d hd => by
    refine ⟨fun e => hnd.1 ?_, fun e => hnd.2.1 (e ▸ hd)⟩
    rw [List.mem_append] at hd ⊢
    exact e ▸ hd.imp_right (List.mem_cons_of_mem _)
  have hpA : p.1 ∉ A := hs.notMem p (by simp)
  have hqA : q.1 ∉ A := hs.notMem q (by simp)
  -- two new columns in the gap
  obtain ⟨hpw₁, hpw₂, hpw₁₂⟩ := List.pairwise_append.1 h.pairwise
  set op := ((L₁ ++ L₂).map s.col).toFinset with hop
  set bad := (s.pts.map Prod.fst).toFinset ∪ op with hbad
  obtain ⟨xp, hlp, hph, hxp⟩ := exists_between_notMem (L₁.map s.col).toFinset
    (L₂.map s.col).toFinset bad fun a ha b hb => by
      simp only [List.mem_toFinset, List.mem_map] at ha hb
      obtain ⟨d, hd, rfl⟩ := ha
      obtain ⟨d', hd', rfl⟩ := hb
      exact hpw₁₂ d hd d' hd'
  obtain ⟨xq, hlq, hqh, hxq⟩ := exists_between_notMem {xp} (L₂.map s.col).toFinset bad
    fun a ha b hb => by rw [Finset.mem_singleton.1 ha]; exact hph b hb
  have hpq' : xp < xq := hlq xp (Finset.mem_singleton_self _)
  simp only [hbad, Finset.mem_union, not_or, Multiset.mem_toFinset] at hxp hxq
  set Y := s.height + 1 with hY
  let pre : Fin n × ZMod 4 → List (ℝ × ℝ) :=
    Function.update (fun _ => []) p [(xp, Y), (xq, Y)]
  let s' : Sketch n :=
    { height := Y
      pts := (xp, Y) ::ₘ (xq, Y) ::ₘ s.pts
      col := Function.update (Function.update s.col p xp) q xq
      path := fun d => pre d ++ s.path d ++ (pre (edge d)).reverse
      pos := s.pos
      top := s.top }
  have hcol : ∀ d ∈ L₁ ++ L₂, s'.col d = s.col d := fun d hd => by
    simp [s', (hold d hd).1, (hold d hd).2]
  have hcolp : s'.col p = xp := by simp [s', hne]
  have hcolq : s'.col q = xq := by simp [s']
  have hpre : ∀ d, d ≠ p → pre d = [] := fun d hd => by simp [pre, hd]
  refine ⟨s', h.extend hs hee hs₀ (fun _ => rfl) ?_ ?_ ?_ (fun c hc => ?_) h.pos_injOn h.over_eq
    ?_ (fun d hd => ?_) (h.card_le_capRows.trans (Finset.card_le_card (h.capRows_subset
      (fun P hP => by simp [s', hP]) fun P hP => ?_)))
    (fun d hd => hpre d fun e => hd (Or.inr (by simp [e])))
    (fun d hd => ((active_cup hs d).1 hd).1)
    (fun d hd T hT => ?_) fun d hd hd₀ T T' hT hT' => ?_⟩
  · simp only [s', pre, sum_update_coe (pre := fun _ => []) (a := p) _ rfl]
    simp [← Multiset.cons_coe, Multiset.add_cons]
    rw [add_comm, Multiset.singleton_add]
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨hpw₁.imp_of_mem fun {a b} ha hb hab => ?_, ⟨⟨?_, fun b hb => ?_⟩, fun b hb => ?_,
      hpw₂.imp_of_mem fun {a b} ha hb hab => ?_⟩, fun a ha => ⟨?_, ?_, fun b hb => ?_⟩⟩
    · rwa [hcol a (by simp [ha]), hcol b (by simp [hb])]
    · rwa [hcolp, hcolq]
    · rw [hcolp, hcol b (by simp [hb])]; exact hph _ (by simpa using ⟨b.1, b.2, hb, rfl⟩)
    · rw [hcolq, hcol b (by simp [hb])]; exact hqh _ (by simpa using ⟨b.1, b.2, hb, rfl⟩)
    · rwa [hcol a (by simp [ha]), hcol b (by simp [hb])]
    · rw [hcolp, hcol a (by simp [ha])]; exact hlp _ (by simpa using ⟨a.1, a.2, ha, rfl⟩)
    · rw [hcolq, hcol a (by simp [ha])]
      exact (hlp _ (by simpa using ⟨a.1, a.2, ha, rfl⟩)).trans hpq'
    · rw [hcol a (by simp [ha]), hcol b (by simp [hb])]; exact hpw₁₂ a ha b hb
  · have hopeq : ((L₁ ++ p :: q :: L₂).map s'.col).toFinset = insert xp (insert xq op) := by
      have e1 : L₁.map s'.col = L₁.map s.col :=
        List.map_congr_left fun d hd => hcol d (by simp [hd])
      have e2 : L₂.map s'.col = L₂.map s.col :=
        List.map_congr_left fun d hd => hcol d (by simp [hd])
      ext x
      simp only [hop, List.map_append, List.map_cons, e1, e2, hcolp, hcolq, List.mem_toFinset,
        List.mem_append, List.mem_cons, Finset.mem_insert]
      tauto
    rw [hopeq]
    refine h.board.addRow (by linarith) hpq'
      (fun e he => Or.inr (by rcases he with rfl | rfl; exacts [hxp.1, hxq.1])) (fun x => ?_)
      subset_rfl fun x hx h1 h2 => ?_
    · simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | hx)
        · exact Or.inr ⟨Or.inl rfl, hxp.2⟩
        · exact Or.inr ⟨Or.inr rfl, hxq.2⟩
        · exact Or.inl ⟨hx, fun e => hxp.2 (e ▸ hx), fun e => hxq.2 (e ▸ hx)⟩
      · tauto
    · simp only [List.map_append, List.mem_toFinset, List.mem_append] at hx
      rcases hx with hx | hx
      · linarith [hlp x (List.mem_toFinset.2 hx)]
      · linarith [hqh x (List.mem_toFinset.2 hx)]
  · exact (h.pos_le c hc).trans (by simp only [s']; linarith)
  · have := h.card_le
    simp only [List.length_append, List.length_cons, s', Multiset.card_cons] at this ⊢
    omega
  · simp only [List.mem_append, List.mem_cons] at hd
    simp only [s', Multiset.map_cons, Multiset.mem_cons]
    rcases hd with hd | rfl | rfl | hd
    · exact Or.inr (Or.inr (by
        simpa [(hold d (by simp [hd])).1, (hold d (by simp [hd])).2] using
          h.open_corner d (by simp [hd])))
    · simp [hne]
    · simp
    · exact Or.inr (Or.inr (by
        simpa [(hold d (by simp [hd])).1, (hold d (by simp [hd])).2] using
          h.open_corner d (by simp [hd])))
  · simp only [s', Multiset.mem_cons] at hP
    rcases hP with rfl | rfl | hP
    exacts [Or.inr (by simp [hY]), Or.inr (by simp [hY]), Or.inl hP]
  · obtain ⟨-, hdp, hdq⟩ := (active_cup hs d).1 hd
    refine hold_self (by simp only [s'] at hT; linarith) ?_ (by simp [dir, s']) (hpre d hdp)
    simp [start, s', hdp, hdq]
  · have hS : dirVec 2 = ((0, -1) : ℝ × ℝ) := rfl
    have hTY : Y < T ∧ Y < T' := ⟨hT, hT'⟩
    have hstep : ∀ x : ℝ, ∀ U, Y < U → ∃ t : ℝ, 0 < t ∧
        ((x, Y) : ℝ × ℝ) = (x, U) + t • dirVec 2 := fun x U hU =>
      ⟨U - Y, by linarith, by ext <;> simp [hS]⟩
    by_cases hdp : d = p
    · subst hdp
      simp only [start, dir, hpA, if_false, hpq, hqA, hcolp, hcolq, pre, Function.update_self,
        Function.update_of_ne hne.symm, List.reverse_nil, List.append_nil, List.cons_append,
        List.nil_append]
      refine ⟨⟨Or.inl ⟨rfl, hTY.1.ne'⟩, ?_, Or.inr ⟨hpq'.ne, rfl⟩, ?_, Or.inl ⟨rfl, hTY.2.ne⟩⟩,
        _, _, _, rfl, hstep xp T hTY.1⟩
      · simp [hpq'.ne]
      · simp [hpq'.ne]
    · have hdq : d = q := by
        by_contra hdq
        exact hd₀ ((active_cup hs d).2 ⟨hd, hdp, hdq⟩)
      subst hdq
      simp only [start, dir, hpA, if_false, hqp, hqA, hcolp, hcolq, pre, Function.update_self,
        Function.update_of_ne hne.symm, List.reverse_cons, List.reverse_nil, List.cons_append,
        List.nil_append]
      refine ⟨⟨Or.inl ⟨rfl, hTY.1.ne'⟩, ?_, Or.inr ⟨hpq'.ne', rfl⟩, ?_, Or.inl ⟨rfl, hTY.2.ne⟩⟩,
        _, _, _, rfl, hstep xq T hTY.1⟩
      · simp [hpq'.ne']
      · simp [hpq'.ne']

end LowDimensionalTopology.Sketch
