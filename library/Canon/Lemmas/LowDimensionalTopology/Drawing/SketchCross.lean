/-
The crossing move of the sweep, sketched.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.SketchCup

/-!
# A crossing in a sketch

A crossing set on three neighbours of the line is drawn by one row when its north–south strand
passes over, and with a turned crossing on one further column, by three rows, otherwise.

## Main results

* `LowDimensionalTopology.Sketch.IsValid.cross`: the move.
-/

open Diagram.Realization

noncomputable section

namespace LowDimensionalTopology.Sketch

/-- The residues seen from `i`, shifted by `k`. -/
theorem zmod4_sub_table (i : ZMod 4) :
    i + 1 - i = 1 ∧ i + 2 - i = 2 ∧ i + 3 - i = 3 ∧ i + 1 - (i + 1) = 0 ∧ i + 2 - (i + 1) = 1 ∧
      i + 3 - (i + 1) = 2 ∧ i - (i + 1) = 3 := by
  revert i; decide

/-- Odd residues alternate. -/
theorem decide_odd_succ (i : ZMod 4) :
    decide (i + 1 = 1 ∨ i + 1 = 3) = !decide (i = 1 ∨ i = 3) := by
  revert i; decide

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {over : Fin n → Bool}
  {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)} {s : Sketch n}

/-- The columns of a line around three neighbours. -/
theorem mem_map_three {col : Fin n × ZMod 4 → ℝ} {a b e : Fin n × ZMod 4} {x : ℝ} :
    x ∈ ((L₁ ++ a :: b :: e :: L₂).map col).toFinset ↔
      (∃ d ∈ L₁ ++ L₂, col d = x) ∨ x = col a ∨ x = col b ∨ x = col e := by
  simp only [List.mem_toFinset, List.map_append, List.map_cons, List.mem_append, List.mem_map,
    List.mem_cons, or_and_right, exists_or]
  simp only [or_comm, or_left_comm, or_assoc]

/-- The columns of a line around one dart, with the columns of the others kept. -/
theorem mem_map_one {col col' : Fin n × ZMod 4 → ℝ} {p : Fin n × ZMod 4} {x : ℝ}
    (hcol : ∀ d ∈ L₁ ++ L₂, col' d = col d) :
    x ∈ ((L₁ ++ p :: L₂).map col').toFinset ↔ (∃ d ∈ L₁ ++ L₂, col d = x) ∨ x = col' p := by
  have e1 : L₁.map col' = L₁.map col := List.map_congr_left fun d hd => hcol d (by simp [hd])
  have e2 : L₂.map col' = L₂.map col := List.map_congr_left fun d hd => hcol d (by simp [hd])
  simp only [List.mem_toFinset, List.map_append, List.map_cons, e1, e2, List.mem_append,
    List.mem_map, List.mem_cons, or_and_right, exists_or]
  simp only [or_comm, or_left_comm]

/-- A dart between the outer two of three neighbours takes their place in the order. -/
theorem pairwise_three_to_one {col col' : Fin n × ZMod 4 → ℝ} {p a b e : Fin n × ZMod 4}
    (h : (L₁ ++ a :: b :: e :: L₂).Pairwise fun d d' => col d < col d')
    (hcol : ∀ d ∈ L₁ ++ L₂, col' d = col d) (h1 : col a < col' p) (h2 : col' p < col e) :
    (L₁ ++ p :: L₂).Pairwise fun d d' => col' d < col' d' := by
  obtain ⟨hpw₁, hpw₂, hpw₁₂⟩ := List.pairwise_append.1 h
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw₂
  obtain ⟨-, -, he₂, hpw₂⟩ := hpw₂
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
  refine ⟨hpw₁.imp_of_mem fun {u v} hu hv huv => ?_, ⟨fun v hv => ?_,
    hpw₂.imp_of_mem fun {u v} hu hv huv => ?_⟩, fun u hu => ⟨?_, fun v hv => ?_⟩⟩
  · rwa [hcol u (by simp [hu]), hcol v (by simp [hv])]
  · rw [hcol v (by simp [hv])]; exact h2.trans (he₂ v hv)
  · rwa [hcol u (by simp [hu]), hcol v (by simp [hv])]
  · rw [hcol u (by simp [hu])]; exact (hpw₁₂ u hu a (by simp)).trans h1
  · rw [hcol u (by simp [hu]), hcol v (by simp [hv])]
    exact hpw₁₂ u hu v (by simp [hv])

/-- The darts that stay active when a crossing is set on three neighbours. -/
theorem active_cross_cases {p : Fin n × ZMod 4} {c : Fin n} {i : ZMod 4}
    (hs : IsState edge A (L₁ ++ p :: L₂)) (hc : c ∈ A) {d : Fin n × ZMod 4}
    (hd : Active (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂) d) :
    d = (c, i + 1) ∨ d = (c, i + 2) ∨ d = (c, i + 3) ∨ d.1 ≠ c ∧ d ≠ p := by
  obtain ⟨-, h2, h3⟩ := (active_cross hs hc d).1 hd
  by_cases hdc : d.1 = c
  · obtain ⟨c', j⟩ := d
    obtain rfl : c' = c := hdc
    rcases zmod4_ne (fun e' : j = i => h3 (by rw [e'])) with rfl | rfl | rfl <;> simp
  · exact Or.inr (Or.inr (Or.inr ⟨hdc, h2⟩))

/-- The darts that become active when a crossing is set on three neighbours. -/
theorem active_cross_new {p : Fin n × ZMod 4} {c : Fin n} {i : ZMod 4}
    (hs : IsState edge A (L₁ ++ p :: L₂)) (hc : c ∈ A) {d : Fin n × ZMod 4}
    (hd : Active A (L₁ ++ p :: L₂) d)
    (hd₀ : ¬ Active (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂) d) :
    d = p ∨ d = (c, i) := by
  by_contra hne
  simp only [not_or] at hne
  exact hd₀ ((active_cross hs hc d).2 ⟨hd, hne⟩)

/-- A new crossing above the others keeps the crossing points apart. -/
theorem injOn_update_pos {c : Fin n} {H : ℝ} {pos : Fin n → ℝ × ℝ}
    (hle : ∀ u ∈ A.erase c, (pos u).2 ≤ H) (hinj : Set.InjOn pos (A.erase c)) {P : ℝ × ℝ}
    (hP : H < P.2) : Set.InjOn (Function.update pos c P) A := by
  intro u hu v hv huv
  by_cases huc : u = c <;> by_cases hvc : v = c
  · rw [huc, hvc]
  · subst huc
    rw [Function.update_self, Function.update_of_ne hvc] at huv
    linarith [hle v (Finset.mem_erase.2 ⟨hvc, hv⟩), huv ▸ hP]
  · subst hvc
    rw [Function.update_self, Function.update_of_ne huc] at huv
    linarith [hle u (Finset.mem_erase.2 ⟨huc, hu⟩), huv.symm ▸ hP]
  · rw [Function.update_of_ne huc, Function.update_of_ne hvc] at huv
    exact hinj (Finset.mem_erase.2 ⟨huc, hu⟩) (Finset.mem_erase.2 ⟨hvc, hv⟩) huv

/-- The old crossing points stay. -/
theorem image_erase_subset_update {c : Fin n} (pos : Fin n → ℝ × ℝ) (P : ℝ × ℝ) :
    pos '' (A.erase c : Set (Fin n)) ⊆ Function.update pos c P '' (A : Set (Fin n)) := by
  rintro _ ⟨u, hu, rfl⟩
  simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hu
  exact ⟨u, hu.1, Function.update_of_ne hu.2 _ _⟩

/-- **A crossing on three neighbours whose north–south strand is over.** -/
theorem IsValid.cross_straight {p : Fin n × ZMod 4} {c : Fin n} {i : ZMod 4}
    (hs : IsState edge A (L₁ ++ p :: L₂)) (hee : ∀ d, edge (edge d) = d) (hc : c ∈ A)
    (hpe : edge p = (c, i))
    (h : s.IsValid edge over (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂))
    (hov : over c = decide (i = 1 ∨ i = 3)) :
    ∃ s', Sketch.IsValid edge over A (L₁ ++ p :: L₂) s' := by
  classical
  have hs₀ := hs.cross hee hc hpe
  have hcp : edge (c, i) = p := by rw [← hpe, hee]
  have hpA : p.1 ∉ A := hs.notMem p (by simp)
  have hpc : p.1 ≠ c := fun e => hpA (e ▸ hc)
  obtain ⟨n1, n2, n3, n12, n13, n23⟩ := zmod4_add_ne i
  have hL : ∀ d ∈ L₁ ++ L₂, d.1 ≠ c ∧ d ≠ p := fun d hd => by
    have hnd := hs.nodup
    rw [List.nodup_middle, List.nodup_cons] at hnd
    have hm : d ∈ L₁ ++ p :: L₂ := by
      rw [List.mem_append] at hd ⊢
      exact hd.imp_right (List.mem_cons_of_mem _)
    exact ⟨fun e => hs.notMem d hm (e ▸ hc), fun e => hnd.1 (e ▸ hd)⟩
  -- the columns
  set a : Fin n × ZMod 4 := (c, i + 1) with ha
  set b : Fin n × ZMod 4 := (c, i + 2) with hb
  set e : Fin n × ZMod 4 := (c, i + 3) with he
  obtain ⟨hpw₁, hpw₂, hpw₁₂⟩ := List.pairwise_append.1 h.pairwise
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw₂
  obtain ⟨⟨hab, hae, ha₂⟩, ⟨hbe, hb₂⟩, he₂, hpw₂⟩ := hpw₂
  set xa := s.col a
  set xb := s.col b
  set xe := s.col e
  set O : Set ℝ := {x | ∃ d ∈ L₁ ++ L₂, s.col d = x} with hO
  have hOout : ∀ x ∈ O, x < xa ∨ xe < x := by
    rintro x ⟨d, hd, rfl⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact Or.inl (hpw₁₂ d hd a (by simp))
    · exact Or.inr (he₂ d hd)
  set op := ((L₁ ++ a :: b :: e :: L₂).map s.col).toFinset with hop
  have hop' : ∀ x, x ∈ op ↔ x ∈ O ∨ x = xa ∨ x = xb ∨ x = xe := fun _ => mem_map_three
  have hop'' : ∀ col' : Fin n × ZMod 4 → ℝ, (∀ d ∈ L₁ ++ L₂, col' d = s.col d) → ∀ x,
      (x ∈ ((L₁ ++ p :: L₂).map col').toFinset ↔ x ∈ O ∨ x = col' p) := fun _ hcol _ =>
    mem_map_one hcol
  have hpw' : ∀ col' : Fin n × ZMod 4 → ℝ, (∀ d ∈ L₁ ++ L₂, col' d = s.col d) →
      xa < col' p → col' p < xe → (L₁ ++ p :: L₂).Pairwise fun d d' => col' d < col' d' :=
    fun _ hcol => pairwise_three_to_one h.pairwise hcol
  have hA : ∀ d : Fin n × ZMod 4, d.1 ≠ c → (d.1 ∈ A.erase c ↔ d.1 ∈ A) := fun d hd => by
    simp [hd]
  have hcases := fun d hd => active_cross_cases (p := p) (c := c) (i := i) (d := d) hs hc hd
  have hnewcases := fun d hd hd₀ =>
    active_cross_new (p := p) (c := c) (i := i) (d := d) hs hc hd hd₀
  have hcard := h.card_le
  simp only [List.length_append, List.length_cons, Finset.card_erase_of_mem hc] at hcard
  have hcA : 0 < A.card := Finset.card_pos.2 ⟨c, hc⟩
  have posInj : ∀ P : ℝ × ℝ, s.height < P.2 → Set.InjOn (Function.update s.pos c P) A :=
    fun _ => injOn_update_pos h.pos_le h.pos_injOn
  have posSub : ∀ P : ℝ × ℝ, s.pos '' (A.erase c : Set (Fin n)) ⊆
      Function.update s.pos c P '' (A : Set (Fin n)) := image_erase_subset_update s.pos
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := zmod4_sub_table i
  have d0 : dirVec 0 = ((0, 1) : ℝ × ℝ) := rfl
  have d1 : dirVec 1 = ((-1, 0) : ℝ × ℝ) := rfl
  have d2 : dirVec 2 = ((0, -1) : ℝ × ℝ) := rfl
  have d3 : dirVec 3 = ((1, 0) : ℝ × ℝ) := rfl
  set Y := s.height + 1 with hY
  let pre : Fin n × ZMod 4 → List (ℝ × ℝ) :=
    Function.update (Function.update (fun _ => []) a [(xa, Y)]) e [(xe, Y)]
  let s' : Sketch n :=
    { height := Y
      pts := (xa, Y) ::ₘ (xe, Y) ::ₘ s.pts
      col := Function.update s.col p xb
      path := fun d => pre d ++ s.path d ++ (pre (edge d)).reverse
      pos := Function.update s.pos c (xb, Y)
      top := Function.update s.top c i }
  have hea : e ≠ a := by simp [ha, he, n13.symm]
  have hbe' : b ≠ e := by simp [hb, he, n23]
  have hba : b ≠ a := by simp [ha, hb, n12.symm]
  have hpre : ∀ d, d ≠ a → d ≠ e → pre d = [] := fun d h1 h2 => by simp [pre, h1, h2]
  have hcol : ∀ d, d ≠ p → s'.col d = s.col d := fun d hd => by simp [s', hd]
  refine ⟨s', h.extend hs hee hs₀ (fun _ => rfl) ?_
    (hpw' _ (fun d hd => hcol d (hL d hd).2) (by simp [s', hab]) (by simp [s', hbe]))
    ?_ (fun u hu => ?_) (posInj _ (by simp [hY])) (fun u hu => ?_) ?_ (fun d hd => ?_) ?_
    (fun d hd => ?_)
    (fun d hd => ((active_cross hs hc d).1 hd).1) (fun d hd T hT => ?_)
    fun d hd hd₀ T T' hT hT' => ?_⟩
  · simp only [s', pre]
    rw [sum_update_coe _ (by simp [hea]), sum_update_coe _ rfl]
    simp [← Multiset.cons_coe, ← Multiset.singleton_add]
    abel
  · refine (h.board.addRow (l := xa) (r := xe) (by linarith) (hab.trans hbe)
      (fun x hx => Or.inl ((hop' x).2 (by tauto))) (fun x => ?_) (posSub _) fun x hx h1 h2 => ?_)
    · rw [hop'' _ (fun d hd => hcol d (hL d hd).2), hop',
        show s'.col p = xb by simp [s']]
      constructor
      · rintro (hx | rfl)
        · refine Or.inl ⟨Or.inl hx, ?_⟩
          rcases hOout x hx with h' | h' <;> constructor <;> intro e' <;> linarith
        · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), hab.ne', hbe.ne⟩
      · tauto
    · rcases (hop' x).1 hx with hx | rfl | rfl | rfl
      · rcases hOout x hx with h' | h' <;> linarith
      · linarith
      · exact ⟨c, hc, by simp [s', hY]⟩
      · linarith
  · simp only [s']
    by_cases huc : u = c
    · simp [huc]
    · rw [Function.update_of_ne huc]
      linarith [h.pos_le u (Finset.mem_erase.2 ⟨huc, hu⟩)]
  · simp only [s']
    by_cases huc : u = c
    · simp [huc, hov]
    · simp [huc, h.over_eq u (Finset.mem_erase.2 ⟨huc, hu⟩)]
  · simp only [s', Multiset.card_cons, List.length_append, List.length_cons]
    omega
  · simp only [s', Multiset.map_cons, Multiset.mem_cons]
    simp only [List.mem_append, List.mem_cons] at hd
    by_cases hdp : d = p
    · subst hdp
      refine Or.inr (Or.inr ?_)
      rw [Function.update_self]
      exact h.open_corner b (by simp [hb])
    · rw [Function.update_of_ne hdp]
      exact Or.inr (Or.inr (h.open_corner d (by simp; tauto)))
  · obtain ⟨Qa, hQa, ea, la⟩ := h.exists_corner (d := a) (by simp [ha])
    obtain ⟨Qe, hQe, ee, le⟩ := h.exists_corner (d := e) (by simp [he])
    have := h.card_capRows_lt (s' := s') (fun P hP => by simp [s', hP])
      (fun P hP => by
        simp only [s', Multiset.mem_cons] at hP
        rcases hP with rfl | rfl | hP
        exacts [Or.inr (by simp [hY]), Or.inr (by simp [hY]), Or.inl hP])
      (y := Y) (by linarith) ⟨(xa, Y), by simp [s'], rfl⟩ fun P hP hPy => by
        simp only [s', Multiset.mem_cons] at hP
        rcases hP with rfl | rfl | hP
        · exact ⟨Qa, by simp [s', hQa], ea, by linarith⟩
        · exact ⟨Qe, by simp [s', hQe], ee, by linarith⟩
        · linarith [h.board.le_height P hP]
    have h₀ := h.card_le_capRows
    rw [Finset.card_erase_of_mem hc] at h₀
    omega
  · have hdc : d.1 ≠ c := fun e' => hd (Or.inl (e' ▸ hc))
    exact hpre d (fun e' => hdc (by rw [e'])) fun e' => hdc (by rw [e'])
  · have hTY : Y < T := hT
    rcases hcases d hd with rfl | rfl | rfl | ⟨hdc, hdp⟩
    · refine ⟨Y, by linarith, [(xb, Y)], ?_, ?_⟩
      · simp [start, s', pre, hc, ha, he, n13, xa]
      · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
          Function.update_self, t1, d1, d2, List.cons_append, List.nil_append]
        refine ⟨⟨Or.inr ⟨hab.ne', rfl⟩, ?_, Or.inl ⟨by simp, by simp⟩⟩,
          _, _, _, rfl, xb - xa, by linarith, ?_⟩
        · simp [show xb ≠ s.col (c, i + 1) from hab.ne']
        · ext <;> simp [xa, ha]
    · refine ⟨Y, by linarith, [], ?_, ?_⟩
      · rw [hpre b hba hbe']
        simp [start, s', hc, hb, xb]
      · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
          Function.update_self, t2, List.nil_append]
        exact leaves_step _ _
    · refine ⟨Y, by linarith, [(xb, Y)], ?_, ?_⟩
      · simp [start, s', pre, hc, he, xe]
      · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
          Function.update_self, t3, d3, d2, List.cons_append, List.nil_append]
        refine ⟨⟨Or.inr ⟨hbe.ne, rfl⟩, ?_, Or.inl ⟨by simp, by simp⟩⟩,
          _, _, _, rfl, xe - xb, by linarith, ?_⟩
        · simp [show xb ≠ s.col (c, i + 3) from hbe.ne]
        · ext <;> simp [xe, he]
    · exact hold_self (by linarith) (by simp [start, s', hdc, hdp, hA d hdc])
        (by simp [dir, s', hdc, hA d hdc])
        (hpre d (fun e' => hdc (by rw [e'])) fun e' => hdc (by rw [e']))
  · have hTY : Y < T ∧ Y < T' := ⟨hT, hT'⟩
    have hprep : pre p = [] := hpre p (fun e' => hpc (by rw [e'])) fun e' => hpc (by rw [e'])
    have hprei : pre (c, i) = [] := hpre _ (by simp [ha, n1.symm]) (by simp [he, n3.symm])
    rcases hnewcases d hd hd₀ with rfl | rfl
    · simp only [start, dir, s', hpA, hc, hpe, if_false, if_true, Function.update_self, d2,
        hprep, hprei, List.reverse_nil, List.append_nil, List.nil_append]
      exact ⟨Or.inl ⟨rfl, hTY.1.ne'⟩, _, _, _, rfl, T - Y, by linarith,
        by ext <;> simp⟩
    · simp only [start, dir, s', hpA, hc, hcp, if_false, if_true, Function.update_self,
        sub_self, d0, hprep, hprei, List.reverse_nil, List.append_nil, List.nil_append]
      exact ⟨Or.inl ⟨rfl, hTY.2.ne⟩, _, _, _, rfl, T' - Y, by linarith,
        by ext <;> simp⟩

/-- **A crossing on three neighbours whose east–west strand is over.** -/
theorem IsValid.cross_turned {p : Fin n × ZMod 4} {c : Fin n} {i : ZMod 4}
    (hs : IsState edge A (L₁ ++ p :: L₂)) (hee : ∀ d, edge (edge d) = d) (hc : c ∈ A)
    (hpe : edge p = (c, i))
    (h : s.IsValid edge over (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂))
    (hov : over c = decide (i + 1 = 1 ∨ i + 1 = 3)) :
    ∃ s', Sketch.IsValid edge over A (L₁ ++ p :: L₂) s' := by
  classical
  have hs₀ := hs.cross hee hc hpe
  have hcp : edge (c, i) = p := by rw [← hpe, hee]
  have hpA : p.1 ∉ A := hs.notMem p (by simp)
  have hpc : p.1 ≠ c := fun e => hpA (e ▸ hc)
  obtain ⟨n1, n2, n3, n12, n13, n23⟩ := zmod4_add_ne i
  have hL : ∀ d ∈ L₁ ++ L₂, d.1 ≠ c ∧ d ≠ p := fun d hd => by
    have hnd := hs.nodup
    rw [List.nodup_middle, List.nodup_cons] at hnd
    have hm : d ∈ L₁ ++ p :: L₂ := by
      rw [List.mem_append] at hd ⊢
      exact hd.imp_right (List.mem_cons_of_mem _)
    exact ⟨fun e => hs.notMem d hm (e ▸ hc), fun e => hnd.1 (e ▸ hd)⟩
  -- the columns
  set a : Fin n × ZMod 4 := (c, i + 1) with ha
  set b : Fin n × ZMod 4 := (c, i + 2) with hb
  set e : Fin n × ZMod 4 := (c, i + 3) with he
  obtain ⟨hpw₁, hpw₂, hpw₁₂⟩ := List.pairwise_append.1 h.pairwise
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw₂
  obtain ⟨⟨hab, hae, ha₂⟩, ⟨hbe, hb₂⟩, he₂, hpw₂⟩ := hpw₂
  set xa := s.col a
  set xb := s.col b
  set xe := s.col e
  set O : Set ℝ := {x | ∃ d ∈ L₁ ++ L₂, s.col d = x} with hO
  have hOout : ∀ x ∈ O, x < xa ∨ xe < x := by
    rintro x ⟨d, hd, rfl⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact Or.inl (hpw₁₂ d hd a (by simp))
    · exact Or.inr (he₂ d hd)
  set op := ((L₁ ++ a :: b :: e :: L₂).map s.col).toFinset with hop
  have hop' : ∀ x, x ∈ op ↔ x ∈ O ∨ x = xa ∨ x = xb ∨ x = xe := fun _ => mem_map_three
  have hop'' : ∀ col' : Fin n × ZMod 4 → ℝ, (∀ d ∈ L₁ ++ L₂, col' d = s.col d) → ∀ x,
      (x ∈ ((L₁ ++ p :: L₂).map col').toFinset ↔ x ∈ O ∨ x = col' p) := fun _ hcol _ =>
    mem_map_one hcol
  have hpw' : ∀ col' : Fin n × ZMod 4 → ℝ, (∀ d ∈ L₁ ++ L₂, col' d = s.col d) →
      xa < col' p → col' p < xe → (L₁ ++ p :: L₂).Pairwise fun d d' => col' d < col' d' :=
    fun _ hcol => pairwise_three_to_one h.pairwise hcol
  have hA : ∀ d : Fin n × ZMod 4, d.1 ≠ c → (d.1 ∈ A.erase c ↔ d.1 ∈ A) := fun d hd => by
    simp [hd]
  have hcases := fun d hd => active_cross_cases (p := p) (c := c) (i := i) (d := d) hs hc hd
  have hnewcases := fun d hd hd₀ =>
    active_cross_new (p := p) (c := c) (i := i) (d := d) hs hc hd hd₀
  have hcard := h.card_le
  simp only [List.length_append, List.length_cons, Finset.card_erase_of_mem hc] at hcard
  have hcA : 0 < A.card := Finset.card_pos.2 ⟨c, hc⟩
  have posInj : ∀ P : ℝ × ℝ, s.height < P.2 → Set.InjOn (Function.update s.pos c P) A :=
    fun _ => injOn_update_pos h.pos_le h.pos_injOn
  have posSub : ∀ P : ℝ × ℝ, s.pos '' (A.erase c : Set (Fin n)) ⊆
      Function.update s.pos c P '' (A : Set (Fin n)) := image_erase_subset_update s.pos
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := zmod4_sub_table i
  have d0 : dirVec 0 = ((0, 1) : ℝ × ℝ) := rfl
  have d1 : dirVec 1 = ((-1, 0) : ℝ × ℝ) := rfl
  have d2 : dirVec 2 = ((0, -1) : ℝ × ℝ) := rfl
  have d3 : dirVec 3 = ((1, 0) : ℝ × ℝ) := rfl
  obtain ⟨xm, hbm, hme, hxm⟩ := exists_between_notMem {xb} {xe}
    ((s.pts.map Prod.fst).toFinset ∪ op)
    (fun u hu v hv => by rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]; exact hbe)
  obtain ⟨xd, hmd, hde, hxd⟩ := exists_between_notMem {xm} {xe}
    ((s.pts.map Prod.fst).toFinset ∪ op)
    (fun u hu v hv => by rw [Finset.mem_singleton.1 hu]; exact hme v hv)
  simp only [Finset.mem_union, not_or, Multiset.mem_toFinset] at hxm hxd
  simp only [Finset.mem_singleton, forall_eq] at hbm hme hmd hde
  have hxmd : xd ≠ xm := hmd.ne'
  set Y₁ := s.height + 1 with hY₁
  set Y₂ := s.height + 2 with hY₂
  set Y₃ := s.height + 3 with hY₃
  let pre : Fin n × ZMod 4 → List (ℝ × ℝ) :=
    Function.update (Function.update (Function.update (Function.update (fun _ => [])
      a [(xm, Y₃), (xa, Y₃)]) b [(xb, Y₂)]) e [(xm, Y₁), (xe, Y₁)]) (c, i) [(xd, Y₂)]
  let s' : Sketch n :=
    { height := Y₃
      pts := (xa, Y₃) ::ₘ (xm, Y₃) ::ₘ (xb, Y₂) ::ₘ (xd, Y₂) ::ₘ (xm, Y₁) ::ₘ (xe, Y₁) ::ₘ s.pts
      col := Function.update s.col p xd
      path := fun d => pre d ++ s.path d ++ (pre (edge d)).reverse
      pos := Function.update s.pos c (xm, Y₂)
      top := Function.update s.top c (i + 1) }
  have hpa : pre a = [(xm, Y₃), (xa, Y₃)] := by simp [pre, ha, hb, he, n1, n12, n13]
  have hpb : pre b = [(xb, Y₂)] := by simp [pre, hb, he, n2, n23]
  have hpe' : pre e = [(xm, Y₁), (xe, Y₁)] := by simp [pre, he, n3]
  have hpre : ∀ d : Fin n × ZMod 4, d.1 ≠ c → pre d = [] := fun d hd => by
    have : ∀ j, d ≠ (c, j) := fun j e' => hd (by rw [e'])
    simp [pre, ha, hb, he, this]
  have hcol : ∀ d, d ≠ p → s'.col d = s.col d := fun d hd => by simp [s', hd]
  refine ⟨s', h.extend hs hee hs₀ (fun _ => rfl) ?_
    (hpw' _ (fun d hd => hcol d (hL d hd).2) (by simp [s']; linarith) (by simp [s', hde]))
    ?_ (fun u hu => ?_) (posInj _ (by simp [hY₂])) (fun u hu => ?_) ?_ (fun d hd => ?_) ?_
    (fun d hd => ?_)
    (fun d hd => ((active_cross hs hc d).1 hd).1) (fun d hd T hT => ?_)
    fun d hd hd₀ T T' hT hT' => ?_⟩
  · simp only [s', pre]
    rw [sum_update_coe _ (by simp [ha, hb, he, n1.symm, n2.symm, n3.symm]),
      sum_update_coe _ (by simp [ha, hb, he, n13.symm, n23.symm]),
      sum_update_coe _ (by simp [ha, hb, n12.symm]), sum_update_coe _ rfl]
    simp [← Multiset.cons_coe, ← Multiset.singleton_add]
    abel
  · have hsub : s.pos '' (A.erase c : Set (Fin n)) ⊆ s'.pos '' (A : Set (Fin n)) := posSub _
    have out : ∀ x ∈ O, x ≠ xa ∧ x ≠ xb ∧ x ≠ xe ∧ x ≠ xm ∧ x ≠ xd ∧ ¬ (xa < x ∧ x < xe) :=
      fun x hx => by
        rcases hOout x hx with h' | h' <;>
          exact ⟨by intro e'; linarith, by intro e'; linarith, by intro e'; linarith,
            by intro e'; linarith, by intro e'; linarith, by rintro ⟨u, v⟩; linarith⟩
    let op₁ : Finset ℝ := insert xm (op.erase xe)
    let op₂ : Finset ℝ := insert xd (op₁.erase xb)
    have m1 : ∀ x, x ∈ op₁ ↔ x ∈ O ∨ x = xa ∨ x = xb ∨ x = xm := fun x => by
      simp only [op₁, Finset.mem_insert, Finset.mem_erase, hop']
      constructor
      · rintro (rfl | ⟨hne, hx | rfl | rfl | rfl⟩)
        exacts [Or.inr (Or.inr (Or.inr rfl)), Or.inl hx, Or.inr (Or.inl rfl),
          Or.inr (Or.inr (Or.inl rfl)), absurd rfl hne]
      · rintro (hx | rfl | rfl | rfl)
        exacts [Or.inr ⟨(out x hx).2.2.1, Or.inl hx⟩,
          Or.inr ⟨(hab.trans hbe).ne, Or.inr (Or.inl rfl)⟩,
          Or.inr ⟨hbe.ne, Or.inr (Or.inr (Or.inl rfl))⟩, Or.inl rfl]
    have m2 : ∀ x, x ∈ op₂ ↔ x ∈ O ∨ x = xa ∨ x = xm ∨ x = xd := fun x => by
      simp only [op₂, Finset.mem_insert, Finset.mem_erase, m1]
      constructor
      · rintro (rfl | ⟨hne, hx | rfl | rfl | rfl⟩)
        exacts [Or.inr (Or.inr (Or.inr rfl)), Or.inl hx, Or.inr (Or.inl rfl), absurd rfl hne,
          Or.inr (Or.inr (Or.inl rfl))]
      · rintro (hx | rfl | rfl | rfl)
        exacts [Or.inr ⟨(out x hx).2.1, Or.inl hx⟩, Or.inr ⟨hab.ne, Or.inr (Or.inl rfl)⟩,
          Or.inr ⟨hbm.ne', Or.inr (Or.inr (Or.inr rfl))⟩, Or.inl rfl]
    have b1 : IsBoard ((xm, Y₁) ::ₘ (xe, Y₁) ::ₘ s.pts) op₁ Y₁ (s'.pos '' A) := by
      refine h.board.addRow (by linarith) hme (fun x hx => ?_) (fun x => ?_) hsub
        fun x hx h1 h2 => ?_
      · rcases hx with rfl | rfl
        exacts [Or.inr hxm.1, Or.inl ((hop' _).2 (Or.inr (Or.inr (Or.inr rfl))))]
      · simp only [op₁, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hne, hx⟩)
          · exact Or.inr ⟨Or.inl rfl, hxm.2⟩
          · exact Or.inl ⟨hx, fun e' => hxm.2 (e' ▸ hx), hne⟩
        · rintro (⟨hx, -, hne⟩ | ⟨rfl | rfl, hno⟩)
          exacts [Or.inr ⟨hne, hx⟩, Or.inl rfl,
            absurd ((hop' _).2 (Or.inr (Or.inr (Or.inr rfl)))) hno]
      · rcases (hop' x).1 hx with hx | rfl | rfl | rfl
        · exact absurd ⟨by linarith, h2⟩ (out x hx).2.2.2.2.2
        all_goals linarith
    have b2 : IsBoard ((xb, Y₂) ::ₘ (xd, Y₂) ::ₘ (xm, Y₁) ::ₘ (xe, Y₁) ::ₘ s.pts) op₂ Y₂
        (s'.pos '' A) := by
      refine b1.addRow (by linarith) (by linarith) (fun x hx => ?_) (fun x => ?_) subset_rfl
        fun x hx h1 h2 => ?_
      · rcases hx with rfl | rfl
        · exact Or.inl ((m1 _).2 (Or.inr (Or.inr (Or.inl rfl))))
        · refine Or.inr ?_
          simp only [Multiset.map_cons, Multiset.mem_cons, not_or]
          exact ⟨hxmd, hde.ne, hxd.1⟩
      · have hxd1 : xd ∉ op₁ := by
          simp only [op₁, Finset.mem_insert, Finset.mem_erase]
          rintro (e' | ⟨-, hx⟩)
          exacts [hxmd e', hxd.2 hx]
        simp only [op₂, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hne, hx⟩)
          · exact Or.inr ⟨Or.inr rfl, hxd1⟩
          · exact Or.inl ⟨hx, hne, fun e' => hxd1 (e' ▸ hx)⟩
        · rintro (⟨hx, hne, -⟩ | ⟨rfl | rfl, hno⟩)
          exacts [Or.inr ⟨hne, hx⟩, absurd ((m1 _).2 (Or.inr (Or.inr (Or.inl rfl)))) hno,
            Or.inl rfl]
      · rcases (m1 x).1 hx with hx | rfl | rfl | rfl
        · exact absurd ⟨by linarith, by linarith⟩ (out x hx).2.2.2.2.2
        · linarith
        · linarith
        · exact ⟨c, hc, by simp [s', hY₂]⟩
    refine b2.addRow (by linarith) (by linarith)
      (fun x hx => Or.inl ((m2 x).2
        (hx.elim (fun e' => Or.inr (Or.inl e')) fun e' => Or.inr (Or.inr (Or.inl e')))))
      (fun x => ?_) subset_rfl fun x hx h1 h2 => ?_
    · rw [hop'' _ (fun d hd => hcol d (hL d hd).2), m2, show s'.col p = xd by simp [s']]
      constructor
      · rintro (hx | rfl)
        · exact Or.inl ⟨Or.inl hx, (out x hx).1, (out x hx).2.2.2.1⟩
        · exact Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), by intro e'; linarith, hxmd⟩
      · rintro (⟨hx | rfl | rfl | rfl, h1, h2⟩ | ⟨hx, hno⟩)
        exacts [Or.inl hx, absurd rfl h1, absurd rfl h2, Or.inr rfl, absurd (hx.elim
          (fun e' => Or.inr (Or.inl e')) fun e' => Or.inr (Or.inr (Or.inl e'))) hno]
    · rcases (m2 x).1 hx with hx | rfl | rfl | rfl
      · exact absurd ⟨h1, by linarith⟩ (out x hx).2.2.2.2.2
      all_goals linarith
  · simp only [s']
    by_cases huc : u = c
    · simp [huc, hY₂, hY₃]; linarith
    · rw [Function.update_of_ne huc]
      linarith [h.pos_le u (Finset.mem_erase.2 ⟨huc, hu⟩)]
  · simp only [s']
    by_cases huc : u = c
    · simp [huc, hov]
    · simp [huc, h.over_eq u (Finset.mem_erase.2 ⟨huc, hu⟩)]
  · simp only [s', Multiset.card_cons, List.length_append, List.length_cons]
    omega
  · simp only [s', Multiset.map_cons, Multiset.mem_cons]
    simp only [List.mem_append, List.mem_cons] at hd
    by_cases hdp : d = p
    · subst hdp
      simp
    · rw [Function.update_of_ne hdp]
      iterate 6 refine Or.inr ?_
      exact h.open_corner d (by simp; tauto)
  · obtain ⟨Qa, hQa, ea, la⟩ := h.exists_corner (d := a) (by simp [ha])
    have := h.card_capRows_lt (s' := s') (fun P hP => by simp [s', hP])
      (fun P hP => by
        simp only [s', Multiset.mem_cons] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | hP
        iterate 6 exact Or.inr (show s.height < _ by simp [hY₁, hY₂, hY₃])
        exact Or.inl hP)
      (y := Y₃) (by linarith) ⟨(xa, Y₃), by simp [s'], rfl⟩ fun P hP hPy => by
        simp only [s', Multiset.mem_cons] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | hP
        · exact ⟨Qa, by simp [s', hQa], ea, by linarith⟩
        · exact ⟨(xm, Y₁), by simp [s'], rfl, show Y₁ < Y₃ by linarith⟩
        iterate 4 linarith [show (_ : ℝ) = Y₃ from hPy]
        linarith [h.board.le_height P hP]
    have h₀ := h.card_le_capRows
    rw [Finset.card_erase_of_mem hc] at h₀
    omega
  · exact hpre d fun e' => hd (Or.inl (e' ▸ hc))
  · have hTY : Y₃ < T := hT
    rcases hcases d hd with rfl | rfl | rfl | ⟨hdc, hdp⟩
    · refine ⟨Y₃, by linarith, [(xm, Y₂), (xm, Y₃)], ?_, ?_⟩
      · rw [hpa]
        simp [start, s', hc, ha, xa]
      · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
          Function.update_self, t4, d0, d2, List.cons_append, List.nil_append]
        refine ⟨⟨Or.inl ⟨rfl, by simp [hY₂, hY₃]⟩, ?_, Or.inr ⟨?_, rfl⟩, ?_,
          Or.inl ⟨by simp, by simp⟩⟩, _, _, _, rfl, Y₃ - Y₂, by linarith, ?_⟩
        · simp ; intro e'; linarith
        · simp ; intro e'; linarith
        · simp ; intro e'; linarith
        · ext <;> simp
    · refine ⟨Y₂, by linarith, [(xm, Y₂)], ?_, ?_⟩
      · rw [hpb]
        simp [start, s', hc, hb, xb]
      · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
          Function.update_self, t5, d1, d2, List.cons_append, List.nil_append]
        refine ⟨⟨Or.inr ⟨?_, rfl⟩, ?_, Or.inl ⟨by simp, by simp⟩⟩,
          _, _, _, rfl, xm - xb, by linarith, ?_⟩
        · simp; intro e'; linarith
        · simp; intro e'; linarith
        · ext <;> simp [xb, hb]
    · refine ⟨Y₁, by linarith, [(xm, Y₂), (xm, Y₁)], ?_, ?_⟩
      · rw [hpe']
        simp [start, s', hc, he, xe]
      · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
          Function.update_self, t6, d2, List.cons_append, List.nil_append]
        refine ⟨⟨Or.inl ⟨rfl, by simp [hY₂, hY₁]⟩, ?_, Or.inr ⟨?_, rfl⟩, ?_,
          Or.inl ⟨by simp, by simp⟩⟩, _, _, _, rfl, Y₂ - Y₁, by linarith, ?_⟩
        · simp; intro e'; linarith
        · simp; intro e'; linarith
        · simp; intro e'; linarith
        · ext <;> simp
    · exact hold_self (by linarith) (by simp [start, s', hdc, hdp, hA d hdc])
        (by simp [dir, s', hdc, hA d hdc]) (hpre d hdc)
  · have hTY : Y₃ < T ∧ Y₃ < T' := ⟨hT, hT'⟩
    have hprep : pre p = [] := hpre p hpc
    have hprei : pre (c, i) = [(xd, Y₂)] := by simp [pre]
    rcases hnewcases d hd hd₀ with rfl | rfl
    · simp only [start, dir, s', hpA, hc, hpe, if_false, if_true, Function.update_self, d2,
        hprep, hprei, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      refine ⟨⟨Or.inl ⟨rfl, fun e' => ?_⟩, ?_, Or.inr ⟨hxmd, rfl⟩⟩,
        _, _, _, rfl, T - Y₂, by linarith, ?_⟩
      · linarith [show T = Y₂ from e']
      · simp [hxmd]
      · ext <;> simp
    · simp only [start, dir, s', hpA, hc, hcp, if_false, if_true, Function.update_self,
        t7, d3, hprep, hprei, List.reverse_nil, List.append_nil, List.cons_append,
        List.nil_append]
      refine ⟨⟨Or.inr ⟨hxmd.symm, rfl⟩, ?_, Or.inl ⟨rfl, fun e' => ?_⟩⟩,
        _, _, _, rfl, xd - xm, by linarith, ?_⟩
      · simp [hxmd.symm]
      · linarith [show Y₂ = T' from e']
      · ext <;> simp


/-- **A crossing on three neighbours.** -/
theorem IsValid.cross {p : Fin n × ZMod 4} {c : Fin n} {i : ZMod 4}
    (hs : IsState edge A (L₁ ++ p :: L₂)) (hee : ∀ d, edge (edge d) = d) (hc : c ∈ A)
    (hpe : edge p = (c, i))
    (h : s.IsValid edge over (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂)) :
    ∃ s', Sketch.IsValid edge over A (L₁ ++ p :: L₂) s' := by
  by_cases hov : over c = decide (i = 1 ∨ i = 3)
  · exact h.cross_straight hs hee hc hpe hov
  · refine h.cross_turned hs hee hc hpe ?_
    rw [decide_odd_succ]
    revert hov
    cases over c <;> cases decide (i = 1 ∨ i = 3) <;> simp

end LowDimensionalTopology.Sketch
