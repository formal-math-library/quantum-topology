/-
The last move of the sweep, sketched.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.SketchCross

/-!
# A crossing on a line of four darts

A crossing that closes a line of four darts is drawn by two rows; the upper one is the top of the
sketch and is run westwards, so with the outside on its right, along an arc that leaves the outer
corner.

## Main results

* `LowDimensionalTopology.Sketch.IsValid.root`: the move, with the top row.
-/

open Diagram.Realization

noncomputable section

namespace LowDimensionalTopology.Sketch

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {over : Fin n → Bool}
  {A : Finset (Fin n)} {s : Sketch n} {c : Fin n} {i : ZMod 4}

/-- The residues seen from `i + 3`. -/
private theorem zmod4_sub_three (i : ZMod 4) :
    i - (i + 3) = 1 ∧ i + 1 - (i + 3) = 2 ∧ i + 2 - (i + 3) = 3 := by
  revert i; decide

/-- The four darts of a crossing, from any one of them. -/
theorem mem_fourDarts (d : Fin n × ZMod 4) :
    d ∈ [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)] ↔ d.1 = c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨c', j⟩ := d
    obtain rfl : c' = c := h
    by_cases hj : j = i
    · simp [hj]
    · rcases zmod4_ne hj with rfl | rfl | rfl <;> simp

/-- Setting the crossing on the line does not change the active darts. -/
theorem active_fourDarts (hc : c ∈ A) (d : Fin n × ZMod 4) :
    Active (A.erase c) [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)] d ↔ Active A [] d := by
  unfold Active
  rw [mem_fourDarts, Finset.mem_erase]
  by_cases h : d.1 = c
  · simp [h, hc]
  · simp [h]

/-- The state with the crossing on the line, from any of its darts. -/
theorem isState_fourDarts (hs : IsState edge A []) (hc : c ∈ A) :
    IsState edge (A.erase c) [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)] where
  nodup := by
    obtain ⟨n1, n2, n3, n12, n13, n23⟩ := zmod4_add_ne i
    simp [n1.symm, n2.symm, n3.symm, n12, n13, n23]
  notMem := fun d hd => by simp [(mem_fourDarts d).1 hd]
  active_edge := fun d hd =>
    (active_fourDarts hc _).2 (hs.active_edge d ((active_fourDarts hc d).1 hd))

/-- The top row of a sketch, run westwards along the path of `x`. -/
def HasTopRow (s : Sketch n) (x : Fin n × ZMod 4) : Prop :=
  ∃ P Q, [P, Q] <:+: s.path x ∧ P.2 = s.height ∧ Q.2 = s.height ∧ Q.1 < P.1

/-- **A crossing closing a line of four darts.** -/
theorem IsValid.root (hs : IsState edge A []) (hee : ∀ d, edge (edge d) = d) (hc : c ∈ A)
    (h : s.IsValid edge over (A.erase c) [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)]) :
    ∃ (s' : Sketch n) (x : Fin n × ZMod 4), Sketch.IsValid edge over A [] s' ∧
      (x = (c, i) ∨ x = edge (c, i + 3)) ∧ s'.HasTopRow x := by
  classical
  have hs₀ := isState_fourDarts (i := i) hs hc
  obtain ⟨n1, n2, n3, n12, n13, n23⟩ := zmod4_add_ne i
  have hpw := h.pairwise
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  set xa := s.col (c, i)
  set xb := s.col (c, i + 1)
  set xe := s.col (c, i + 2)
  set xd := s.col (c, i + 3)
  obtain ⟨⟨hab, -, -⟩, ⟨hbe, -⟩, hed, -⟩ := hpw
  set Y := s.height + 1 with hY
  set Z := s.height + 2 with hZ
  set op := ([(c, i), (c, i + 1), (c, i + 2), (c, i + 3)].map s.col).toFinset
  have hop : ∀ x, x ∈ op ↔ x = xa ∨ x = xb ∨ x = xe ∨ x = xd := fun x => by
    simp [op, xa, xb, xe, xd]
  have hA : ∀ d : Fin n × ZMod 4, d.1 ≠ c → (d.1 ∈ A.erase c ↔ d.1 ∈ A) := fun d hd => by
    simp [hd]
  have hcard := h.card_le
  simp only [List.length_cons, List.length_nil, Finset.card_erase_of_mem hc] at hcard
  have hcA : 0 < A.card := Finset.card_pos.2 ⟨c, hc⟩
  have d0 : dirVec 0 = ((0, 1) : ℝ × ℝ) := rfl
  have d1 : dirVec 1 = ((-1, 0) : ℝ × ℝ) := rfl
  have d2 : dirVec 2 = ((0, -1) : ℝ × ℝ) := rfl
  have d3 : dirVec 3 = ((1, 0) : ℝ × ℝ) := rfl
  obtain ⟨t1, t2, t3, -, -, -, -⟩ := zmod4_sub_table i
  obtain ⟨u0, u1, u2⟩ := zmod4_sub_three i
  have hcases : ∀ d : Fin n × ZMod 4,
      d = (c, i) ∨ d = (c, i + 1) ∨ d = (c, i + 2) ∨ d = (c, i + 3) ∨ d.1 ≠ c := fun d => by
    by_cases hd : d.1 = c
    · have := (mem_fourDarts (c := c) (i := i) d).2 hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    · exact Or.inr (Or.inr (Or.inr (Or.inr hd)))
  by_cases hov : over c = decide (i + 3 = 1 ∨ i + 3 = 3)
  · -- the last dart goes round over the top
    let pre : Fin n × ZMod 4 → List (ℝ × ℝ) :=
      Function.update (Function.update (Function.update (fun _ => [])
        (c, i) [(xa, Y)]) (c, i + 2) [(xe, Y)]) (c, i + 3) [(xb, Z), (xd, Z)]
    let s' : Sketch n :=
      { height := Z
        pts := (xb, Z) ::ₘ (xd, Z) ::ₘ (xa, Y) ::ₘ (xe, Y) ::ₘ s.pts
        col := s.col
        path := fun d => pre d ++ s.path d ++ (pre (edge d)).reverse
        pos := Function.update s.pos c (xb, Y)
        top := Function.update s.top c (i + 3) }
    have hpa : pre (c, i) = [(xa, Y)] := by simp [pre, n2.symm, n3.symm]
    have hpe : pre (c, i + 2) = [(xe, Y)] := by simp [pre, n23]
    have hpd : pre (c, i + 3) = [(xb, Z), (xd, Z)] := by simp [pre]
    have hpb : pre (c, i + 1) = [] := by simp [pre, n1, n12, n13]
    have hpre : ∀ d : Fin n × ZMod 4, d.1 ≠ c → pre d = [] := fun d hd => by
      have : ∀ j, d ≠ (c, j) := fun j e' => hd (by rw [e'])
      simp [pre, this]
    refine ⟨s', edge (c, i + 3), h.extend hs hee hs₀ (fun _ => rfl) ?_ List.Pairwise.nil ?_
      (fun u hu => ?_) (injOn_update_pos h.pos_le h.pos_injOn (by simp [hY])) (fun u hu => ?_) ?_
      (fun d hd => nomatch hd) ?_ (fun d hd => ?_) (fun d hd => (active_fourDarts hc d).1 hd)
      (fun d hd T hT => ?_)
      (fun d hd hd₀ => absurd ((active_fourDarts hc d).2 hd) hd₀), Or.inr rfl,
      (xd, Z), (xb, Z), ?_, rfl, rfl, by linarith⟩
    · simp only [s', pre]
      rw [sum_update_coe _ (by simp [n3, n23.symm]), sum_update_coe _ (by simp [n2]),
        sum_update_coe _ rfl]
      simp [← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    · have b1 : IsBoard ((xa, Y) ::ₘ (xe, Y) ::ₘ s.pts) {xb, xd} Y (s'.pos '' A) := by
        refine h.board.addRow (by linarith) (by linarith)
          (fun x hx => Or.inl ((hop x).2 (hx.elim Or.inl fun e' => Or.inr (Or.inr (Or.inl e')))))
          (fun x => ?_) (image_erase_subset_update s.pos _) fun x hx h1 h2 => ?_
        · rw [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl ⟨(hop _).2 (Or.inr (Or.inl rfl)), hab.ne', hbe.ne⟩
            · exact Or.inl ⟨(hop _).2 (Or.inr (Or.inr (Or.inr rfl))), (by linarith : xa < xd).ne',
                hed.ne'⟩
          · rintro (⟨hx, h1, h2⟩ | ⟨hx, hno⟩)
            · rcases (hop x).1 hx with rfl | rfl | rfl | rfl
              exacts [absurd rfl h1, Or.inl rfl, absurd rfl h2, Or.inr rfl]
            · exact absurd ((hop x).2 (hx.elim Or.inl fun e' => Or.inr (Or.inr (Or.inl e')))) hno
        · rcases (hop x).1 hx with rfl | rfl | rfl | rfl
          · linarith
          · exact ⟨c, hc, by simp [s']⟩
          all_goals linarith
      refine b1.addRow (by linarith) (by linarith)
        (fun x hx => Or.inl (by simpa using hx)) (fun x => ?_) subset_rfl fun x hx h1 h2 => ?_
      · simp
        tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> linarith
    · simp only [s']
      by_cases huc : u = c
      · simp [huc, hY, hZ]
      · rw [Function.update_of_ne huc]
        linarith [h.pos_le u (Finset.mem_erase.2 ⟨huc, hu⟩)]
    · simp only [s']
      by_cases huc : u = c
      · simp [huc, hov]
      · simp [huc, h.over_eq u (Finset.mem_erase.2 ⟨huc, hu⟩)]
    · simp only [s', Multiset.card_cons, List.length_nil]
      omega
    · obtain ⟨P₁, hP₁, ep, lp⟩ := h.exists_corner (d := (c, i)) (by simp)
      obtain ⟨P₂, hP₂, eq, lq⟩ := h.exists_corner (d := (c, i + 2)) (by simp)
      have := h.card_capRows_lt (s' := s') (fun P hP => by simp [s', hP])
        (fun P hP => by
          simp only [s', Multiset.mem_cons] at hP
          rcases hP with rfl | rfl | rfl | rfl | hP
          iterate 4 exact Or.inr (show s.height < _ by simp [hY, hZ])
          exact Or.inl hP)
        (y := Y) (by linarith) ⟨(xa, Y), by simp [s'], rfl⟩ fun P hP hPy => by
          simp only [s', Multiset.mem_cons] at hP
          rcases hP with rfl | rfl | rfl | rfl | hP
          iterate 2 linarith [show (_ : ℝ) = Y from hPy]
          · exact ⟨P₁, by simp [s', hP₁], ep, by linarith⟩
          · exact ⟨P₂, by simp [s', hP₂], eq, by linarith⟩
          · linarith [h.board.le_height P hP]
      have h₀ := h.card_le_capRows
      rw [Finset.card_erase_of_mem hc] at h₀
      omega
    · exact hpre d fun e' => hd (Or.inl (e' ▸ hc))
    · have hTZ : Z < T := hT
      rcases hcases d with rfl | rfl | rfl | rfl | hdc
      · refine ⟨Y, by linarith, [(xb, Y)], ?_, ?_⟩
        · rw [hpa]; simp [start, s', hc, xa]
        · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
            Function.update_self, u0, d1, d2, List.cons_append, List.nil_append]
          refine ⟨⟨Or.inr ⟨hab.ne', rfl⟩, ?_, Or.inl ⟨by simp, by simp⟩⟩,
            _, _, _, rfl, xb - xa, by linarith, ?_⟩
          · simp [show xb ≠ s.col (c, i) from hab.ne']
          · ext <;> simp [xa]
      · refine ⟨Y, by linarith, [], ?_, ?_⟩
        · rw [hpb]; simp [start, s', hc, xb]
        · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
            Function.update_self, u1, List.nil_append]
          exact leaves_step _ _
      · refine ⟨Y, by linarith, [(xb, Y)], ?_, ?_⟩
        · rw [hpe]; simp [start, s', hc, xe]
        · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
            Function.update_self, u2, d3, d2, List.cons_append, List.nil_append]
          refine ⟨⟨Or.inr ⟨hbe.ne, rfl⟩, ?_, Or.inl ⟨by simp, by simp⟩⟩,
            _, _, _, rfl, xe - xb, by linarith, ?_⟩
          · simp [show xb ≠ s.col (c, i + 2) from hbe.ne]
          · ext <;> simp [xe]
      · refine ⟨Z, by linarith, [(xb, Y), (xb, Z)], ?_, ?_⟩
        · rw [hpd]; simp [start, s', hc, xd]
        · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
            Function.update_self, sub_self, d0, d2, List.cons_append, List.nil_append]
          refine ⟨⟨Or.inl ⟨rfl, by simp [hY, hZ]⟩, ?_, Or.inr ⟨?_, rfl⟩, ?_,
            Or.inl ⟨by simp, by simp⟩⟩, _, _, _, rfl, Z - Y, by linarith, ?_⟩
          · simp; intro e'; linarith
          · simp; intro e'; linarith
          · simp; intro e'; linarith
          · ext <;> simp
      · exact hold_self (by linarith) (by simp [start, s', hdc, hA d hdc])
          (by simp [dir, s', hdc, hA d hdc]) (hpre d hdc)
    · refine ⟨pre (edge (c, i + 3)) ++ s.path (edge (c, i + 3)), [], ?_⟩
      simp [s', hee, hpd]
  · -- the first dart goes round over the top
    have hov' : over c = decide (i = 1 ∨ i = 3) := by
      have e := decide_odd_succ (i + 3)
      rw [zmod4_add_three_add_one] at e
      rw [e]
      revert hov
      cases over c <;> cases decide (i + 3 = 1 ∨ i + 3 = 3) <;> simp
    let pre : Fin n × ZMod 4 → List (ℝ × ℝ) :=
      Function.update (Function.update (Function.update (fun _ => [])
        (c, i) [(xe, Z), (xa, Z)]) (c, i + 1) [(xb, Y)]) (c, i + 3) [(xd, Y)]
    let s' : Sketch n :=
      { height := Z
        pts := (xa, Z) ::ₘ (xe, Z) ::ₘ (xb, Y) ::ₘ (xd, Y) ::ₘ s.pts
        col := s.col
        path := fun d => pre d ++ s.path d ++ (pre (edge d)).reverse
        pos := Function.update s.pos c (xe, Y)
        top := Function.update s.top c i }
    have hpa : pre (c, i) = [(xe, Z), (xa, Z)] := by simp [pre, n1.symm, n3.symm]
    have hpb : pre (c, i + 1) = [(xb, Y)] := by simp [pre, n13]
    have hpd : pre (c, i + 3) = [(xd, Y)] := by simp [pre]
    have hpe : pre (c, i + 2) = [] := by simp [pre, n2, n12.symm, n23]
    have hpre : ∀ d : Fin n × ZMod 4, d.1 ≠ c → pre d = [] := fun d hd => by
      have : ∀ j, d ≠ (c, j) := fun j e' => hd (by rw [e'])
      simp [pre, this]
    refine ⟨s', (c, i), h.extend hs hee hs₀ (fun _ => rfl) ?_ List.Pairwise.nil ?_
      (fun u hu => ?_) (injOn_update_pos h.pos_le h.pos_injOn (by simp [hY])) (fun u hu => ?_) ?_
      (fun d hd => nomatch hd) ?_ (fun d hd => ?_) (fun d hd => (active_fourDarts hc d).1 hd)
      (fun d hd T hT => ?_)
      (fun d hd hd₀ => absurd ((active_fourDarts hc d).2 hd) hd₀), Or.inl rfl,
      (xe, Z), (xa, Z), ?_, rfl, rfl, by linarith⟩
    · simp only [s', pre]
      rw [sum_update_coe _ (by simp [n3, n13.symm]), sum_update_coe _ (by simp [n1]),
        sum_update_coe _ rfl]
      simp [← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    · have b1 : IsBoard ((xb, Y) ::ₘ (xd, Y) ::ₘ s.pts) {xa, xe} Y (s'.pos '' A) := by
        refine h.board.addRow (by linarith) (by linarith)
          (fun x hx => Or.inl ((hop x).2 (hx.elim (fun e' => Or.inr (Or.inl e'))
            fun e' => Or.inr (Or.inr (Or.inr e')))))
          (fun x => ?_) (image_erase_subset_update s.pos _) fun x hx h1 h2 => ?_
        · rw [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl ⟨(hop _).2 (Or.inl rfl), hab.ne, (by linarith : xa < xd).ne⟩
            · exact Or.inl ⟨(hop _).2 (Or.inr (Or.inr (Or.inl rfl))), hbe.ne', hed.ne⟩
          · rintro (⟨hx, h1, h2⟩ | ⟨hx, hno⟩)
            · rcases (hop x).1 hx with rfl | rfl | rfl | rfl
              exacts [Or.inl rfl, absurd rfl h1, Or.inr rfl, absurd rfl h2]
            · exact absurd ((hop x).2 (hx.elim (fun e' => Or.inr (Or.inl e'))
                fun e' => Or.inr (Or.inr (Or.inr e')))) hno
        · rcases (hop x).1 hx with rfl | rfl | rfl | rfl
          · linarith
          · linarith
          · exact ⟨c, hc, by simp [s']⟩
          · linarith
      refine b1.addRow (by linarith) (by linarith)
        (fun x hx => Or.inl (by simpa using hx)) (fun x => ?_) subset_rfl fun x hx h1 h2 => ?_
      · simp
        tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> linarith
    · simp only [s']
      by_cases huc : u = c
      · simp [huc, hY, hZ]
      · rw [Function.update_of_ne huc]
        linarith [h.pos_le u (Finset.mem_erase.2 ⟨huc, hu⟩)]
    · simp only [s']
      by_cases huc : u = c
      · simp [huc, hov']
      · simp [huc, h.over_eq u (Finset.mem_erase.2 ⟨huc, hu⟩)]
    · simp only [s', Multiset.card_cons, List.length_nil]
      omega
    · obtain ⟨P₁, hP₁, ep, lp⟩ := h.exists_corner (d := (c, i + 1)) (by simp)
      obtain ⟨P₂, hP₂, eq, lq⟩ := h.exists_corner (d := (c, i + 3)) (by simp)
      have := h.card_capRows_lt (s' := s') (fun P hP => by simp [s', hP])
        (fun P hP => by
          simp only [s', Multiset.mem_cons] at hP
          rcases hP with rfl | rfl | rfl | rfl | hP
          iterate 4 exact Or.inr (show s.height < _ by simp [hY, hZ])
          exact Or.inl hP)
        (y := Y) (by linarith) ⟨(xb, Y), by simp [s'], rfl⟩ fun P hP hPy => by
          simp only [s', Multiset.mem_cons] at hP
          rcases hP with rfl | rfl | rfl | rfl | hP
          iterate 2 linarith [show (_ : ℝ) = Y from hPy]
          · exact ⟨P₁, by simp [s', hP₁], ep, by linarith⟩
          · exact ⟨P₂, by simp [s', hP₂], eq, by linarith⟩
          · linarith [h.board.le_height P hP]
      have h₀ := h.card_le_capRows
      rw [Finset.card_erase_of_mem hc] at h₀
      omega
    · exact hpre d fun e' => hd (Or.inl (e' ▸ hc))
    · have hTZ : Z < T := hT
      rcases hcases d with rfl | rfl | rfl | rfl | hdc
      · refine ⟨Z, by linarith, [(xe, Y), (xe, Z)], ?_, ?_⟩
        · rw [hpa]; simp [start, s', hc, xa]
        · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
            Function.update_self, sub_self, d0, d2, List.cons_append, List.nil_append]
          refine ⟨⟨Or.inl ⟨rfl, by simp [hY, hZ]⟩, ?_, Or.inr ⟨?_, rfl⟩, ?_,
            Or.inl ⟨by simp, by simp⟩⟩, _, _, _, rfl, Z - Y, by linarith, ?_⟩
          · simp; intro e'; linarith
          · simp; intro e'; linarith
          · simp; intro e'; linarith
          · ext <;> simp
      · refine ⟨Y, by linarith, [(xe, Y)], ?_, ?_⟩
        · rw [hpb]; simp [start, s', hc, xb]
        · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
            Function.update_self, t1, d1, d2, List.cons_append, List.nil_append]
          refine ⟨⟨Or.inr ⟨hbe.ne', rfl⟩, ?_, Or.inl ⟨by simp, by simp⟩⟩,
            _, _, _, rfl, xe - xb, by linarith, ?_⟩
          · simp [show xe ≠ s.col (c, i + 1) from hbe.ne']
          · ext <;> simp [xb]
      · refine ⟨Y, by linarith, [], ?_, ?_⟩
        · rw [hpe]; simp [start, s', hc, xe]
        · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
            Function.update_self, t2, List.nil_append]
          exact leaves_step _ _
      · refine ⟨Y, by linarith, [(xe, Y)], ?_, ?_⟩
        · rw [hpd]; simp [start, s', hc, xd]
        · simp only [start, dir, s', hc, if_true, Finset.notMem_erase, if_false,
            Function.update_self, t3, d3, d2, List.cons_append, List.nil_append]
          refine ⟨⟨Or.inr ⟨hed.ne, rfl⟩, ?_, Or.inl ⟨by simp, by simp⟩⟩,
            _, _, _, rfl, xd - xe, by linarith, ?_⟩
          · simp [show xe ≠ s.col (c, i + 3) from hed.ne]
          · ext <;> simp [xd]
      · exact hold_self (by linarith) (by simp [start, s', hdc, hA d hdc])
          (by simp [dir, s', hdc, hA d hdc]) (hpre d hdc)
    · refine ⟨[], s.path (c, i) ++ (pre (edge (c, i))).reverse, ?_⟩
      simp [s', hpa]

end LowDimensionalTopology.Sketch
