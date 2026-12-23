import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnDiagram
import Canon.Lemmas.WFoam.ToFoamMove

/-!
# Crossings and vertices of a plane diagram that form one node

In a graph in the plane two nodes that an edge joins are made one, and an edge between neighbouring
ends of a node is taken away. So the crossings and vertices that take part in a Reidemeister move
become one node of the graph that a plane diagram forms.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.IsPlane`: a graph in the plane, given by the ends round its nodes.

## Main results

* `RefinedNotions.TrivalentIsotopy.IsPlane.merge`, `RefinedNotions.TrivalentIsotopy.IsPlane.loop`.
* `RefinedNotions.TrivalentIsotopy.IsPlane.drawn`: the graph is drawn from below.
* `RefinedNotions.TrivalentIsotopy.isPlane_kink`, `RefinedNotions.TrivalentIsotopy.isPlane_bigon`,
  `RefinedNotions.TrivalentIsotopy.isPlane_triangle`, `RefinedNotions.TrivalentIsotopy.isPlane_slide`: the
  nodes of the four moves.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG

section Graph

variable {X ν : Type*} {τ : X → X} {W : Multiset (List X)} {A B : List X} {x : X}

/-- A graph in the plane, given by the words of ends round its nodes: the ends are joined in pairs,
and every flow has heights. -/
structure IsPlane (τ : X → X) (W : Multiset (List X)) : Prop where
  isPaired : IsPaired τ W
  hasHeights : HasHeights τ W

/-- The ends round a node can be read from any of them on. -/
theorem IsPlane.isRotated (h : IsPlane τ (A ::ₘ W)) (hr : A ~r B) : IsPlane τ (B ::ₘ W) := by
  obtain ⟨n, rfl⟩ := hr
  refine ⟨h.isPaired.congr ?_, ?_⟩
  · rw [ends_cons, ends_cons, Multiset.coe_eq_coe.2 (List.rotate_perm A n)]
  · rw [List.rotate_eq_drop_append_take_mod]
    exact HasHeights.rotate (by rw [List.take_append_drop]; exact h.hasHeights)

/-- Two nodes joined by an edge become one node. -/
theorem IsPlane.merge (hτ : τ.Involutive) (h : IsPlane τ ((x :: A) ::ₘ (τ x :: B) ::ₘ W)) :
    IsPlane τ ((A ++ B) ::ₘ W) := by
  refine ⟨h.isPaired.erase hτ (x := x) ?_, h.hasHeights.merge hτ h.isPaired⟩
  simp only [ends_cons, ← Multiset.cons_coe, ← Multiset.coe_add, Multiset.cons_add,
    Multiset.add_cons, add_assoc]
  exact Multiset.cons_swap _ _ _

/-- An edge that joins two neighbouring ends of a node is taken away. -/
theorem IsPlane.loop (hτ : τ.Involutive) (h : IsPlane τ ((x :: τ x :: A) ::ₘ W)) :
    IsPlane τ (A ::ₘ W) := by
  classical
  have he : ends ((x :: τ x :: A) ::ₘ W) = x ::ₘ τ x ::ₘ ends (A ::ₘ W) := by
    simp only [ends_cons, ← Multiset.cons_coe, Multiset.cons_add]
  have hne := h.isPaired.opposite_ne x (by simp)
  have hn := h.isPaired.nodup
  rw [he, Multiset.nodup_cons, Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn
  have hx : ∀ w ∈ A ::ₘ W, x ∉ w ∧ τ x ∉ w := fun w hw =>
    ⟨fun h => hn.1.2 (mem_ends.2 ⟨w, hw, h⟩), fun h => hn.2.1 (mem_ends.2 ⟨w, hw, h⟩)⟩
  refine ⟨h.isPaired.erase hτ he, fun z hz h0 => ?_⟩
  obtain ⟨g, hg⟩ := h.hasHeights (withFlow τ z x 0) (withFlow_neg hτ hne hz) fun w hw => by
    rcases Multiset.mem_cons.1 hw with rfl | hw
    · have hA := hx A (Multiset.mem_cons_self _ _)
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, withFlow_self,
        withFlow_opposite hne, sum_withFlow hA.1 hA.2, h0 A (Multiset.mem_cons_self _ _)]
      simp
    · have hw' := hx w (Multiset.mem_cons_of_mem hw)
      rw [sum_withFlow hw'.1 hw'.2, h0 w (Multiset.mem_cons_of_mem hw)]
  refine ⟨g, fun w hw => ?_⟩
  rcases Multiset.mem_cons.1 hw with rfl | hw'
  · obtain ⟨a, -, -, -, -, ha⟩ := hg _ (Multiset.mem_cons_self _ _)
    exact ⟨_, ha.of_withFlow (hx _ hw).1 (hx _ hw).2⟩
  · obtain ⟨a, ha⟩ := hg w (Multiset.mem_cons_of_mem hw')
    exact ⟨a, ha.of_withFlow (hx w hw).1 (hx w hw).2⟩

/-- A plane graph with a further node is drawn from below. Of the rows in which the ends of this
node can be read, those with the property `C` are used. -/
theorem IsPlane.drawn (hτ : τ.Involutive) {N : ν → List X} {s : Multiset ν} {C : List X → Prop}
    (h : IsPlane τ (A ::ₘ B ::ₘ s.map N)) (hA : C A)
    (hC : ∀ x M, A ~r x :: M → C (x :: M) ∨ C (M ++ [x])) :
    Drawn τ (fun (o : Option ν) M => o.elim (C M) fun v => N v ~r M) (none ::ₘ s.map some) B := by
  have e : B ::ₘ (none ::ₘ s.map some).map (fun o : Option ν => o.elim A N) =
      A ::ₘ B ::ₘ s.map N := by
    rw [Multiset.map_cons, Multiset.map_map, Multiset.cons_swap]
    rfl
  refine exists_drawn (N := fun o : Option ν => o.elim A N) hτ ?_ ?_ _ _ (e ▸ h.isPaired)
    (e ▸ h.hasHeights)
  · rintro (_ | v)
    exacts [hA, .refl _]
  · rintro (_ | v) x M h
    exacts [hC x M h, .inl h]

end Graph

variable {d : Diagram Bool}

/-- The places around a crossing, from any of them on. -/
theorem around_isRotated {c : ℕ} {o i j : Bool} (h : ((i == j) == o) = sgn d c) :
    around d (.inl c) ~r [Sum.inl (pieceMark o c, i), Sum.inl (legMark o c, j),
      Sum.inl (pieceMark o c, !i), Sum.inl (legMark o c, !j)] := by
  have h4 : ∀ p q r s : Port, [p, q, r, s] ~r [q, r, s, p] := fun p q r s => ⟨1, rfl⟩
  have h4' : ∀ p q r s : Port, [p, q, r, s] ~r [r, s, p, q] := fun p q r s => ⟨2, rfl⟩
  have h4'' : ∀ p q r s : Port, [p, q, r, s] ~r [s, p, q, r] := fun p q r s => ⟨3, rfl⟩
  cases o <;> cases i <;> cases j <;> simp [around, List.iterate, turn, pieceMark, legMark, ← h]
  all_goals first | exact List.IsRotated.refl _ | apply h4 | apply h4' | apply h4''

theorem isPlane_of_isDiagram (h : IsDiagram d) :
    IsPlane (across d) (outer d ::ₘ (nodes d).map (around d)) :=
  ⟨isPaired_of_isDiagram h, hasHeights_of_isDiagram h⟩

theorem inl_mem_nodes {c : ℕ} (hc : c < d.chords.length) : Sum.inl c ∈ nodes d := by
  simp [nodes, hc]

theorem inr_mem_nodes {v : ℕ} (hv : v < d.vertices.length) : Sum.inr v ∈ nodes d := by
  simp [nodes, hv]

/-- A kink of a plane diagram is a node with two ends. -/
theorem isPlane_kink (h : IsDiagram d) {c : ℕ} (hc : c < d.chords.length) {o : Bool}
    (ha : across d (Sum.inl (pieceMark o c, true)) = Sum.inl (legMark o c, false)) :
    ∃ s, nodes d = Sum.inl c ::ₘ s ∧ IsPlane (across d)
      ([Sum.inl (pieceMark o c, false), Sum.inl (legMark o c, true)] ::ₘ outer d ::ₘ
        s.map (around d)) := by
  have hτ := involutive_across h.1 h.2.2.1
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (inl_mem_nodes hc)
  have h1 := isPlane_of_isDiagram h
  rw [hs, Multiset.map_cons, Multiset.cons_swap] at h1
  refine ⟨s, hs, ?_⟩
  by_cases ho : sgn d c = !o
  · have h2 := h1.isRotated (around_isRotated (o := o) (i := true) (j := false) (by simp [ho]))
    rw [← ha] at h2
    exact h2.loop hτ
  · have h2 := h1.isRotated (around_isRotated (o := o) (i := true) (j := true)
      (by cases o <;> simpa using ho))
    have h3 := h2.isRotated (B := [Sum.inl (legMark o c, false), Sum.inl (pieceMark o c, true),
      Sum.inl (legMark o c, true), Sum.inl (pieceMark o c, false)]) ⟨3, rfl⟩
    rw [← ha] at h3
    nth_rw 2 [← hτ (Sum.inl (pieceMark o c, true))] at h3
    exact (h3.loop hτ).isRotated ⟨1, rfl⟩

/-- Two crossings of a plane diagram that cancel are a node with four ends. -/
theorem isPlane_bigon (h : IsDiagram d) {a b : ℕ} (ha : a < d.chords.length)
    (hb : b < d.chords.length) {o i j : Bool} (hsa : ((i == j) == o) = sgn d a)
    (hsb : ((i == j) != o) = sgn d b)
    (h1 : across d (Sum.inl (pieceMark o a, !i)) = Sum.inl (pieceMark o b, i))
    (h2 : across d (Sum.inl (legMark o a, !j)) = Sum.inl (legMark o b, j)) :
    ∃ s, nodes d = Sum.inl a ::ₘ Sum.inl b ::ₘ s ∧ IsPlane (across d)
      ([Sum.inl (pieceMark o a, i), Sum.inl (legMark o a, j), Sum.inl (legMark o b, !j),
        Sum.inl (pieceMark o b, !i)] ::ₘ outer d ::ₘ s.map (around d)) := by
  have hτ := involutive_across h.1 h.2.2.1
  have hab : a ≠ b := by
    rintro rfl
    rw [← hsa] at hsb
    revert hsb
    cases i <;> cases j <;> cases o <;> decide
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (inl_mem_nodes ha)
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem (s := s) (a := Sum.inl b)
    ((Multiset.mem_cons.1 (hs ▸ inl_mem_nodes hb)).resolve_left (by simpa using hab.symm))
  refine ⟨s, hs, ?_⟩
  have h3 := isPlane_of_isDiagram h
  rw [hs, Multiset.map_cons, Multiset.map_cons, Multiset.cons_swap] at h3
  have h4 := h3.isRotated ((around_isRotated (o := o) (i := !i) (j := !j)
    (by rw [← hsa]; cases i <;> cases j <;> rfl)))
  rw [Multiset.cons_swap (outer d), Multiset.cons_swap] at h4
  have h5 := h4.isRotated ((around_isRotated (o := o) (i := i) (j := !j)
    (by rw [← hsb]; cases i <;> cases j <;> cases o <;> rfl)))
  rw [Multiset.cons_swap, ← h1] at h5
  have h6 := h5.merge hτ
  simp only [Bool.not_not] at h6
  have h7 := h6.isRotated (B := [Sum.inl (legMark o b, j), Sum.inl (legMark o a, !j),
    Sum.inl (pieceMark o a, i), Sum.inl (legMark o a, j), Sum.inl (legMark o b, !j),
    Sum.inl (pieceMark o b, !i)]) ⟨5, rfl⟩
  rw [← h2] at h7
  nth_rw 2 [← hτ (Sum.inl (legMark o a, !j))] at h7
  exact h7.loop hτ

/-- Three crossings of a plane diagram that form a triangle are a node with six ends. -/
theorem isPlane_triangle (h : IsDiagram d) {a b c : ℕ} (ha : a < d.chords.length)
    (hb : b < d.chords.length) (hc : c < d.chords.length) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {o i j k : Bool} (hsa : ((i == j) == o) = sgn d a) (hsb : ((i == k) == o) = sgn d b)
    (hsc : ((j == k) == o) = sgn d c)
    (h1 : across d (Sum.inl (pieceMark o a, !i)) = Sum.inl (pieceMark o b, i))
    (h2 : across d (Sum.inl (legMark o a, !j)) = Sum.inl (pieceMark o c, j))
    (h3 : across d (Sum.inl (legMark o b, !k)) = Sum.inl (legMark o c, k)) :
    ∃ s, nodes d = Sum.inl a ::ₘ Sum.inl b ::ₘ Sum.inl c ::ₘ s ∧ IsPlane (across d)
      ([Sum.inl (pieceMark o a, i), Sum.inl (legMark o a, j), Sum.inl (legMark o b, k),
        Sum.inl (pieceMark o b, !i), Sum.inl (pieceMark o c, !j), Sum.inl (legMark o c, !k)] ::ₘ
          outer d ::ₘ s.map (around d)) := by
  have hτ := involutive_across h.1 h.2.2.1
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (inl_mem_nodes ha)
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem (s := s) (a := Sum.inl b)
    ((Multiset.mem_cons.1 (hs ▸ inl_mem_nodes hb)).resolve_left (by simpa using hab.symm))
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem (s := s) (a := Sum.inl c)
    ((Multiset.mem_cons.1 ((Multiset.mem_cons.1 (hs ▸ inl_mem_nodes hc)).resolve_left
      (by simpa using hac.symm))).resolve_left (by simpa using hbc.symm))
  refine ⟨s, hs, ?_⟩
  have h4 := isPlane_of_isDiagram h
  rw [hs, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.cons_swap] at h4
  have h5 := h4.isRotated (around_isRotated (o := o) (i := !i) (j := !j)
    (by rw [← hsa]; cases i <;> cases j <;> rfl))
  rw [Multiset.cons_swap (outer d), Multiset.cons_swap] at h5
  have h6 := h5.isRotated (around_isRotated hsb)
  rw [Multiset.cons_swap, ← h1] at h6
  have h7 := h6.merge hτ
  rw [Multiset.cons_swap (outer d), Multiset.cons_swap] at h7
  have h8 := h7.isRotated (around_isRotated hsc)
  rw [Multiset.cons_swap, ← h2] at h8
  have h9 := h8.merge hτ
  simp only [Bool.not_not] at h9
  have h10 := h9.isRotated (B := [Sum.inl (legMark o b, !k), Sum.inl (legMark o c, k),
    Sum.inl (pieceMark o c, !j), Sum.inl (legMark o c, !k), Sum.inl (pieceMark o a, i),
    Sum.inl (legMark o a, j), Sum.inl (legMark o b, k), Sum.inl (pieceMark o b, !i)]) ⟨4, rfl⟩
  rw [← h3] at h10
  exact (h10.loop hτ).isRotated ⟨2, rfl⟩

/-- A vertex of a plane diagram with the next crossing on its leg `0` is a node with five ends. -/
theorem isPlane_slide (h : IsDiagram d) {v c : ℕ} (hv : v < d.vertices.length)
    (hc : c < d.chords.length) {o i j : Bool} (hs : ((i == j) == o) = sgn d c)
    (h0 : across d (Sum.inl (legMark o c, !j)) = Sum.inr (End.leg v 0)) :
    ∃ s, nodes d = Sum.inl c ::ₘ Sum.inr v ::ₘ s ∧ IsPlane (across d)
      ([Sum.inl (pieceMark o c, i), Sum.inl (legMark o c, j), Sum.inl (pieceMark o c, !i),
        Sum.inr (End.leg v 1), Sum.inr (End.leg v 2)] ::ₘ outer d ::ₘ s.map (around d)) := by
  have hτ := involutive_across h.1 h.2.2.1
  obtain ⟨s, hs'⟩ := Multiset.exists_cons_of_mem (inl_mem_nodes hc)
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem (s := s) (a := Sum.inr v)
    ((Multiset.mem_cons.1 (hs' ▸ inr_mem_nodes hv)).resolve_left (by simp))
  refine ⟨s, hs', ?_⟩
  have h1 := isPlane_of_isDiagram h
  rw [hs', Multiset.map_cons, Multiset.map_cons, Multiset.cons_swap] at h1
  have h2 := (h1.isRotated (around_isRotated hs)).isRotated (B := [Sum.inl (legMark o c, !j),
    Sum.inl (pieceMark o c, i), Sum.inl (legMark o c, j), Sum.inl (pieceMark o c, !i)]) ⟨3, rfl⟩
  have h3 : around d (.inr v) = Sum.inr (End.leg v 0) ::
    [Sum.inr (End.leg v 1), Sum.inr (End.leg v 2)] := rfl
  rw [h3, Multiset.cons_swap (outer d), ← h0] at h2
  exact h2.merge hτ

end RefinedNotions.TrivalentIsotopy
