import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnGraph
import Canon.Lemmas.WFoam.SKTG.Plane.Criterion

/-!
# Planar Gauss diagrams are drawn from below

The crossings and the vertices of a Gauss diagram, with the places around them in their
counterclockwise order, are a graph whose edges are the pieces of the diagram. When the diagram is
planar, every flow on this graph has heights, so it is drawn from below.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.nodes`, `RefinedNotions.TrivalentIsotopy.around`: the crossings and
  vertices of a diagram and the places around them.

## Main results

* `RefinedNotions.TrivalentIsotopy.drawn_of_isDiagram`: a planar Gauss diagram is drawn from below.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG

/-- The crossings and the vertices of a diagram. -/
def nodes (d : Diagram Bool) : Multiset (ℕ ⊕ ℕ) :=
  (Multiset.range d.chords.length).map Sum.inl + (Multiset.range d.vertices.length).map Sum.inr

/-- The places around a crossing or a vertex, counterclockwise. -/
def around (d : Diagram Bool) : ℕ ⊕ ℕ → List Port
  | .inl c => List.iterate (turn d) (Sum.inl (Mark.over c, true)) 4
  | .inr v => [Sum.inr (End.leg v 0), Sum.inr (End.leg v 1), Sum.inr (End.leg v 2)]

/-- The tangle ends of a diagram. -/
def outer (d : Diagram Bool) : List Port :=
  (List.range d.ends).map fun i => Sum.inr (End.tangle i)

variable {d : Diagram Bool}

/-- The places of a diagram are those around its crossings and vertices and the tangle ends. -/
theorem ends_around (hcap : d.caps = 0) :
    ends (outer d ::ₘ (nodes d).map (around d)) = (ports d : Multiset Port) := by
  have hc : ∀ c, (around d (.inl c) : Multiset Port) =
      ([Sum.inl (Mark.over c, false), Sum.inl (Mark.over c, true),
      Sum.inl (Mark.under c, false), Sum.inl (Mark.under c, true)] : List Port) := fun c => by
    refine Multiset.coe_eq_coe.2 ?_
    cases hs : sgn d c <;> simp only [around, turn, hs, List.iterate]
    · exact (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_])).append_right [_]
    · exact (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])).trans
        ((List.Perm.swap _ _ _).cons _)
  have hb : ∀ (l : List ℕ) (f : ℕ → List Port),
      (l : Multiset ℕ).bind (fun a => (f a : Multiset Port)) = (l.flatMap f : List Port) :=
    fun l f => Multiset.coe_bind l f
  rw [ends_cons, ends, nodes, Multiset.map_add, Multiset.add_bind, Multiset.map_map,
    Multiset.map_map, Multiset.bind_map, Multiset.bind_map]
  simp only [Function.comp_def, hc]
  rw [← Multiset.coe_range, ← Multiset.coe_range, hb, hb, ports, skeletonEnds, hcap]
  simp only [List.range_zero, List.map_nil, List.append_nil, List.map_append, List.map_map,
    List.map_flatMap, ← Multiset.coe_add, add_left_comm]
  rfl

/-- The places around the points of a planar diagram are joined in pairs by its pieces. -/
theorem isPaired_of_isDiagram (h : IsDiagram d) :
    IsPaired (across d) (outer d ::ₘ (nodes d).map (around d)) := by
  obtain ⟨hd, hcap, hwen, -, -⟩ := h
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩ <;> rw [ends_around hcap] at *
  · exact Multiset.coe_nodup.2 (nodup_ports d)
  all_goals
    obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links hd hwen (Multiset.mem_coe.1 hp) <;>
      obtain ⟨h1, h2, h3⟩ := across_of_mem_links hd hwen hl <;> simp only [h1, h2]
  · exact (mem_ports_of_mem_links hd hwen hl).2
  · exact (mem_ports_of_mem_links hd hwen hl).1
  · exact h3.symm
  · exact h3

/-- Going across a piece and back leads to the same place. -/
theorem involutive_across (hd : d.Valid) (hwen : Mark.wen ∉ d.marks) :
    Function.Involutive (across d) := by
  intro p
  by_cases hp : ∃ l ∈ links d, p = l.1 ∨ p = l.2
  · obtain ⟨l, hl, rfl | rfl⟩ := hp <;> obtain ⟨h1, h2, -⟩ := across_of_mem_links hd hwen hl
    · rw [h1, h2]
    · rw [h2, h1]
  · have h1 : (links d).find? (fun l => l.1 = p) = none :=
      List.find?_eq_none.2 fun l hl e => hp ⟨l, hl, .inl (by simpa [eq_comm] using e)⟩
    have h2 : (links d).find? (fun l => l.2 = p) = none :=
      List.find?_eq_none.2 fun l hl e => hp ⟨l, hl, .inr (by simpa [eq_comm] using e)⟩
    have h3 : across d p = p := by rw [across, h1, h2]; rfl
    rw [h3, h3]

/-- The heights of a planar diagram go with the flow around every point. -/
theorem along_iterate (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    {z g : Port → ℚ} (hz : ∀ x, z (across d x) = -z x) (hg : IsHeight d z g) {p : Port}
    (hp : p ∈ ports d) (n : ℕ) : Along (across d) z g (g p) (List.iterate (turn d) p n) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    have h1 : z p = g p - g (across d p) ∧ g (turn d p) = g (across d p) := by
      obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links hd hwen hp <;>
        obtain ⟨h1, h2, -⟩ := across_of_mem_links hd hwen hl <;>
        obtain ⟨h3, h4, h5⟩ := hg l hl
      · exact ⟨by rw [h1, h3], by rw [h1, h5]⟩
      · exact ⟨by rw [h2, ← neg_sub, ← h3, ← hz, h1], by rw [h2, h4]⟩
    refine ⟨rfl, by rw [h1.1, sub_sub_cancel], ?_⟩
    rw [h1.1, sub_sub_cancel, ← h1.2]
    exact ih (turn_mem_ports hcap hp)

/-- Every flow on the pieces of a planar diagram has heights. -/
theorem hasHeights_of_isDiagram (h : IsDiagram d) :
    HasHeights (across d) (outer d ::ₘ (nodes d).map (around d)) := by
  obtain ⟨hd, hcap, hwen, hends, hpl⟩ := h
  intro z hz h0
  have hm : ∀ x, x ∈ ends (outer d ::ₘ (nodes d).map (around d)) → x ∈ ports d := fun x hx => by
    rwa [ends_around hcap, Multiset.mem_coe] at hx
  have hc : ∀ c < d.chords.length, Sum.inl c ∈ nodes d := fun c hc => by simp [nodes, hc]
  have hv : ∀ v < d.vertices.length, Sum.inr v ∈ nodes d := fun v hv => by simp [nodes, hv]
  have hmem : ∀ x ∈ nodes d, around d x ∈ outer d ::ₘ (nodes d).map (around d) := fun x hx =>
    Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hx)
  obtain ⟨g, hg⟩ := (planar_iff hd hcap hwen hends).1 hpl z
    { link := fun l hl => by rw [← hz, (across_of_mem_links hd hwen hl).1]
      crossing := fun c hc' => by
        have h1 := h0 (around d (.inl c)) (hmem _ (hc c hc'))
        cases hs : sgn d c <;> simp [around, turn, hs, List.iterate] at h1 <;> linarith
      vertex := fun v hv' => by
        have h1 := h0 (around d (.inr v)) (hmem _ (hv v hv'))
        simpa [around, add_assoc] using h1
      ends := by simpa [outer, Function.comp_def] using h0 (outer d) (by simp) }
  have key : ∀ w ∈ outer d ::ₘ (nodes d).map (around d), ∃ p ∈ w, ∃ n,
      w = List.iterate (turn d) p n := by
    intro w hw
    rcases Multiset.mem_cons.1 hw with rfl | hw
    · refine ⟨Sum.inr (End.tangle 0), ?_, d.ends, ?_⟩ <;> rcases hends with h | h <;>
        simp [outer, h, List.range_succ, List.iterate, turn]
    · obtain ⟨c | v, -, rfl⟩ := Multiset.mem_map.1 hw
      · exact ⟨_, by simp [around, List.iterate], 4, rfl⟩
      · exact ⟨Sum.inr (End.leg v 0), by simp [around], 3, rfl⟩
  refine ⟨g, fun w hw => ?_⟩
  obtain ⟨p, hp, n, hn⟩ := key w hw
  exact ⟨g p, hn ▸ along_iterate hd hcap hwen hz hg (hm p (mem_ends.2 ⟨w, hw, hp⟩)) n⟩

/-- **A planar Gauss diagram is drawn from below.** -/
theorem drawn_of_isDiagram (h : IsDiagram d) :
    Drawn (across d) (fun v M => around d v ~r M) (nodes d) (outer d) :=
  exists_drawn (involutive_across h.1 h.2.2.1) (fun _ => .refl _) (fun _ _ _ => .inl) _ _
    (isPaired_of_isDiagram h) (hasHeights_of_isDiagram h)

end RefinedNotions.TrivalentIsotopy
