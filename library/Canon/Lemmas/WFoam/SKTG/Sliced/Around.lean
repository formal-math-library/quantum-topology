import Canon.Lemmas.WFoam.SKTG.Plane.Pieces
import Canon.Lemmas.WFoam.SKTG.Sliced.Flat

/-!
# The graph of a plane diagram

The crossings and the vertices of a Gauss diagram are the vertices of a graph, which is planar when
the Gauss diagram is that of a plane diagram.

## Main definitions

* `WFoamB.SKTG.Sliced.around`: the places around the crossings and the vertices.

## Main results

* `WFoamB.SKTG.IsDiagram.flat`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

namespace Sliced

/-- The places around the crossing `c` of sign `s`, counterclockwise. -/
def aroundCrossing (s : Bool) (c : ℕ) : List Port :=
  [.inl (pieceMark s c, true), .inl (pieceMark (!s) c, true), .inl (pieceMark s c, false),
    .inl (pieceMark (!s) c, false)]

/-- The legs around the vertex `v`, counterclockwise. -/
def aroundVertex (v : ℕ) : List Port :=
  [.inr (.leg v 0), .inr (.leg v 1), .inr (.leg v 2)]

/-- The places around the crossings and around the vertices. -/
def around (d : Diagram Bool) : List (List Port) :=
  (List.range d.chords.length).map (fun c => aroundCrossing (sgn d c) c) ++
    (List.range d.vertices.length).map aroundVertex

/-- The ends of the tangle. -/
def tangleEnds (d : Diagram Bool) : List Port :=
  (List.range d.ends).map fun i => .inr (.tangle i)

end Sliced

open Sliced

variable {d : Diagram Bool}

theorem IsPlain.places_perm (h : IsPlain d) :
    (tangleEnds d ++ (around d).flatten).Perm (ports d) := by
  have h₁ : ∀ s c, (aroundCrossing s c).Perm [.inl (.over c, false), .inl (.over c, true),
      .inl (.under c, false), .inl (.under c, true)] := fun s c => by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun p => ?_
    · cases s <;> simp [aroundCrossing, pieceMark, over_ne, (over_ne _ _).symm]
    · simp [over_ne]
    · cases s <;> simp [aroundCrossing, pieceMark] <;> tauto
  have h₂ : ((List.range d.chords.length).map fun c => aroundCrossing (sgn d c) c).flatten.Perm
      ((List.range d.chords.length).flatMap fun c => [.inl (.over c, false), .inl (.over c, true),
        .inl (.under c, false), .inl (.under c, true)]) := by
    rw [← List.flatMap_def]
    exact List.Perm.flatMap_left _ fun c _ => h₁ _ c
  have h₃ : ports d = ((List.range d.chords.length).flatMap fun c => [.inl (.over c, false),
      .inl (.over c, true), .inl (.under c, false), .inl (.under c, true)]) ++ (tangleEnds d ++
        ((List.range d.vertices.length).map aroundVertex).flatten) := by
    simp [ports, skeletonEnds, h.caps, tangleEnds, List.flatMap_def, Function.comp_def]
    rfl
  rw [h₃, around, List.flatten_append]
  exact (List.perm_append_comm_assoc ..).trans (h₂.append_right _)

/-- The other end of a piece. -/
theorem IsPlain.across_mem (h : IsPlain d) {p : Port} (hp : p ∈ ports d) :
    across d p ∈ ports d ∧ across d (across d p) = p ∧ across d p ≠ p := by
  obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links h.valid h.wen hp <;>
    obtain ⟨h₁, h₂, h₃⟩ := across_of_mem_links h.valid h.wen hl <;>
    obtain ⟨h₄, h₅⟩ := mem_ports_of_mem_links h.valid h.wen hl
  · exact ⟨h₁ ▸ h₅, h₁.symm ▸ h₂, h₁ ▸ h₃.symm⟩
  · exact ⟨h₂ ▸ h₄, h₂.symm ▸ h₁, h₂ ▸ h₃⟩

/-- **The graph of a plane diagram is planar.** -/
theorem IsDiagram.flat (h : IsDiagram d) : Flat (across d) (tangleEnds d :: around d) := by
  intro z h₁ h₂
  have hp := h.isPlain
  have hm : ∀ p ∈ ports d, ∃ w ∈ tangleEnds d :: around d, p ∈ w := fun p hp' => by
    simpa using hp.places_perm.symm.subset hp'
  have hz : IsFlow d z := by
    refine ⟨fun l hl => ?_, fun c hc => ?_, fun v hv => ?_, ?_⟩
    · obtain ⟨w, hw, hl'⟩ := hm _ (mem_ports_of_mem_links hp.valid hp.wen hl).1
      rw [← h₁ w hw _ hl', (across_of_mem_links hp.valid hp.wen hl).1]
    · have := h₂ (aroundCrossing (sgn d c) c) (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_range.2 hc))))
      cases hs : sgn d c <;> simp [aroundCrossing, pieceMark, hs] at this <;> linarith
    · have := h₂ (aroundVertex v) (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_range.2 hv))))
      simp [aroundVertex] at this
      linarith
    · simpa [tangleEnds, Function.comp_def] using h₂ _ List.mem_cons_self
  obtain ⟨g, hg⟩ := (planar_iff hp.valid hp.caps hp.wen hp.ends).1 h.2.2.2.2 z hz
  have hg' : ∀ p ∈ ports d, g (across d p) = g p - z p ∧ g (turn d p) = g p - z p := fun p hp' => by
    obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links hp.valid hp.wen hp' <;>
      obtain ⟨h₃, h₄, -⟩ := across_of_mem_links hp.valid hp.wen hl <;>
      obtain ⟨h₅, h₆, h₇⟩ := hg l hl
    · rw [h₃, h₇, h₅]
      simp
    · rw [h₄, h₆, hz.link l hl, h₅]
      simp
  have hw' : ∀ w ∈ tangleEnds d :: around d, ∀ p ∈ w, p ∈ ports d := fun w hw p hpw =>
    hp.places_perm.subset (by
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [List.mem_append_left _ hpw, List.mem_append_right _ (List.mem_flatten_of_mem hw hpw)])
  refine ⟨g, fun w hw p hpw => (hg' p (hw' w hw p hpw)).1, fun w hw => ?_⟩
  have h₃ := fun p hpw => (hg' p (hw' w hw p hpw)).2
  rw [around, List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | hw | hw
  · rcases hp.ends with he | he <;>
      simp [tangleEnds, he, turn, Falls, List.range_succ] at h₃ ⊢ <;> grind
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw
    cases hs : sgn d c <;> simp [aroundCrossing, pieceMark, hs, turn, Falls] at h₃ ⊢ <;> grind
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
    simp [aroundVertex, turn, Falls] at h₃ ⊢
    grind

end WFoamB.SKTG
