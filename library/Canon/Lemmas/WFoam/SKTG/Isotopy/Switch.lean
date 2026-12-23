import Canon.Lemmas.WFoam.SKTG.Isotopy.Reverse
import Canon.Lemmas.WFoam.SKTG.Plane.Rules

/-!
# The orientation switches respect isotopy

A plane diagram with some of its edges and closed components reversed is a plane diagram, drawn in
the same way. So the orientation switches of an edge and of a closed component act on plane diagrams
up to isotopy.

## Main results

* `WFoamB.SKTG.IsDiagram.switch`, `WFoamB.SKTG.IsDiagram.switchLoop`.
* `WFoamB.SKTG.Isotopic.switch`, `WFoamB.SKTG.Isotopic.switchLoop`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α : End → Bool} {β : ℕ → Bool} {B : Mark → Bool} {d e : Diagram Bool}

namespace Reverses

/-- A valid diagram with some pieces reversed is valid. -/
theorem valid (h : Reverses α β B d e) (hd : d.Valid) : e.Valid := by
  refine ⟨?_, ?_⟩
  · have h1 : e.strandEnds.Perm d.strandEnds := by
      unfold strandEnds
      rw [h.strands, List.flatMap_map]
      refine List.Perm.flatMap_left _ fun t _ => ?_
      cases α t.1
      · exact List.Perm.refl _
      · exact List.Perm.swap _ _ _
    have h2 : e.skeletonEnds = d.skeletonEnds := by
      unfold skeletonEnds
      rw [h.ends, h.vertices, h.caps]
    exact h2 ▸ h1.trans hd.1
  · rw [h.chords]
    refine (List.Perm.filter _ ?_).trans hd.2
    unfold marks words
    rw [h.strands, h.loops, List.flatten_append, List.flatten_append, List.map_map]
    refine List.Perm.append ?_ ?_
    · refine List.Perm.flatten_congr ?_
      refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun t _ => ?_))
      simp only [Function.comp_apply]
      cases α t.1
      · exact List.Perm.refl _
      · exact List.reverse_perm _
    · generalize d.loops = L
      clear h
      induction L generalizing β with
      | nil => exact List.Perm.refl _
      | cons w L ih =>
        rw [List.mapIdx_cons, List.flatten_cons, List.flatten_cons]
        refine List.Perm.append ?_ (ih (β := fun k => β (k + 1)))
        cases β 0
        · exact List.Perm.refl _
        · exact List.reverse_perm _

/-- Values at the places of a diagram, with the two sides of the passages on reversed pieces
exchanged. -/
theorem follows_iff (h : Reverses α β B d e) {γ : Type*} {ι : γ → γ} (hι : Involutive ι)
    {F : Mark → Bool → γ} {E : End → γ} :
    Follows ι F E E e ↔ Follows ι (fun x i => F x (B x != i)) E E d := by
  have hF : ∀ {b : Bool} {w : List Mark} {u v : γ}, (∀ x ∈ w, B x = b) →
      (Runs ι (fun x i => F x (B x != i)) u w v ↔ Runs ι (fun x i => F x (b != i)) u w v) :=
    fun {b w u v} hb => runs_congr fun x hx => by rw [hb x hx]
  refine and_congr ?_ ?_
  · rw [h.strands]
    simp only [List.forall_mem_map]
    refine forall₂_congr fun t ht => ?_
    rw [hF (h.onStrand t ht).2]
    cases α t.1
    · simp
    · simpa [revStrand] using runs_reverse hι
  · have key : ∀ k (hk : k < d.loops.length),
        (∃ u, Runs ι F u (if β k then d.loops[k].reverse else d.loops[k]) (ι u)) ↔
          ∃ u, Runs ι (fun x i => F x (B x != i)) u d.loops[k] (ι u) := by
      intro k hk
      simp only [hF (h.onLoop k _ (List.getElem?_eq_getElem hk))]
      cases β k
      · simp
      · simp only [if_true, runs_reverse hι, Bool.true_bne]
        exact ⟨fun ⟨u, hu⟩ => ⟨ι u, by rwa [hι]⟩, fun ⟨u, hu⟩ => ⟨ι u, by rwa [hι]⟩⟩
    rw [h.loops]
    constructor
    · intro hw w hwd
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwd
      exact (key k hk).1 (hw _ (List.mem_mapIdx.2 ⟨k, hk, rfl⟩))
    · intro hw w hwe
      obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hwe
      exact (key k hk).2 (hw _ (List.getElem_mem hk))

/-- A plane diagram with some edges and closed components reversed is a plane diagram. -/
theorem isDiagram (h : Reverses α β B d e) (hd : IsDiagram d) : IsDiagram e := by
  have hv := h.valid hd.1
  have hw : Mark.wen ∉ e.marks := by
    intro hw
    obtain ⟨w, hw, hx⟩ := List.mem_flatten.1 hw
    obtain ⟨u, hu, b, -, rfl⟩ := h.exists_of_mem_words hw
    refine hd.2.2.1 (mem_marks_of_mem_words hu ?_)
    cases b
    · exact hx
    · exact List.mem_reverse.1 hx
  have hends : e.ends = 1 ∨ e.ends = 2 := h.ends ▸ hd.2.2.2.1
  have hcaps : e.caps = 0 := h.caps.trans hd.2.1
  refine ⟨hv, hcaps, hw, hends, ?_⟩
  rw [planar_iff_exists_isLift hv hcaps hw hends]
  intro F E hF
  have hcross : ∀ c < d.chords.length, F (Mark.over c) (B (Mark.over c) != false) +
      F (Mark.over c) (B (Mark.over c) != true) + F (Mark.under c) (B (Mark.under c) != false) +
      F (Mark.under c) (B (Mark.under c) != true) = 0 := fun c hc => by
    have h1 : F (Mark.over c) false + F (Mark.over c) true + F (Mark.under c) false +
      F (Mark.under c) true = 0 := hF.crossing c (h.chords.symm ▸ hc)
    cases B (Mark.over c) <;> cases B (Mark.under c) <;> simp <;> linarith
  obtain ⟨F', E', h'⟩ := (planar_iff_exists_isLift hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1).1 hd.2.2.2.2
    (fun x i => F x (B x != i)) E ⟨(h.follows_iff neg_involutive).1 hF.follows, hcross,
      fun v hv => hF.vertex v (h.vertices.symm ▸ hv)⟩
  have hBB : ∀ {γ : Type} (G : Mark → Bool → γ), (fun x i => G x (B x != (B x != i))) = G :=
    fun G => by
      funext x i
      simp
  refine ⟨fun x i => F' x (B x != i), E', ⟨(h.follows_iff Prod.swap_swap).2 ?_, fun c hc i => ?_,
    fun v hv => h'.vertex v (h.vertices ▸ hv)⟩, fun c hc i => ?_,
    fun v hv => h'.leg v (h.vertices ▸ hv), fun i hi => h'.tangle i (h.ends ▸ hi),
    fun h2 => h'.ends (h.ends ▸ h2)⟩
  · rw [hBB]
    exact h'.follows
  · have h1 := h'.crossing c (h.chords ▸ hc)
    rw [h.sgn_eq c (h.chords ▸ hc)]
    have h2 := (h1 (B (Mark.over c) != i)).1
    have h3 := (h1 (B (Mark.under c) != i)).2
    revert h2 h3
    cases B (Mark.over c) <;> cases B (Mark.under c) <;> cases sgn d c <;> cases i <;>
      exact fun h2 h3 => ⟨h2, h3⟩
  · have h1 := h'.mark c (h.chords ▸ hc)
    have h2 := (h1 (B (Mark.over c) != i)).1
    have h3 := (h1 (B (Mark.under c) != i)).2
    revert h2 h3
    cases B (Mark.over c) <;> cases B (Mark.under c) <;> cases i <;> exact fun h2 h3 => ⟨h2, h3⟩

end Reverses

/-- The orientation switch of an edge of a plane diagram gives a plane diagram. -/
theorem IsDiagram.switch (hd : IsDiagram d) (ε : End) : IsDiagram (switch ε d) := by
  cases hε : d.strandAt ε with
  | none =>
    unfold SKTG.switch switchWith
    rwa [hε]
  | some s => exact (reverses_switch hd hε).isDiagram hd

/-- The orientation switch of a closed component of a plane diagram gives a plane diagram. -/
theorem IsDiagram.switchLoop (hd : IsDiagram d) (k : ℕ) : IsDiagram (switchLoop not k d) := by
  cases hk : d.loops[k]? with
  | none =>
    unfold SKTG.switchLoop
    rwa [hk]
  | some w => exact (reverses_switchLoop hd hk).isDiagram hd

/-- **The orientation switch of an edge respects isotopy.** -/
theorem Isotopic.switch {d' : Diagram Bool} (h : Isotopic d d') (ε : End) :
    Isotopic (switch ε d) (SKTG.switch ε d') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.switch ε (h.1.switch ε) (h.2.1.switch ε))
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

/-- **The orientation switch of a closed component respects isotopy.** -/
theorem Isotopic.switchLoop {d' : Diagram Bool} (h : Isotopic d d') (k : ℕ) :
    Isotopic (switchLoop not k d) (SKTG.switchLoop not k d') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.switchLoop k (h.1.switchLoop k) (h.2.1.switchLoop k))
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

end WFoamB.SKTG
