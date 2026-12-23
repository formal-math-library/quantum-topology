import Canon.Lemmas.WFoam.SKTG.Plane.Pieces
import Canon.Lemmas.WFoam.ToFoamMove

/-!
# Values along a diagram whose words are replaced

A word is put in place of every mark of a diagram, and marks are put next to its ends. Values that
follow the new diagram are values that follow the old one, with values at the new marks in between.

## Main definitions

* `WFoamB.SKTG.Wears`: the values on the new diagram belong to those on the old one.

## Main results

* `WFoamB.SKTG.Wears.follows_iff`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α : Type*} {ι : α → α} {F F' : Mark → Bool → α} {E E' : End → α} {u v u' v' : α}
  {W : Mark → List Mark} {g : End → List Mark} {w : List Mark} {e : Diagram Bool}

theorem Runs.eq_right (h : Runs ι F u w v) (h' : Runs ι F u w v') : v = v' := by
  induction w generalizing u with
  | nil => exact h.trans h'.symm
  | cons y t ih => exact ih h.2 h'.2

theorem Runs.eq_of_ne_nil (hι : Involutive ι) (hw : w ≠ []) (h : Runs ι F u w v)
    (h' : Runs ι F u' w v') : u = u' ∧ v = v' := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x t => exact ⟨hι.injective (h.1.symm.trans h'.1), h.2.eq_right h'.2⟩

/-- Values run along a word in which words are put in place of the marks. -/
theorem runs_flatMap (hι : Involutive ι) (h : ∀ x ∈ w, W x ≠ [] ∧
    Runs ι F' (ι (F x false)) (W x) (ι (F x true))) : Runs ι F' u (w.flatMap W) v ↔
      Runs ι F u w v := by
  induction w generalizing u with
  | nil => rfl
  | cons x t ih =>
    have ih := fun u => ih (u := u) fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨hn, hx⟩ := h x List.mem_cons_self
    rw [List.flatMap_cons, runs_append hι]
    simp only [ih]
    constructor
    · rintro ⟨m, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := h1.eq_of_ne_nil hι hn hx
      exact ⟨(hι _).symm, by rwa [hι] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, by rwa [h1, hι] at hx, by rwa [hι]⟩

/-- The values `F'`, `E'` on the diagram in which the words `W x` are put in place of the marks `x`
and the marks `g ε` next to the ends `ε` belong to the values `F`, `E` on the diagram `e` before. -/
structure Wears (ι : α → α) (F : Mark → Bool → α) (E : End → α)
    (F' : Mark → Bool → α) (E' : End → α)
    (W : Mark → List Mark) (g : End → List Mark) (e : Diagram Bool) : Prop where
  mark : ∀ x ∈ e.marks, W x ≠ [] ∧ Runs ι F' (ι (F x false)) (W x) (ι (F x true))
  start : ∀ ε ∈ e.starts, Runs ι F' (E' ε) (g ε) (ι (E ε))
  stop : ∀ ε ∈ e.stops, Runs ι (fun x i => F' x !i) (E' ε) (g ε) (ι (E ε))

/-- An edge starts at the end `ε`. -/
def away (d : Diagram Bool) (ε : End) : Bool :=
  (d.strandFrom ε).isSome

theorem away_of_mem (h : e.HasSkeleton) {ε : End} :
    (ε ∈ e.starts → away e ε = true) ∧ (ε ∈ e.stops → away e ε = false) :=
  ⟨strandFrom_isSome_iff.2, fun hε => Bool.eq_false_iff.2 fun h' =>
    HasSkeleton.not_mem_stops h (strandFrom_isSome_iff.1 h') hε⟩

/-- The value at the mark next to an end. -/
theorem Follows.nextTo (hι : Involutive ι) (h : Follows ι F E E e) (he : e.HasSkeleton) {x : Mark}
    {ε : End} (hx : NextTo x ε e) : F x (!away e ε) = ι (E ε) := by
  obtain ⟨s, hs, ⟨rfl, hw⟩ | ⟨rfl, hw⟩⟩ := hx
  · rw [(away_of_mem he).1 (List.mem_map_of_mem hs)]
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hw
    have := h.1 s hs
    rw [ht] at this
    exact this.1
  · rw [(away_of_mem he).2 (List.mem_map_of_mem hs)]
    obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 hw
    have := h.1 s hs
    rw [ht, runs_append hι] at this
    obtain ⟨m, -, -, hm⟩ := this
    exact ((congrArg ι hm).trans (hι _)).symm

theorem wears_of_ends (he : e.HasSkeleton)
    (hW : ∀ x ∈ e.marks, W x ≠ [] ∧ Runs ι F' (ι (F x false)) (W x) (ι (F x true)))
    (hg : ∀ ε, g ε = [] ∧ E' ε = E ε ∨
      ∃ m, g ε = [m] ∧ F' m (!away e ε) = ι (E' ε) ∧ F' m (away e ε) = E ε) :
    Wears ι F E F' E' W g e := by
  refine ⟨hW, fun ε hε => ?_, fun ε hε => ?_⟩ <;> rcases hg ε with ⟨h1, h2⟩ | ⟨m, h1, h2, h3⟩ <;>
    rw [h1]
  · exact congrArg ι h2.symm
  · rw [(away_of_mem he).1 hε] at h2 h3
    exact ⟨h2, congrArg ι h3.symm⟩
  · exact congrArg ι h2.symm
  · rw [(away_of_mem he).2 hε] at h2 h3
    exact ⟨h2, congrArg ι h3.symm⟩

theorem Wears.follows_iff (hι : Involutive ι) (h : Wears ι F E F' E' W g e) (cs : List Bool) :
    Follows ι F' E' E' (e.dress W g cs) ↔ Follows ι F E E e := by
  refine and_congr ?_ ?_
  · rw [strands_dress, List.forall_mem_map]
    refine forall₂_congr fun s hs => ?_
    have h0 := h.start s.1 (List.mem_map_of_mem hs)
    have h1 := h.stop s.2.2 (List.mem_map_of_mem hs)
    have h1' := (runs_reverse hι).2 h1
    rw [runs_append hι]
    simp only [runs_append hι, runs_flatMap hι
      fun x hx => h.mark x (mem_marks.2 (Or.inl ⟨s, hs, hx⟩))]
    constructor
    · rintro ⟨m, ⟨m', h2, h3⟩, h4⟩
      obtain rfl := h2.eq_right h0
      obtain rfl := hι.injective (((runs_reverse hι).1 h4).eq_right h1)
      rwa [hι] at h3
    · exact fun h2 => ⟨_, ⟨_, h0, by rwa [hι]⟩, h1'⟩
  · show (∀ w ∈ e.loops.map fun w => w.flatMap W, _) ↔ _
    rw [List.forall_mem_map]
    exact forall₂_congr fun w hw => exists_congr fun u =>
      runs_flatMap hι fun x hx => h.mark x (mem_marks.2 (Or.inr ⟨w, hw, hx⟩))

end WFoamB.SKTG
