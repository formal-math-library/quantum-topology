import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Stretch

/-!
# The track of one strand in a schedule

A strand of a schedule sees only its own moves, so two schedules that move a strand alike from one
start draw it alike, whatever the other strands do.

## Main results

* `Canon.BraidSchedule.path_apply`: the positions of a strand depend only on its track.
-/

noncomputable section

namespace Canon.BraidSchedule

variable {m m' : ℕ}

/-- The times and targets of the moves of one strand. -/
def track (i : Fin m) (ms : List (BraidMove m)) : List (ℝ × ℝ × ℝ × ℝ) :=
  ms.filterMap fun mv => if mv.strand = i then some (mv.start, mv.stop, mv.target) else none

/-- The position after the given moves of one strand. -/
def follow : ℝ × ℝ → List (ℝ × ℝ × ℝ × ℝ) → ℝ → ℝ × ℝ
  | p, [], _ => p
  | p, (a, b, u) :: l, t =>
    p + Real.smoothTransition ((t - a) / (b - a)) • (u - p) + (follow u l t - u)

/-- A strand follows its track. -/
theorem path_apply : ∀ (x : Fin m → ℝ × ℝ) (ms : List (BraidMove m)) (t : ℝ) (i : Fin m),
    path x ms t i = follow (x i) (track i ms) t
  | _, [], _, _ => rfl
  | x, mv :: ms, t, i => by
    rw [path, Pi.add_apply, Pi.sub_apply, path_apply _ ms t i, during_apply]
    simp only [track, List.filterMap_cons]
    by_cases h : mv.strand = i
    · subst h
      simp [follow, after, blend]
    · simp [h, after, Ne.symm h]

lemma track_append (i : Fin m) (ms ms' : List (BraidMove m)) :
    track i (ms ++ ms') = track i ms ++ track i ms' :=
  List.filterMap_append

lemma track_flatMap {α : Type*} (i : Fin m) (l : List α) (f : α → List (BraidMove m)) :
    track i (l.flatMap f) = l.flatMap fun a => track i (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, track_append, ih]

/-- Steps of other strands leave a track alone. -/
lemma track_spread_eq_nil (i : Fin m) : ∀ (a b : ℝ) (l : List (Fin m × (ℝ × ℝ))),
    (∀ s ∈ l, s.1 ≠ i) → track i (spread a b l) = []
  | _, _, [], _ => rfl
  | a, b, (j, p) :: l, h => by
    have hj : j ≠ i := h (j, p) (List.mem_cons_self ..)
    simp only [spread, track, List.filterMap_cons, if_neg hj]
    exact track_spread_eq_nil i _ _ l fun s hs => h s (List.mem_cons_of_mem _ hs)

/-- Renumbering the strands of steps renumbers their tracks. -/
lemma track_spread_map {e : Fin m → Fin m'} (he : Function.Injective e) (i : Fin m) :
    ∀ (a b : ℝ) (l : List (Fin m × (ℝ × ℝ))),
      track (e i) (spread a b (l.map (Prod.map e id))) = track i (spread a b l)
  | _, _, [] => rfl
  | a, b, (j, p) :: l => by
    have ih := track_spread_map he i (a + (b - a) / (2 * l.length + 2)) b l
    simp only [track] at ih
    simp only [List.map_cons, Prod.map, id, spread, track, List.filterMap_cons, List.length_map,
      he.eq_iff]
    rw [ih]

end Canon.BraidSchedule
