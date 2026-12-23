/-
Movies with the points in another order.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Merge
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.GridRelabel

/-!
# Movies with their points renamed

A renaming of the points that leaves every page free of crossings gives a movie with the same
events. The rotations of the line are such renamings.

## Main definitions

* `LowDimensionalTopology.Movie.relabel`: the movie with renamed points.

## Main results

* `LowDimensionalTopology.Movie.IsDisc.relabel`
* `LowDimensionalTopology.Movie.isPage_subRight`
* `LowDimensionalTopology.Movie.GridChart.exists_rotatePoints`
-/

open Finset Function Grid Grid.Diagram

namespace LowDimensionalTopology.Movie

variable {M T : ℕ} (m : Movie M T)

/-- The movie with the point `x` renamed `e x`, where no page gets a crossing. -/
def relabel (e : Equiv.Perm (Fin M)) (he : ∀ t, IsPage fun x => e (m.mate t (e.symm x))) :
    Movie M T where
  mate t x := e (m.mate t (e.symm x))
  involutive t := (he t).involutive
  noncrossing t _ _ := (he t).between
  step t := by
    obtain ⟨e₀, e₁, e₂, e₃⟩ := events_iff (f := m.mate t) (f' := m.mate (t + 1))
      (g := fun x => e (m.mate t (e.symm x))) (g' := fun x => e (m.mate (t + 1) (e.symm x)))
      e.symm.injective (fun x => by simp) (fun x => by simp) fun y _ => e.symm.surjective y
    rcases m.step t with h | h | h | h
    exacts [.inl (e₀.2 h), .inr (.inl (e₁.2 h)), .inr (.inr (.inl (e₂.2 h))),
      .inr (.inr (.inr (e₃.2 h)))]
  exists_active x := by
    obtain ⟨t, ht⟩ := m.exists_active (e.symm x)
    exact ⟨t, fun h => ht (by simpa using congrArg e.symm h)⟩
  stop_unique x t t' a b c d := by
    simp only [ne_eq, ← e.eq_symm_apply] at a b c d
    exact m.stop_unique (e.symm x) t t' a b c d

variable {m} {e : Equiv.Perm (Fin M)} {he : ∀ t, IsPage fun x => e (m.mate t (e.symm x))}

/-- The chords are the renamed chords. -/
@[simp]
theorem relabel_mate (t : ZMod T) (x : Fin M) :
    (m.relabel e he).mate t x = e (m.mate t (e.symm x)) := rfl

/-- The changed points are the renamed ones. -/
theorem changedAt_relabel (t : ZMod T) :
    (m.relabel e he).changedAt t = (m.changedAt t).image e := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp [changedAt]

/-- The events are those of the movie. -/
theorem events_relabel (t : ZMod T) :
    ((m.relabel e he).IsBirthAt t ↔ m.IsBirthAt t) ∧
      ((m.relabel e he).IsDeathAt t ↔ m.IsDeathAt t) ∧
        ((m.relabel e he).IsSaddleAt t ↔ m.IsSaddleAt t) := by
  obtain ⟨-, e₁, e₂, e₃⟩ := events_iff (f := m.mate t) (f' := m.mate (t + 1))
    (g := (m.relabel e he).mate t) (g' := (m.relabel e he).mate (t + 1))
    e.symm.injective (fun x => by simp) (fun x => by simp) fun y _ => e.symm.surjective y
  exact ⟨e₁, e₂, e₃⟩

variable [NeZero T]

/-- The vertices of the link are the renamed ones. -/
theorem linkPts_relabel : (m.relabel e he).linkPts = m.linkPts.image e := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp

/-- The interior points are the renamed ones. -/
theorem mem_interior_relabel (x : Fin M) :
    e x ∈ (m.relabel e he).interior ↔ x ∈ m.interior := by
  simp

/-- A renamed point has the saddles of the point. -/
theorem saddleSteps_relabel (x : Fin M) :
    (m.relabel e he).saddleSteps (e x) = m.saddleSteps x := by
  ext t
  simp [(events_relabel t).2.2, changedAt_relabel]

/-- The renamed movie of a disc is a disc. -/
theorem IsDisc.relabel (hd : m.IsDisc) : (m.relabel e he).IsDisc where
  connected a b := by
    have lift : ∀ x y, Relation.EqvGen (fun a b => ∃ t, m.mate t a = b) x y →
        Relation.EqvGen (fun a b => ∃ t, (m.relabel e he).mate t a = b) (e x) (e y) := by
      intro x y h
      induction h with
      | rel x y h => obtain ⟨t, rfl⟩ := h; exact .rel _ _ ⟨t, by simp⟩
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂
    simpa using lift _ _ (hd.connected (e.symm a) (e.symm b))
  linkPts_nonempty := by
    rw [linkPts_relabel]
    exact hd.linkPts_nonempty.image e
  eulerChar_eq := by
    have hi : (m.relabel e he).interior.card = m.interior.card := by
      rw [← card_map e.toEmbedding (s := m.interior)]
      congr 1
      ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      simp
    have hb : (m.relabel e he).births = m.births := by
      ext t
      simp [births, (events_relabel t).1]
    have hs : (m.relabel e he).saddles = m.saddles := by
      ext t
      simp [saddles, (events_relabel t).2.2]
    have := hd.eulerChar_eq
    rwa [eulerChar, hi, hb, hs]

omit [NeZero T] in
/-- **A rotation of the line keeps pages.** -/
theorem isPage_subRight [NeZero M] (c : Fin M) (t : ZMod T) :
    IsPage fun x => Equiv.subRight c (m.mate t ((Equiv.subRight c).symm x)) := by
  have hval : ∀ x : Fin M, ((x + c : Fin M) : ℕ) =
      if (x : ℕ) + c < M then (x : ℕ) + c else x + c - M := fun x => by
    rw [Fin.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (not_lt.1 h), Nat.mod_eq_of_lt]
      omega
  refine (m.isPage t).comap_cyclic (φ := fun x => x + c) (U := {x | (x + c : Fin M) < c})
    (fun a b h => add_right_cancel h) (fun a b hab ha => ?_) (fun a b hab hiff => ?_)
    (fun a b ha hb => ?_) fun x => by simp
  · have := hval a
    have := hval b
    simp only [Set.mem_ofPred_eq, Fin.lt_def, Fin.le_def] at hab ha ⊢
    split_ifs at * <;> omega
  · have := hval a
    have := hval b
    simp only [Set.mem_ofPred_eq, Fin.lt_def] at hab hiff ⊢
    split_ifs at * <;> omega
  · have := hval a
    have := hval b
    simp only [Set.mem_ofPred_eq, Fin.lt_def] at ha hb ⊢
    split_ifs at * <;> omega

/-- **A grid of the rotated movie** is one cyclic permutation away. -/
theorem GridChart.exists_rotatePoints [NeZero M] {n : ℕ} [NeZero n] {G : Diagram n}
    (c : GridChart G m) (a : Fin M) :
    ∃ G' : Diagram n, G.IsCyclicPermutation G' ∧
      IsGridOf G' (m.relabel (Equiv.subRight a) (isPage_subRight a)) := by
  obtain ⟨G', hG, c', -⟩ := c.exists_rotateCols (π := Equiv.subRight a)
    (m' := m.relabel (Equiv.subRight a) (isPage_subRight a))
    (Equiv.subRight a).injective.injOn linkPts_relabel
    (fun t => or_congr (events_relabel t).1 (events_relabel t).2.1)
    (fun t _ => changedAt_relabel t) (a := a) fun p _ q _ hpq => by
      simp only [Equiv.subRight_apply, Fin.lt_def] at hpq ⊢
      have hs : ∀ x : Fin M, ((x - a : Fin M) : ℕ) =
          if (a : ℕ) ≤ x then (x : ℕ) - a else x + M - a := fun x => by
        split_ifs with h
        · exact Fin.coe_sub_iff_le.2 h
        · exact Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 (not_le.1 h)) |>.trans (by omega)
      have := hs p
      have := hs q
      split_ifs at * <;> omega
  exact ⟨G', hG, ⟨c'⟩⟩

end LowDimensionalTopology.Movie
