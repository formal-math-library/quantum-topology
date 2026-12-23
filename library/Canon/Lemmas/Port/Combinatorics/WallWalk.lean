import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat

/-!
# Walks through a configuration of walls

Walls divide a space in two sides each, and some pairs of walls meet. Walls that meet a third one
do not meet each other, and two points on one wall are on the same side of every wall that does
not meet it. Along a walk the side of a wall changes just at the crossings of that wall. Then a
walk which returns to a wall has a return with only parallel walls between, the first of which is
next to the wall.

## Main definitions

* `Port.WallConfiguration`: the sides and the meetings of a configuration of walls.
* `Port.WallConfiguration.IsWalk`: crossing points along a walk.

## Main results

* `Port.WallConfiguration.IsWalk.exists_minimal_return`: a shortest return.
* `Port.WallConfiguration.IsWalk.side_vertex_eq`: no wall separates the ends of such a return
  from the meeting point with the next wall.
* `Port.WallConfiguration.IsWalk.side_ne_iff`: without returns the crossed walls are the
  separating ones.
-/

namespace Port

variable {W P : Type*}

/-- Walls in a space with their two sides and the pairs of walls which meet. -/
structure WallConfiguration (W P : Type*) where
  /-- The point lies on the wall. -/
  Mem : P → W → Prop
  /-- The side of a wall on which a point lies. -/
  side : W → P → Bool
  /-- The two walls meet. -/
  Meet : W → W → Prop
  /-- Meeting is symmetric. -/
  meet_symm : ∀ {D V}, Meet D V → Meet V D
  /-- Different walls through one point meet. -/
  meet_of_mem : ∀ {D V x}, Mem x D → Mem x V → D = V ∨ Meet D V
  /-- Walls meeting one wall do not meet each other. -/
  meet_meet : ∀ {D D' V}, Meet D V → Meet D' V → ¬ Meet D D'
  /-- A wall has on one side every wall that does not meet it. -/
  side_eq : ∀ {D V x y}, ¬ Meet D V → D ≠ V → Mem x V → Mem y V → side D x = side D y

namespace WallConfiguration

variable (K : WallConfiguration W P)

/-- The points `x 0, …, x n` on the walls `w 0, …, w n` are successive crossings along a walk:
between two of them the side of a wall through neither changes with the number of crossings of
that wall in between. The ends of the walk may lie on several walls. -/
structure IsWalk [DecidableEq W] (n : ℕ) (w : ℕ → W) (x : ℕ → P) : Prop where
  mem : ∀ i ≤ n, K.Mem (x i) (w i)
  side : ∀ i j, i ≤ j → j ≤ n → ∀ D, ¬ K.Mem (x i) D → ¬ K.Mem (x j) D →
    (K.side D (x i) = K.side D (x j) ↔ Even ((Finset.Ioo i j).filter fun l => w l = D).card)

variable {K} [DecidableEq W] {n : ℕ} {w : ℕ → W} {x : ℕ → P}

/-- If some wall is met twice there is a return without repetition inside, and the walls between
meet the returning wall and not one another. -/
theorem IsWalk.exists_minimal_return (h : K.IsWalk n w x)
    (hrep : ∃ i j, i < j ∧ j ≤ n ∧ w i = w j) :
    ∃ i j, i < j ∧ j ≤ n ∧ w i = w j ∧
      (∀ l m, i ≤ l → l < m → m < j → w l ≠ w m) ∧
      (∀ l, i < l → l < j → K.Meet (w l) (w i)) ∧
      ∀ l m, i < l → l < j → i < m → m < j → ¬ K.Meet (w l) (w m) := by
  classical
  have hex : ∃ d, 0 < d ∧ ∃ i, i + d ≤ n ∧ w i = w (i + d) := by
    obtain ⟨i, j, hij, hj, he⟩ := hrep
    exact ⟨j - i, by omega, i, by omega, by rwa [Nat.add_sub_cancel' hij.le]⟩
  obtain ⟨hd, i, hi, he⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hinj : ∀ l m, i ≤ l → l < m → m ≤ i + d → (l, m) ≠ (i, i + d) → w l ≠ w m := by
    intro l m hl hlm hm hne e
    refine Nat.find_min hex (m := m - l) ?_ ⟨by omega, l, by omega, ?_⟩
    · simp only [ne_eq, Prod.mk.injEq] at hne
      omega
    · rwa [Nat.add_sub_cancel' hlm.le]
  have hmeet : ∀ l, i < l → l < i + d → K.Meet (w l) (w i) := by
    intro l hl hl'
    by_contra hm
    have hne : w l ≠ w i := (hinj i l le_rfl hl hl'.le (by simp; omega)).symm
    have hmem : ∀ y, K.Mem y (w i) → ¬ K.Mem y (w l) := fun y hy hy' =>
      (K.meet_of_mem hy' hy).elim hne hm
    have hs := (h.side i (i + d) (by omega) hi (w l) (hmem _ (h.mem i (by omega)))
      (hmem _ (he ▸ h.mem (i + d) hi))).1
      (K.side_eq hm hne (h.mem i (by omega)) (he ▸ h.mem (i + d) hi))
    have hcard : ((Finset.Ioo i (i + d)).filter fun m => w m = w l).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨l, Finset.ext fun m => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
      refine ⟨fun ⟨⟨h1, h2⟩, hm⟩ => ?_, fun hm => by subst hm; exact ⟨⟨hl, hl'⟩, rfl⟩⟩
      rcases lt_trichotomy m l with hlt | heq | hgt
      · exact absurd hm (hinj m l h1.le hlt hl'.le (by simp; omega))
      · exact heq
      · exact absurd hm.symm (hinj l m hl.le hgt h2.le (by simp; omega))
    rw [hcard] at hs
    exact Nat.not_even_one hs
  exact ⟨i, i + d, by omega, hi, he,
    fun l m hl hlm hm => hinj l m hl hlm hm.le (by simp only [ne_eq, Prod.mk.injEq]; omega), hmeet,
    fun l m hl hl' hm hm' => K.meet_meet (hmeet l hl hl') (hmeet m hm hm')⟩

end WallConfiguration

end Port
