/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve.CutPoints

/-!
# Two cut closed curves which start alike run alike

Uniqueness of the normal position of a multicurve with given numbers of points on the edges
(Bonahon–Wong, *Quantum traces*, Proposition 29).  In a triangle, the arc of a normal multicurve
which starts at the point of a given rank on a given side ends on a side, and at a rank, which
the numbers of points on the three sides determine (`Surface.IsForcedPair`).  So two cut closed
curves, in two subsets with the same numbers of points on the sides, whose first pieces start on
the same side of the same face at points of the same rank, run through the same faces and sides
at points of the same ranks: they are tracked piece by piece.

## Main statements

* `Surface.IsForcedPair.unique`: the forced pairing is a function.
* `Surface.IdealTriangulation.IsCutStructure.track_succ`: one step of the tracking.
* `Surface.IdealTriangulation.IsCutStructure.track`: two cut closed curves which start at the
  same rank have the same number of pieces, the same faces, sides and ranks.
-/

open Set

namespace Surface

/-- The forced pairing is a function: the side and the rank of the second end are determined by
the numbers of end points, the side and the rank of the first end. -/
theorem IsForcedPair.unique {N : Fin 3 → ℕ} {k l l' : Fin 3} {r r' r'' : ℕ}
    (h : IsForcedPair N k r l r') (h' : IsForcedPair N k r l' r'') : l = l' ∧ r' = r'' := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> rcases h' with ⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩
  · exact ⟨rfl, by omega⟩
  · omega
  · omega
  · exact ⟨rfl, by omega⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}


variable {C C' : Set S} {γ δ : ℝ → S} {m m' : ℕ} {t t' : ℤ → ℝ}
  {f f' : ℤ → F} {a b a' b' : ℤ → Fin 3} {y y' : ℤ → ℝ → Fin 3 → ℝ}

/-- One step of the tracking: two cut curves whose pieces `j` lie in the same face and start on
the same side at points of the same rank end on the same side at points of the same rank, and
their pieces `j + 1` lie in the same face and start on the same side at points of the same
rank. -/
theorem IsCutStructure.track_succ
    (h : lam.IsCutStructure γ m t f a b y) (h' : lam.IsCutStructure δ m' t' f' a' b' y')
    (hC : range γ ⊆ C) (hC' : range δ ⊆ C')
    (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hfin' : ∀ g k, (lam.sideParams C' g k).Finite)
    (hN : ∀ g k, (lam.sideParams C g k).ncard = (lam.sideParams C' g k).ncard)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hF' : ∀ j, IsForcedPair (fun k => (lam.sideParams C' (f' j) k).ncard) (a' j)
      (lam.sideRank C' (f' j) (a' j) (y' j (t' j) (a' j + 1))) (b' j)
      (lam.sideRank C' (f' j) (b' j) (y' j (t' (j + 1)) (b' j + 1))))
    {j : ℤ} (hf : f' j = f j) (ha : a' j = a j)
    (hr : lam.sideRank C' (f j) (a j) (y' j (t' j) (a j + 1)) =
      lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) :
    b' j = b j ∧
      lam.sideRank C' (f j) (b j) (y' j (t' (j + 1)) (b j + 1)) =
        lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)) ∧
      f' (j + 1) = f (j + 1) ∧ a' (j + 1) = a (j + 1) ∧
      lam.sideRank C' (f (j + 1)) (a (j + 1)) (y' (j + 1) (t' (j + 1)) (a (j + 1) + 1)) =
        lam.sideRank C (f (j + 1)) (a (j + 1)) (y (j + 1) (t (j + 1)) (a (j + 1) + 1)) := by
  -- the pieces `j` end on the same side at the same rank
  have key : IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b' j)
      (lam.sideRank C' (f j) (b' j) (y' j (t' (j + 1)) (b' j + 1))) := by
    have h1 := hF' j
    rw [hf, ha, hr] at h1
    have h2 : (fun k => (lam.sideParams C (f j) k).ncard) =
        fun k => (lam.sideParams C' (f j) k).ncard := funext fun k => hN (f j) k
    rw [h2]
    exact h1
  obtain ⟨hb, hσ⟩ := (hF j).unique key
  rw [← hb] at hσ
  -- the pieces `j + 1` lie on the other side of the same edge
  have hside : (f (j + 1), a (j + 1)) = (f' (j + 1), a' (j + 1)) := by
    have e1 : lam.side (f (j + 1), a (j + 1)).1 (f (j + 1), a (j + 1)).2 =
        lam.side (f j, b j).1 (f j, b j).2 := (h.side_eq j).symm
    have e2 : lam.side (f j, b j).1 (f j, b j).2 =
        lam.side (f' (j + 1), a' (j + 1)).1 (f' (j + 1), a' (j + 1)).2 := by
      have := h'.side_eq j
      rwa [hf, ← hb] at this
    rcases lam.side_le_two _ _ _ e1 e2 with h3 | h3 | h3
    · exact absurd h3.symm (h.side_ne j)
    · have := h'.side_ne j
      rw [hf, ← hb] at this
      exact absurd h3 this
    · exact h3
  obtain ⟨hf1, ha1⟩ := Prod.mk.inj hside
  refine ⟨hb.symm, hσ.symm, hf1.symm, ha1.symm, ?_⟩
  have s1 := h.sideRank_start_succ hC hfin j
  have s2 := h'.sideRank_start_succ hC' hfin' j
  rw [← hf1, ← ha1, hf, ← hb, ← hN, ← hσ] at s2
  omega

/-- The tracking along the pieces `0, 1, 2, …`: two cut curves whose pieces `0` lie in the same
face and start on the same side at points of the same rank run through the same faces, starting
on the same sides at points of the same rank. -/
theorem IsCutStructure.track_nat
    (h : lam.IsCutStructure γ m t f a b y) (h' : lam.IsCutStructure δ m' t' f' a' b' y')
    (hC : range γ ⊆ C) (hC' : range δ ⊆ C')
    (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hfin' : ∀ g k, (lam.sideParams C' g k).Finite)
    (hN : ∀ g k, (lam.sideParams C g k).ncard = (lam.sideParams C' g k).ncard)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hF' : ∀ j, IsForcedPair (fun k => (lam.sideParams C' (f' j) k).ncard) (a' j)
      (lam.sideRank C' (f' j) (a' j) (y' j (t' j) (a' j + 1))) (b' j)
      (lam.sideRank C' (f' j) (b' j) (y' j (t' (j + 1)) (b' j + 1))))
    (h0f : f' 0 = f 0) (h0a : a' 0 = a 0)
    (h0 : lam.sideRank C' (f 0) (a 0) (y' 0 (t' 0) (a 0 + 1)) =
      lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1))) (n : ℕ) :
    f' n = f n ∧ a' n = a n ∧
      lam.sideRank C' (f n) (a n) (y' n (t' n) (a n + 1)) =
        lam.sideRank C (f n) (a n) (y n (t n) (a n + 1)) := by
  induction n with
  | zero => exact ⟨h0f, h0a, h0⟩
  | succ n ih =>
    obtain ⟨hf, ha, hr⟩ := ih
    obtain ⟨-, -, hf1, ha1, hr1⟩ := h.track_succ h' hC hC' hfin hfin' hN hF hF' hf ha hr
    rw [Nat.cast_succ]
    exact ⟨hf1, ha1, hr1⟩

/-- The number of pieces of the second of two cut curves which track each other divides the
number of pieces of the first. -/
theorem IsCutStructure.exists_eq_mul_of_track
    (h : lam.IsCutStructure γ m t f a b y) (h' : lam.IsCutStructure δ m' t' f' a' b' y')
    (hC' : range δ ⊆ C') (hinj' : ∀ s s', δ s = δ s' → ∃ K : ℤ, s' = s + K)
    (hfin' : ∀ g k, (lam.sideParams C' g k).Finite)
    (h0f : f' 0 = f 0) (h0a : a' 0 = a 0)
    (h0 : lam.sideRank C' (f 0) (a 0) (y' 0 (t' 0) (a 0 + 1)) =
      lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1)))
    (hm : f' m = f m ∧ a' m = a m ∧
      lam.sideRank C' (f m) (a m) (y' m (t' m) (a m + 1)) =
        lam.sideRank C (f m) (a m) (y m (t m) (a m + 1))) :
    ∃ K : ℤ, (m : ℤ) = K * m' := by
  obtain ⟨hf, ha, hr⟩ := hm
  -- the first curve is back at its first cut point
  have ef : f m = f 0 := by simpa using h.f_add 0
  have ea : a m = a 0 := by simpa using h.a_add 0
  have et : t m = t 0 + 1 := by simpa using h.t_add 0
  have ey : y m (t m) = y 0 (t 0) := by
    rw [et]
    simpa using h.y_add 0 (t 0)
  rw [ef, ea, ey, ← h0] at hr
  -- so the second curve is at a cut point of the same side and rank as its first one
  have p0 := h'.isSidePoint_start 0
  have pm := h'.isSidePoint_start m
  rw [h0f, h0a] at p0
  rw [hf, ha, ef, ea] at pm
  have hτ : y' m (t' m) (a 0 + 1) = y' 0 (t' 0) (a 0 + 1) :=
    sideRank_injOn (hfin' (f 0) (a 0)) ⟨_, hC' (mem_range_self _), pm⟩
      ⟨_, hC' (mem_range_self _), p0⟩ hr
  rw [hτ] at pm
  obtain ⟨K, hK⟩ := h'.exists_eq_add_mul hinj' (p0.eq pm)
  exact ⟨K, by simpa using hK⟩

/-- **Two cut closed curves which start alike run alike.**  Let `γ ⊆ C` and `δ ⊆ C'` be cut
closed curves, injective up to the period, in two subsets with the same finite numbers of points
on every side, whose pieces are paired as these numbers force it.  If the pieces `0` of the two
curves start on the same side of the same face at points of the same rank, then the curves have
the same number of pieces, the same faces and the same sides, and corresponding pieces start at
points of the same rank and end at points of the same rank. -/
theorem IsCutStructure.track
    (h : lam.IsCutStructure γ m t f a b y) (h' : lam.IsCutStructure δ m' t' f' a' b' y')
    (hC : range γ ⊆ C) (hC' : range δ ⊆ C')
    (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K)
    (hinj' : ∀ s s', δ s = δ s' → ∃ K : ℤ, s' = s + K)
    (hfin : ∀ g k, (lam.sideParams C g k).Finite)
    (hfin' : ∀ g k, (lam.sideParams C' g k).Finite)
    (hN : ∀ g k, (lam.sideParams C g k).ncard = (lam.sideParams C' g k).ncard)
    (hF : ∀ j, IsForcedPair (fun k => (lam.sideParams C (f j) k).ncard) (a j)
      (lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) (b j)
      (lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))))
    (hF' : ∀ j, IsForcedPair (fun k => (lam.sideParams C' (f' j) k).ncard) (a' j)
      (lam.sideRank C' (f' j) (a' j) (y' j (t' j) (a' j + 1))) (b' j)
      (lam.sideRank C' (f' j) (b' j) (y' j (t' (j + 1)) (b' j + 1))))
    (h0f : f' 0 = f 0) (h0a : a' 0 = a 0)
    (h0 : lam.sideRank C' (f 0) (a 0) (y' 0 (t' 0) (a 0 + 1)) =
      lam.sideRank C (f 0) (a 0) (y 0 (t 0) (a 0 + 1))) :
    m' = m ∧ f' = f ∧ a' = a ∧ b' = b ∧
      (∀ j, lam.sideRank C' (f j) (a j) (y' j (t' j) (a j + 1)) =
        lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))) ∧
      ∀ j, lam.sideRank C' (f j) (b j) (y' j (t' (j + 1)) (b j + 1)) =
        lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)) := by
  have hnat := h.track_nat h' hC hC' hfin hfin' hN hF hF' h0f h0a h0
  -- the same tracking with the two curves exchanged
  have h0' : lam.sideRank C (f' 0) (a' 0) (y 0 (t 0) (a' 0 + 1)) =
      lam.sideRank C' (f' 0) (a' 0) (y' 0 (t' 0) (a' 0 + 1)) := by
    rw [h0f, h0a]
    exact h0.symm
  have hnat' := h'.track_nat h hC' hC hfin' hfin (fun g k => (hN g k).symm) hF' hF h0f.symm
    h0a.symm h0'
  -- the numbers of pieces divide each other
  obtain ⟨K, hK⟩ := h.exists_eq_mul_of_track h' hC' hinj' hfin' h0f h0a h0 (hnat m)
  obtain ⟨K', hK'⟩ := h'.exists_eq_mul_of_track h hC hinj hfin h0f.symm h0a.symm h0' (hnat' m')
  obtain rfl : m' = m :=
    Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ⟨K, by rw [mul_comm]; exact hK⟩)
      (Int.natCast_dvd_natCast.1 ⟨K', by rw [mul_comm]; exact hK'⟩)
  -- every index is a natural number up to a multiple of the period
  have hex : ∀ j : ℤ, ∃ (K : ℤ) (n : ℕ), (n : ℤ) = j + K * m' := by
    intro j
    have hm1 : (1 : ℤ) ≤ m' := by exact_mod_cast h.pos
    have hnn : 0 ≤ j + |j| * m' := by
      have h1 : |j| ≤ |j| * m' := le_mul_of_one_le_right (abs_nonneg j) hm1
      have h2 := neg_abs_le j
      linarith
    exact ⟨|j|, (j + |j| * m').toNat, Int.toNat_of_nonneg hnn⟩
  have hall : ∀ j : ℤ, f' j = f j ∧ a' j = a j ∧
      lam.sideRank C' (f j) (a j) (y' j (t' j) (a j + 1)) =
        lam.sideRank C (f j) (a j) (y j (t j) (a j + 1)) := by
    intro j
    obtain ⟨K, n, hn⟩ := hex j
    obtain ⟨hf, ha, hr⟩ := hnat n
    rw [hn] at hf ha hr
    rw [h.f_add_mul, h'.f_add_mul] at hf
    rw [h.a_add_mul, h'.a_add_mul] at ha
    rw [h.f_add_mul, h.a_add_mul, h.t_add_mul, h'.t_add_mul, h.y_add_mul, h'.y_add_mul] at hr
    exact ⟨hf, ha, hr⟩
  have hstop : ∀ j : ℤ, b' j = b j ∧
      lam.sideRank C' (f j) (b j) (y' j (t' (j + 1)) (b j + 1)) =
        lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)) := by
    intro j
    obtain ⟨hf, ha, hr⟩ := hall j
    obtain ⟨hb, hσ, -⟩ := h.track_succ h' hC hC' hfin hfin' hN hF hF' hf ha hr
    exact ⟨hb, hσ⟩
  exact ⟨rfl, funext fun j => (hall j).1, funext fun j => (hall j).2.1,
    funext fun j => (hstop j).1, fun j => (hall j).2.2, fun j => (hstop j).2⟩

end IdealTriangulation

end Surface
