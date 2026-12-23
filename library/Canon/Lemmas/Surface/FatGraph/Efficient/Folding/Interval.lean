/-
The intervals of the chord ends on the short sides of the rectangles of gluing data.
-/
import Canon.Lemmas.Surface.Bands.Coordinate
import Canon.Lemmas.Surface.FatGraph.Efficient.Chord

/-!
# Intervals of chord ends

In gluing data the short side at the tail of a dart is cut into the intervals of its chord ends,
from the largest key at height zero down to the smallest one, which ends at the width.

* `Surface.FatGraph.FatMap.GluingData.exists_interval`: every point is in an interval.
* `Surface.FatGraph.FatMap.GluingData.sideStart_eq_of_gap`: neighbouring intervals.
* `Surface.FatGraph.cycleLength_σ`: the circle at a vertex.
-/

noncomputable section

open Classical Finset

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The period of the rotation at a dart is its valence. -/
theorem minimalPeriod_σ (a : G.Dart) : Function.minimalPeriod G.σ a = G.valence a := by
  refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le (valence_pos a) ?_)
    (steps_le (minimalPeriod_pos a) (pow_minimalPeriod a))
  have h := σ_pow_valence a
  rwa [Equiv.Perm.coe_pow] at h

/-- The circle at a vertex is made of the short sides of its darts. -/
theorem cycleLength_σ (v : G.Dart → ℝ) (a : G.Dart) :
    cycleLength G.σ v a = arcSum G.σ v a (G.valence a) := by
  rw [cycleLength, minimalPeriod_σ]

/-- Every dart of a vertex is fewer steps away than the valence. -/
theorem exists_pow_lt_valence {a b : G.Dart} (h : G.SameVertex a b) :
    ∃ m, m < G.valence a ∧ (G.σ ^ m) a = b := by
  rcases (steps_le_self h : G.steps a b ≤ G.valence a).eq_or_lt with e | e
  · refine ⟨0, valence_pos a, ?_⟩
    rw [pow_zero, Equiv.Perm.one_apply, ← pow_steps h, e]
    exact (σ_pow_valence a).symm
  · exact ⟨_, e, pow_steps h⟩

namespace FatMap.GluingData

variable {g : FatMap G G} (D : g.GluingData) {a : G.Dart} {r s : ℕ} {u : ℝ}

/-- Only chord ends have weight. -/
theorem isChordEnd (h : 0 < D.x a r) : G.IsChordEnd (a, r) := by
  refine ⟨Nat.pos_of_ne_zero fun e => ?_, Nat.lt_of_not_le fun e => ?_⟩
  · exact h.ne' (D.x_eq_zero a r (Or.inl e))
  · exact h.ne' (D.x_eq_zero a r (Or.inr e))

/-- The other end of a chord has weight. -/
theorem x_mate_pos (h : 0 < D.x a r) : 0 < D.x (G.mate (a, r)).1 (G.mate (a, r)).2 :=
  (D.x_mate a r h).symm ▸ h

/-- An interval starts on its side. -/
theorem sideStart_nonneg (e : G.Dart × ℕ) : 0 ≤ G.sideStart D.x e :=
  sum_nonneg fun _ _ => D.x_nonneg _ _

/-- With the largest key an interval starts at height zero. -/
theorem sideStart_eq_zero (h : ∀ k, r < k → D.x a k = 0) : G.sideStart D.x (a, r) = 0 :=
  sum_eq_zero fun k hk => h k (mem_Ioo.1 hk).1

/-- A larger key is nearer to height zero. -/
theorem sideStart_add_le_of_lt (h : r < s) :
    G.sideStart D.x (a, s) + D.x a s ≤ G.sideStart D.x (a, r) := by
  rcases lt_or_ge s (G.keyBound a) with hs | hs
  · simp only [sideStart]
    rw [add_comm, ← sum_insert (a := s) (fun h => absurd (mem_Ioo.1 h).1 (_root_.lt_irrefl _))]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => D.x_nonneg _ _
    simp only [mem_insert, mem_Ioo] at hk ⊢
    omega
  · rw [sideStart, Ioo_eq_empty (by simp only; omega), sum_empty, D.x_eq_zero a s (Or.inr hs),
      add_zero]
    exact D.sideStart_nonneg _

/-- An interval ends on its side. -/
theorem sideStart_add_le (a : G.Dart) (r : ℕ) : G.sideStart D.x (a, r) + D.x a r ≤ D.v a := by
  rw [← D.sum_x a]
  rcases lt_or_ge r (G.keyBound a) with hr | hr
  · simp only [sideStart]
    rw [add_comm, ← sum_insert (a := r) (fun h => absurd (mem_Ioo.1 h).1 (_root_.lt_irrefl _))]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => D.x_nonneg _ _
    simp only [mem_insert, mem_Ioo, mem_range] at hk ⊢
    omega
  · rw [sideStart, Ioo_eq_empty (by simp only; omega), sum_empty, D.x_eq_zero a r (Or.inr hr),
      add_zero]
    exact sum_nonneg fun _ _ => D.x_nonneg _ _

/-- Neighbouring intervals meet. -/
theorem sideStart_eq_of_gap (hrs : r < s) (hs : s < G.keyBound a)
    (hgap : ∀ k, r < k → k < s → D.x a k = 0) :
    G.sideStart D.x (a, r) = G.sideStart D.x (a, s) + D.x a s := by
  simp only [sideStart]
  rw [add_comm _ (D.x a s),
    ← sum_insert (a := s) (fun h => absurd (mem_Ioo.1 h).1 (_root_.lt_irrefl _))]
  refine (sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · simp only [mem_insert, mem_Ioo] at hk ⊢
    omega
  · simp only [mem_insert, mem_Ioo] at hk hk'
    exact hgap k hk.1 (by omega)

/-- The key zero ends the side. -/
theorem sideStart_zero (a : G.Dart) : G.sideStart D.x (a, 0) = D.v a := by
  rw [← D.sum_x a, sideStart]
  refine sum_subset (fun k hk => mem_range.2 (mem_Ioo.1 hk).2) fun k hk hk' => ?_
  rw [mem_range] at hk
  simp only [mem_Ioo, not_and] at hk'
  exact D.x_eq_zero a k (Or.inl (Nat.eq_zero_of_not_pos fun h => hk' h hk))

/-- The smallest key ends at the width. -/
theorem sideStart_add_eq (h : ∀ k < r, D.x a k = 0) (hr : 0 < D.x a r) :
    G.sideStart D.x (a, r) + D.x a r = D.v a := by
  rw [← D.sideStart_zero a]
  exact (D.sideStart_eq_of_gap (D.isChordEnd hr).1 (D.isChordEnd hr).2 fun k _ hk => h k hk).symm

/-- Every point below the width is in an interval. -/
theorem exists_interval (hu₀ : 0 ≤ u) (hu : u < D.v a) :
    ∃ r, 0 < D.x a r ∧ G.sideStart D.x (a, r) ≤ u ∧ u < G.sideStart D.x (a, r) + D.x a r := by
  have hex : ∃ r, G.sideStart D.x (a, r) ≤ u :=
    ⟨G.keyBound a, by rw [D.sideStart_eq_zero fun k hk => D.x_eq_zero a k (Or.inr hk.le)]
                      exact hu₀⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.find hex := ⟨_, rfl⟩
  have hle : G.sideStart D.x (a, r) ≤ u := hr ▸ Nat.find_spec hex
  have hlt : u < G.sideStart D.x (a, r) + D.x a r := by
    cases r with
    | zero =>
      rw [D.sideStart_zero] at hle
      linarith
    | succ k =>
      have hk : u < G.sideStart D.x (a, k) := not_le.1 (Nat.find_min hex (by omega))
      rcases lt_or_ge (k + 1) (G.keyBound a) with hb | hb
      · rwa [D.sideStart_eq_of_gap (Nat.lt_succ_self k) hb fun j h₁ h₂ => absurd h₁ (by omega)]
          at hk
      · rw [D.sideStart_eq_zero fun j hj => D.x_eq_zero a j (Or.inr (by omega))] at hk
        linarith
  exact ⟨r, by linarith, hle, hlt⟩

/-- Two intervals of one side do not overlap. -/
theorem key_eq_of_mem (hr₀ : G.sideStart D.x (a, r) ≤ u)
    (hr₁ : u < G.sideStart D.x (a, r) + D.x a r) (hs₀ : G.sideStart D.x (a, s) ≤ u)
    (hs₁ : u < G.sideStart D.x (a, s) + D.x a s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · linarith [D.sideStart_add_le_of_lt (a := a) h]
  · exact h
  · linarith [D.sideStart_add_le_of_lt (a := a) h]

end FatMap.GluingData

end FatGraph

end Surface

end
