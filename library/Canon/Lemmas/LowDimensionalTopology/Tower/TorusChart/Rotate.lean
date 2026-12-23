/-
Renumbering the sides of a paired disc cyclically.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.PairedDisc

/-!
# Turning a paired disc

The numbering of the sides of a paired disc may start at any side.

## Main definitions and results

* `LowDimensionalTopology.Tower.stepBound`: the factor for the pieces in one step.
* `LowDimensionalTopology.Tower.PairedDisc.exists_rotate`.
-/

open Set Metric Relation

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The factor for the pieces in one step. -/
def stepBound : ℕ := coneBound 432 ^ 2

/-- A bound on the pieces of the cone over a loop of few pieces. -/
theorem coneBound_le_stepBound {k : ℕ} (hk : k ≤ 432) : coneBound k ≤ stepBound :=
  calc coneBound k ≤ coneBound 432 := by unfold coneBound; gcongr
    _ ≤ coneBound 432 ^ 2 := Nat.le_self_pow two_ne_zero _

/-- A parameter beyond the period is read on the side of the remainder. -/
theorem perimeter_eq_side {n : ℕ} {i : Fin n} {a : ℕ} (h : a % n = i) (s : ℝ) :
    perimeter (((a : ℝ) + s) / n) = side n i s := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (i.pos).ne'
  have key : ((a : ℝ) + s) / n = ((i : ℝ) + s) / n + ((a / n : ℕ) : ℤ) := by
    have e : (a : ℝ) = (i : ℕ) + n * (a / n : ℕ) := by
      rw [← h]; exact_mod_cast (Nat.mod_add_div a n).symm
    rw [e, Int.cast_natCast]
    field_simp
    ring
  rw [key, perimeter_add_intCast, side]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W} {n K : ℕ}

/-- **Turning.**  The sides may be numbered from any side. -/
theorem PairedDisc.exists_rotate [NeZero n] (D : PairedDisc T n K) (r : Fin n) :
    ∃ D' : PairedDisc T n (stepBound * K), ∀ i, D'.pair i = D.pair (i + r) - r := by
  set c : ℝ := (r : ℝ) / n with hc
  have hcm : c ∈ Icc (0 : ℝ) 1 := by
    simpa [hc] using sideArg_mem r (s := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨R, R', hR, hR', hR'R, hRR', hRn, hR'n, hRK, hR'K, hRθ⟩ :=
    exists_boundary_speed hcm continuousOn_id (strictMono_id.strictMonoOn _) rfl rfl
      ((hasPiecesOn_affine (AffineMap.id ℝ ℝ) _).congr fun u _ => rfl)
  have hside : ∀ (i : Fin n) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      R (side n i s) = side n (i + r) s := fun i s hs => by
    rw [side, hRθ _ (sideArg_mem i hs), id]
    rw [← perimeter_eq_side (a := (i : ℕ) + r) (Fin.val_add i r).symm s, hc]
    congr 1
    push_cast
    ring
  have hball : ∀ {f : ℝ × ℝ → ℝ × ℝ}, (∀ y, ‖f y‖ = ‖y‖) →
      MapsTo f (closedBall 0 1) (closedBall 0 1) := fun hf y hy => by simpa [hf] using hy
  have hle : coneBound (2 * 24 * 1) ≤ stepBound := coneBound_le_stepBound (by norm_num)
  let pair' : Fin n → Fin n := fun i => D.pair (i + r) - r
  have hs' : ∀ (i : Fin n), ∀ s ∈ Icc (0 : ℝ) 1,
      D.map (R (side n i s)) = D.map (R (side n (pair' i) (1 - s))) := fun i s hs => by
    rw [hside i s hs, hside _ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, D.map_side _ s hs]
    simp [pair']
  exact ⟨{
    pair := pair'
    map := D.map ∘ R
    sect := R' ∘ D.sect
    pair_pair := fun i => by simp [pair', D.pair_pair (i + r)]
    pair_ne := fun i h => D.pair_ne (i + r) (sub_eq_iff_eq_add.1 h)
    continuousOn_map := D.continuousOn_map.comp hR.continuousOn (hball hRn)
    mapsTo_map := D.mapsTo_map.comp (hball hRn)
    mapsTo_sect := (hball hR'n).comp D.mapsTo_sect
    map_sect := fun x hx => by simp [hRR', D.map_sect x hx]
    map_side := hs'
    eqvGen_of_map_eq := fun z hz w hw h => by
      have key := PairedDisc.eqvGen_map (r' := PairRel pair') (f := R') (fun a b hab => by
        obtain ⟨i, s, hs, rfl, rfl⟩ := hab
        refine .rel _ _ ⟨i - r, s, hs, ?_, ?_⟩
        · rw [← hR'R (side n (i - r) s), hside _ _ hs, sub_add_cancel]
        · rw [← hR'R (side n (pair' (i - r)) (1 - s)),
            hside _ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
          simp [pair']) (D.eqvGen_of_map_eq _ (hball hRn hz) _ (hball hRn hw) h)
      rwa [hR'R, hR'R] at key
    hasPiecesOn_map := (D.hasPiecesOn_map.comp (hRK.mono_set (subset_univ _)) (hball hRn)).mono
      (by rw [Nat.mul_comm]; gcongr)
    hasPiecesOn_sect := ((hR'K.mono_set (subset_univ _)).comp D.hasPiecesOn_sect
      D.mapsTo_sect).mono (by gcongr) }, fun i => rfl⟩

end LowDimensionalTopology.Tower
