/-
The double points of a generic cut curve are the crossings of straight pieces, modulo two.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.LoopParity
import Canon.Lemmas.QuantumTrace.SLn.Classical.RouteValue

/-!
# Double points and chord parity

The number of double points of a generically immersed closed curve, cut into simple pieces in the
faces, has the parity of the crossings of straight pieces with slightly moved cut points.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_positions_chordParity`.
-/

open scoped Manifold ContDiff
open Set Skein.SnakePaths

noncomputable section

namespace Surface

variable {F : Type*} {f : ℕ → F} {a b : ℕ → Fin 3} {σ : ℕ → ℝ}

/-- The parities of the ends of consecutive pieces are those of the ends indexed by the range. -/
private theorem sum_piecesFrom_range' (n k : ℕ) :
    ((piecesFrom ((List.range' k n).map fun j => ((f j, a j, b j), σ j)) (σ (k + n))).map
        fun p => endLT p.1 p.2).sum =
      ((List.range' k n).map fun j =>
        endLT (rangeEnd f a b σ j 0) (rangeEnd f a b σ j 1)).sum := by
  induction n generalizing k with
  | zero => simp [piecesFrom]
  | succ n ih =>
    have h := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    have hn : nextPos ((List.range' (k + 1) n).map fun j => ((f j, a j, b j), σ j))
        (σ (k + (n + 1))) = σ (k + 1) := by
      cases n with
      | zero => simp [nextPos]
      | succ n => simp [List.range'_succ, nextPos]
    rw [List.range'_succ, List.map_cons, piecesFrom, List.map_cons, List.sum_cons, h, hn,
      List.map_cons, List.sum_cons]
    rfl

/-- The crossing parity of the pieces of a curve given by sequences of steps and positions. -/
theorem chordParity_pieces_range {m : ℕ} (hm : 0 < m) (hσ : σ m = σ 0) :
    chordParity (pieces ((List.range m).map fun j => ((f j, a j, b j), σ j))) =
      orderParity (ends ((List.range m).map fun j => ((f j, a j, b j), σ j))) +
        ∑ j ∈ Finset.range m, endLT (rangeEnd f a b σ j 0) (rangeEnd f a b σ j 1) := by
  have hn : nextPos ((List.range m).map fun j => ((f j, a j, b j), σ j)) 0 = σ m := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hσ]
    simp [List.range_succ_eq_map, nextPos]
  have hsum : ((pieces ((List.range m).map fun j => ((f j, a j, b j), σ j))).map
      fun p => endLT p.1 p.2).sum =
      ∑ j ∈ Finset.range m, endLT (rangeEnd f a b σ j 0) (rangeEnd f a b σ j 1) := by
    have h := sum_piecesFrom_range' (f := f) (a := a) (b := b) (σ := σ) m 0
    rw [zero_add, ← List.range_eq_range', ← hn] at h
    exact h
  rw [ends, orderParity_endsFrom, ← hsum, pieces, add_assoc, add_self_zmod_two, add_zero]

/-- Pieces whose ends are matched one after another follow one another. -/
private theorem follows_range' {M : F × Fin 3 → F × Fin 3 → Prop}
    (hM : ∀ j, M (f j, b j) (f (j + 1), a (j + 1))) (n k : ℕ) :
    Follows M (f k, a k, b k) ((List.range' (k + 1) n).map fun j => ((f j, a j, b j), σ j))
      (f (k + n + 1), a (k + n + 1)) := by
  induction n generalizing k with
  | zero => exact hM k
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, show k + (n + 1) + 1 = k + 1 + n + 1 by omega]
    exact ⟨hM k, ih (k + 1)⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {E : Type*} {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The double points of a generic cut curve are the crossings of straight pieces modulo `2`.**
The positions of the cut points are moved so that all ends differ; a piece which returns to its
side keeps the order of its ends. -/
theorem IsSmooth.exists_positions_chordParity (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)} (hα : IsGenericLoop (𝓡∂ 2) α) {m : ℕ} {t : ℕ → ℝ}
    {f : ℕ → F} {a b : ℕ → Fin 3} {y : ℕ → ℝ → Fin 3 → ℝ}
    (hl : lam.IsLiftedLoop (fun s : ℝ => α (s : AddCircle (1 : ℝ))) m t f a b y)
    (hpos : ∀ j < m, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ i, 0 < y j s i)
    (hinj : ∀ j < m, InjOn (y j) (Icc (t j) (t (j + 1)))) :
    ∃ u : ℕ → ℝ,
      let L := (List.range m).map fun j => ((f j, a j, b j), u j)
      IsClosedRoute lam.IsMate L ∧ (ends L).Nodup ∧
        (∀ j < m, a j = b j → (u j < 1 - u ((j + 1) % m) ↔
          y j (t j) (a j + 1) < y j (t (j + 1)) (b j + 1))) ∧
        chordParity (pieces L) = ({p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}.ncard : ZMod 2) := by
  obtain ⟨σ, hσ, -, hnd, hkeep, hcount⟩ :=
    h.exists_orderParity_eq_ncard_doublePoints hα (fun _ => rfl) hl hinj hpos
  refine ⟨σ, ?_, hnd, fun j hj hab => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.pos.ne'
    have h1 := follows_range' (σ := σ) hl.mate n 0
    rw [zero_add, zero_add, hl.f_m, hl.a_m] at h1
    rw [List.range_eq_range', List.range'_succ, List.map_cons]
    exact h1
  · have hmod : σ ((j + 1) % m) = σ (j + 1) := by
      rcases Nat.lt_or_ge (j + 1) m with h' | h'
      · rw [Nat.mod_eq_of_lt h']
      · rw [show j + 1 = m by omega, Nat.mod_self, hσ]
    have hb : y j (t (j + 1)) (b j + 1) = 1 - y (j + 1) (t (j + 1)) (a (j + 1) + 1) := by
      rw [hl.stop_eq, sideAt_add_one, entryPos]
    have hne : y j (t j) (a j + 1) ≠ y j (t (j + 1)) (b j + 1) := fun e => (hl.lt j).ne
      (hinj j hj ⟨le_rfl, (hl.lt j).le⟩ ⟨(hl.lt j).le, le_rfl⟩ (by
        rw [hl.start_eq, hl.stop_eq, hab]
        rw [hb] at e
        exact congrArg _ e))
    have h1 := hkeep j hj j hj 0 1 fun e => hne (by
      rw [hb]
      exact congrArg Prod.snd e)
    simp only [rangeEnd, if_pos, one_ne_zero, if_false, hab, endLT_self_side] at h1
    rw [hmod, hb, hab]
    split_ifs at h1 with q q' q' <;>
      first | exact iff_of_true q q' | exact iff_of_false q q' | exact absurd h1 (by decide)
  · rw [hcount, chordParity_pieces_range hl.pos hσ]

end IdealTriangulation

end Surface
