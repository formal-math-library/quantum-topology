/-
The ends of the pieces of a cut curve, the cut points moved apart along their edges.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.CutPoints
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Pushed cut points

The cut point `c` is moved along its edge by `ε (c + 1)`.  For small `ε > 0` this keeps all strict
comparisons of ends and separates the ends at common points, and a double point on an edge gives
one unit of the comparisons.

## Main statements

* `Surface.IdealTriangulation.IsLiftedLoop.exists_pushedPos`: a small push separates the ends.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Surface

/-- The position of a cut point, pushed by `ε` times its number. -/
def pushedPos (m : ℕ) (σ : ℕ → ℝ) (ε : ℝ) (j : ℕ) : ℝ :=
  σ (j % m) + ε * ((j % m : ℕ) + 1)

/-- The direction and size of the push of an end. -/
def pushWeight (m : ℕ) (x : ℕ × Fin 2) : ℝ :=
  if x.2 = 0 then ((cutIndex m x : ℕ) : ℝ) + 1 else -(((cutIndex m x : ℕ) : ℝ) + 1)

/-- Different ends are pushed differently. -/
theorem pushWeight_inj {m : ℕ} {x x' : ℕ × Fin 2} (hx : x.1 < m) (hx' : x'.1 < m)
    (h : pushWeight m x = pushWeight m x') : x = x' := by
  have hpos : ∀ z, (0 : ℝ) < ((cutIndex m z : ℕ) : ℝ) + 1 := fun z => by positivity
  by_cases hk : x.2 = x'.2
  · refine cutIndex_inj hx hx' ?_ hk
    unfold pushWeight at h
    rw [hk] at h
    split_ifs at h <;> exact_mod_cast (by linarith : ((cutIndex m x : ℕ) : ℝ) = cutIndex m x')
  · exfalso
    unfold pushWeight at h
    split_ifs at h with h1 h2 h2
    · exact hk (h1.trans h2.symm)
    · linarith [hpos x, hpos x']
    · linarith [hpos x, hpos x']
    · exact hk (by rw [Fin.eq_one_of_ne_zero _ h1, Fin.eq_one_of_ne_zero _ h2])

namespace IdealTriangulation.IsLiftedLoop

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F} {a b : ℕ → Fin 3} {y : ℕ → ℝ → Fin 3 → ℝ}

/-- The pushed ends. -/
theorem rangeEnd_pushedPos (h : lam.IsLiftedLoop γ m t f a b y) (ε : ℝ) {x : ℕ × Fin 2}
    (hx : x.1 < m) :
    rangeEnd f a b (pushedPos m (entryPos t a y) ε) x.1 x.2 =
      ((rangeEnd f a b (entryPos t a y) x.1 x.2).1,
        (rangeEnd f a b (entryPos t a y) x.1 x.2).2 + ε * pushWeight m x) := by
  unfold rangeEnd pushedPos pushWeight cutIndex
  split_ifs with hk
  · rw [Nat.mod_eq_of_lt hx]
  · rw [(h.mod_succ_eq hx).2.2.1]
    refine Prod.ext rfl ?_
    show 1 - _ = 1 - _ + _
    ring

/-- **A small push separates the ends and keeps the strict comparisons.** -/
theorem exists_pushedPos (h : lam.IsLiftedLoop γ m t f a b y) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ j, pushedPos m (entryPos t a y) ε j ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x x' : ℕ × Fin 2, x.1 < m → x'.1 < m →
        rangeEnd f a b (entryPos t a y) x.1 x.2 ≠ rangeEnd f a b (entryPos t a y) x'.1 x'.2 →
        endLT (rangeEnd f a b (pushedPos m (entryPos t a y) ε) x.1 x.2)
            (rangeEnd f a b (pushedPos m (entryPos t a y) ε) x'.1 x'.2) =
          endLT (rangeEnd f a b (entryPos t a y) x.1 x.2)
            (rangeEnd f a b (entryPos t a y) x'.1 x'.2)) ∧
      ∀ x x' : ℕ × Fin 2, x.1 < m → x'.1 < m →
        rangeEnd f a b (pushedPos m (entryPos t a y) ε) x.1 x.2 =
          rangeEnd f a b (pushedPos m (entryPos t a y) ε) x'.1 x'.2 → x = x' := by
  set σ := entryPos t a y with hσ
  set P : ℕ × Fin 2 → PieceEnd F := fun x => rangeEnd f a b σ x.1 x.2 with hP
  set I := Finset.range m ×ˢ (Finset.univ : Finset (Fin 2)) with hI
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      (∀ j ∈ Finset.range m, σ j + ε * ((j : ℕ) + 1) ∈ Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ I, ∀ x' ∈ I, (P x).2 < (P x').2 →
        (P x).2 + ε * pushWeight m x < (P x').2 + ε * pushWeight m x' := by
    refine eventually_mem_nhdsWithin.and (Eventually.and ?_ ?_)
    · refine (eventually_all_finset _).2 fun j _ => eventually_nhdsWithin_of_eventually_nhds ?_
      have hc : Continuous fun ε : ℝ => σ j + ε * ((j : ℕ) + 1) := by fun_prop
      exact (hc.tendsto 0).eventually (isOpen_Ioo.mem_nhds (by simpa using h.entryPos_mem j))
    · refine (eventually_all_finset _).2 fun x _ => (eventually_all_finset _).2 fun x' _ => ?_
      by_cases hlt : (P x).2 < (P x').2
      · refine (eventually_nhdsWithin_of_eventually_nhds ?_).mono fun _ h1 _ => h1
        have hc : Continuous fun ε : ℝ =>
            (P x').2 + ε * pushWeight m x' - ((P x).2 + ε * pushWeight m x) := by fun_prop
        exact ((hc.tendsto 0).eventually (isOpen_Ioi.mem_nhds (by simpa using hlt))).mono
          fun _ h1 => sub_pos.1 h1
      · exact Eventually.of_forall fun _ h1 => absurd h1 hlt
  obtain ⟨ε, hε, hmem, hlt⟩ := hev.exists
  refine ⟨ε, hε, fun j => hmem _ (Finset.mem_range.2 (Nat.mod_lt j h.pos)), ?_, ?_⟩
  · intro x x' hx hx' hne
    rw [h.rangeEnd_pushedPos ε hx, h.rangeEnd_pushedPos ε hx']
    by_cases h1 : (P x).1 = (P x').1
    · have h2 : (P x).2 ≠ (P x').2 := fun h2 => hne (Prod.ext h1 h2)
      change endLT ((P x).1, _) ((P x').1, _) = endLT ((P x).1, (P x).2) ((P x').1, (P x').2)
      rw [h1, endLT_self_side, endLT_self_side]
      refine if_congr ?_ rfl rfl
      rcases h2.lt_or_gt with h3 | h3
      · exact iff_of_true (hlt x (by simp [hI, hx]) x' (by simp [hI, hx']) h3) h3
      · exact iff_of_false (hlt x' (by simp [hI, hx']) x (by simp [hI, hx]) h3).not_gt h3.not_gt
    · exact endLT_of_ne h1 _ _ _ _
  · intro x x' hx hx' he
    rw [h.rangeEnd_pushedPos ε hx, h.rangeEnd_pushedPos ε hx'] at he
    have h2 := congrArg Prod.snd he
    simp only at h2
    rcases lt_trichotomy (P x).2 (P x').2 with h3 | h3 | h3
    · exact absurd h2 (hlt x (by simp [hI, hx]) x' (by simp [hI, hx']) h3).ne
    · refine pushWeight_inj hx hx' (mul_left_cancel₀ hε.ne' ?_)
      simp only [hP] at h3
      linarith
    · exact absurd h2.symm (hlt x' (by simp [hI, hx']) x (by simp [hI, hx]) h3).ne

end IdealTriangulation.IsLiftedLoop

end Surface
