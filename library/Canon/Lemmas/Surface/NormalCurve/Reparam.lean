/-
Normal multicurves of an ideal triangulation: reparametrisation of a closed curve between two
periodic sequences of times.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.NormalCurve.Strips

/-!
# Reparametrisation of closed curves

Two strictly increasing sequences `t`, `t'` of real numbers which increase by `1` every `m`
steps are matched by a continuous map `φ` of the line with `φ (s + 1) = φ s + 1`: the map which
is affine on every interval `[t j, t (j + 1)]`, onto `[t' j, t' (j + 1)]`.  A closed curve of
period `1` is freely homotopic to its composition with such a map.  This moves the cut times of
one closed curve to those of another (Bonahon–Wong, *Quantum traces*, Proposition 29: two
closed curves which cross the faces of an ideal triangulation in the same order are homotopic).

## Main statements

* `Surface.exists_reparam`: the piecewise affine map `φ` with `φ (t j) = t' j`.
* `Surface.LoopHomotopic.comp_reparam`: a closed curve composed with a continuous map `φ` with
  `φ (s + 1) = φ s + 1` is freely homotopic to the curve.
-/

open Set

namespace Surface

/-- **Matching two periodic sequences of times.**  For two strictly increasing sequences `t`,
`t'` of real numbers which increase by `1` every `m` steps there is a continuous map `φ` of the
line with `φ (t j) = t' j` which sends every interval `[t j, t (j + 1)]` into
`[t' j, t' (j + 1)]` and commutes with the translation by `1`. -/
theorem exists_reparam {m : ℕ} {t t' : ℤ → ℝ} (hm : 0 < m) (ht : StrictMono t)
    (ht' : StrictMono t') (hadd : ∀ j, t (j + m) = t j + 1) (hadd' : ∀ j, t' (j + m) = t' j + 1) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ j, φ (t j) = t' j) ∧
      (∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), φ s ∈ Icc (t' j) (t' (j + 1))) ∧
      ∀ s, φ (s + 1) = φ s + 1 := by
  have hpos : ∀ j, 0 < t (j + 1) - t j := fun j => sub_pos.2 (ht (by omega))
  have hpos' : ∀ j, 0 < t' (j + 1) - t' j := fun j => sub_pos.2 (ht' (by omega))
  obtain ⟨H, hH, hHG⟩ := exists_continuous_of_strips (U := Unit) hm ht hadd
    (fun j p => t' j + (p.2 - t j) / (t (j + 1) - t j) * (t' (j + 1) - t' j))
    (fun j => Continuous.continuousOn (by fun_prop))
    (fun j u => by
      simp only
      rw [div_self (hpos j).ne', sub_self, zero_div]
      ring)
  have hval : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
      H ((), s) = t' j + (s - t j) / (t (j + 1) - t j) * (t' (j + 1) - t' j) :=
    fun j s hs => hHG j () s hs
  refine ⟨fun s => H ((), s), hH.comp (by fun_prop), fun j => ?_, fun j s hs => ?_, fun s => ?_⟩
  · simp only
    rw [hval j (t j) ⟨le_rfl, (ht (by omega)).le⟩, sub_self, zero_div, zero_mul, add_zero]
  · simp only
    rw [hval j s hs]
    have h0 : 0 ≤ (s - t j) / (t (j + 1) - t j) := div_nonneg (sub_nonneg.2 hs.1) (hpos j).le
    have h1 : (s - t j) / (t (j + 1) - t j) ≤ 1 :=
      (div_le_one (hpos j)).2 (sub_le_sub_right hs.2 _)
    constructor
    · nlinarith [hpos' j]
    · nlinarith [hpos' j]
  · obtain ⟨j, hj, -⟩ := existsUnique_mem_Ico_of_add hm ht hadd s
    have e1 : t (j + m) = t j + 1 := hadd j
    have e2 : t (j + m + 1) = t (j + 1) + 1 := by
      rw [show j + (m : ℤ) + 1 = j + 1 + m by ring, hadd]
    have e1' : t' (j + m) = t' j + 1 := hadd' j
    have e2' : t' (j + m + 1) = t' (j + 1) + 1 := by
      rw [show j + (m : ℤ) + 1 = j + 1 + m by ring, hadd']
    have hs1 : s + 1 ∈ Icc (t (j + m)) (t (j + m + 1)) := by
      rw [e1, e2]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    simp only
    rw [hval (j + m) (s + 1) hs1, hval j s ⟨hj.1, hj.2.le⟩, e1, e2, e1', e2']
    have e3 : s + 1 - (t j + 1) = s - t j := by ring
    have e4 : t (j + 1) + 1 - (t j + 1) = t (j + 1) - t j := by ring
    have e5 : t' (j + 1) + 1 - (t' j + 1) = t' (j + 1) - t' j := by ring
    rw [e3, e4, e5]
    ring

/-- **A reparametrised closed curve is freely homotopic to the curve.**  If the continuous map
`φ` of the line commutes with the translation by `1`, then the closed curve `γ'` of period `1`
composed with `φ` is freely homotopic to `γ'`, by the straight homotopy from `φ` to the
identity. -/
theorem LoopHomotopic.comp_reparam {X : Type*} [TopologicalSpace X] {γ' : ℝ → X}
    (hγ' : Continuous γ') (hp' : Function.Periodic γ' 1) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ1 : ∀ s, φ (s + 1) = φ s + 1) : LoopHomotopic (fun s => γ' (φ s)) γ' := by
  refine ⟨fun p => γ' ((1 - p.1) * φ p.2 + p.1 * p.2), hγ'.comp (by fun_prop), fun s => ?_,
    fun s => ?_, fun u s => ?_⟩
  · simp
  · simp
  · simp only
    rw [hφ1, show (1 - u) * (φ s + 1) + u * (s + 1) = (1 - u) * φ s + u * s + 1 by ring]
    exact hp' _

end Surface
