import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall

/-!
# The square as a hemisphere

The gauge `|y₀| + max (|y₁|, |y₂|)` of space has a double pyramid on the square as unit ball. The
square lifts to its upper half piecewise affinely, its rim to the equator.

## Main results

* `Canon.squareGauge`, `Canon.hemisphereMap`
* `Canon.isPiecewiseAffineBijOn_hemisphereMap`
-/

open Set

namespace Canon

/-- The sum of the absolute height and the sup norm of the other two coordinates. -/
noncomputable def squareGauge (y : Fin 3 → ℝ) : ℝ := |y 0| + ‖![y 1, y 2]‖

/-- The square lifted to the upper half of the unit sphere of `squareGauge`. -/
noncomputable def hemisphereMap (a : Fin 2 → ℝ) : Fin 3 → ℝ := ![1 - ‖a‖, a 0, a 1]

/-- The gauge is continuous. -/
theorem continuous_squareGauge : Continuous squareGauge := by
  unfold squareGauge
  fun_prop

/-- The gauge is positively homogeneous. -/
theorem squareGauge_smul {t : ℝ} (ht : 0 ≤ t) (y : Fin 3 → ℝ) :
    squareGauge (t • y) = t * squareGauge y := by
  rw [squareGauge, squareGauge, show ![(t • y) 1, (t • y) 2] = t • ![y 1, y 2] from
    funext fun i => by fin_cases i <;> rfl, norm_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    Real.norm_eq_abs, abs_of_nonneg ht]
  ring

/-- The gauge vanishes at the origin only. -/
theorem squareGauge_pos {y : Fin 3 → ℝ} (hy : y ≠ 0) : 0 < squareGauge y := by
  have h0 := abs_nonneg (y 0)
  have h1 := norm_nonneg ![y 1, y 2]
  rcases (add_nonneg h0 h1).eq_or_lt with h | h
  · refine absurd (funext fun i => ?_) hy
    have h0' : y 0 = 0 := abs_eq_zero.1 (le_antisymm (by linarith) h0)
    have h1' : ![y 1, y 2] = 0 := norm_eq_zero.1 (le_antisymm (by linarith) h1)
    fin_cases i
    exacts [h0', congrFun h1' 0, congrFun h1' 1]
  · exact h

/-- The coordinates of a lifted point after the first are those of the point. -/
theorem hemisphereMap_tail (a : Fin 2 → ℝ) : ![hemisphereMap a 1, hemisphereMap a 2] = a :=
  funext fun i => by fin_cases i <;> rfl

/-- The square is lifted piecewise affinely onto the upper hemisphere. -/
theorem isPiecewiseAffineBijOn_hemisphereMap :
    IsPiecewiseAffineBijOn hemisphereMap (plBall 2) {y | squareGauge y = 1 ∧ 0 ≤ y 0} := by
  refine ⟨?_, fun a ha => ?_, fun a _ b _ h => ?_, fun y hy => ?_⟩
  · obtain ⟨A, hA, hAu⟩ := exists_finite_selection_norm 2
    let G : ((Fin 2 → ℝ) →ᴬ[ℝ] ℝ) → (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) := fun g =>
      (ContinuousLinearMap.pi
        (![0, ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1] :
          Fin 3 → (Fin 2 → ℝ) →L[ℝ] ℝ)).toContinuousAffineMap +
        (ContinuousLinearMap.toSpanSingleton ℝ
          (Pi.single 0 1 : Fin 3 → ℝ)).toContinuousAffineMap.comp
            (ContinuousAffineMap.const ℝ (Fin 2 → ℝ) (1 : ℝ) - g)
    refine isPiecewiseAffineOn_of_selection (by unfold hemisphereMap; fun_prop) (G '' A)
      (hA.image _) fun a _ => ?_
    obtain ⟨g, hg, hag⟩ := hAu a
    refine ⟨G g, mem_image_of_mem _ hg, funext fun i => ?_⟩
    fin_cases i <;> simp [G, hemisphereMap, hag]
  · have hn : ‖a‖ ≤ 1 := by rwa [plBall_eq_closedBall, mem_closedBall_zero_iff] at ha
    have h0 : hemisphereMap a 0 = 1 - ‖a‖ := rfl
    exact ⟨by rw [squareGauge, hemisphereMap_tail, h0, abs_of_nonneg (sub_nonneg.2 hn)]; ring,
      by rw [h0]; exact sub_nonneg.2 hn⟩
  · rw [← hemisphereMap_tail a, ← hemisphereMap_tail b, h]
  · obtain ⟨hy1, hy0⟩ := hy
    rw [squareGauge, abs_of_nonneg hy0] at hy1
    refine ⟨![y 1, y 2], ?_, funext fun i => ?_⟩
    · rw [plBall_eq_closedBall, mem_closedBall_zero_iff]
      linarith
    · fin_cases i
      · simp [hemisphereMap]
        linarith
      all_goals rfl

/-- A lifted point is on the equator just if it comes from the rim. -/
theorem hemisphereMap_zero_iff {a : Fin 2 → ℝ} (ha : a ∈ plBall 2) :
    hemisphereMap a 0 = 0 ↔ a ∈ plSphere 1 := by
  have hn : ‖a‖ ≤ 1 := by rwa [plBall_eq_closedBall, mem_closedBall_zero_iff] at ha
  rw [show hemisphereMap a 0 = 1 - ‖a‖ from rfl, sub_eq_zero, plSphere, mem_ofPred_eq,
    and_iff_right ha]
  constructor
  · intro h
    by_contra! hlt
    have : ∀ i, |a i| < 1 := fun i => (ha i).lt_of_ne (hlt i)
    exact absurd h.symm ((pi_norm_lt_iff one_pos).2 this).ne
  · rintro ⟨i, hi⟩
    exact (le_antisymm hn (hi ▸ norm_le_pi_norm a i)).symm

end Canon
