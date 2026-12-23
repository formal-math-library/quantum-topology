/-
Straight tetrahedra of signed volume close to `v₃`.
-/
import Canon.Manifold3.GromovNorm.Proofs.RegularSimplex
import Canon.Manifold3.GromovNorm.Proofs.SimplexBound

/-!
# Straight tetrahedra of volume close to `v₃`

In the coordinates of Hermitian forms, four points in positive order have signed volume at least
the volume of the tetrahedron that they span, so large regular tetrahedra have signed volume
close to `v₃`, also after moving their vertices a little.

## Main results

* `Manifold3.GromovThurston.exists_regular_forall_near_straightVolume_gt`: stability.
* `Manifold3.GromovThurston.exists_lt_straightVolume`: signed volumes above `v₃ - ε`.
-/

noncomputable section

open MeasureTheory Set Matrix Hyperbolic Hyperbolic.UpperHalfSpace
open Canon.UpperHalfSpace3

namespace Manifold3.GromovThurston

/-- The change of coordinates from those of the regular ideal tetrahedron to those of forms. -/
def formChange : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3, 0, 0, 0; 1, 1, 1, 0; 1, 1, -1 / 2, √3 / 2; 1, 1, -1 / 2, -(√3 / 2)]

/-- The change of coordinates keeps the orientation. -/
theorem det_formChange_pos : 0 < formChange.det := by
  have h : (0 : ℝ) < √3 := by positivity
  simp [formChange, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  nlinarith

/-- The form of a point in the coordinates of the regular ideal tetrahedron. -/
theorem lorentzPoint_toOther_eq_vecMul (p : Hyperbolic.UpperHalfSpace) :
    lorentzPoint (toOther p) = idealCoord p ᵥ* formChange := by
  have hp := p.t_pos.ne'
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [lorentzPoint_eq, toOther_base, toOther_height]
  funext k
  fin_cases k <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, idealCoord, formChange,
      Complex.normSq_apply]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [h3]
  all_goals ring

/-- Four points in positive order have signed volume at least the volume of their tetrahedron. -/
theorem volume_hull_le_straightVolume {w : Fin 4 → Hyperbolic.UpperHalfSpace}
    (hw : 0 < (coordMatrix w).det) :
    volume (hull w) ≤ ENNReal.ofReal (straightVolume fun k => lorentzPoint (toOther (w k))) ∧
      0 ≤ straightVolume fun k => lorentzPoint (toOther (w k)) := by
  set u : Fin 4 → Fin 4 → ℝ := fun k => lorentzPoint (toOther (w k))
  have hu : ∀ k, IsConeForm (u k) := fun k => (lorentzPoint_mem (toOther (w k))).1
  have hdet : 0 < (Matrix.of u).det := by
    have h : Matrix.of u = coordMatrix w * formChange := by
      ext i j
      exact congrFun (lorentzPoint_toOther_eq_vecMul (w i)) j
    rw [h, Matrix.det_mul]
    exact mul_pos hw det_formChange_pos
  set S := {p | Canon.coneSign u (lorentzPoint p) ≠ 0}
  have hS : MeasurableSet S := by
    have h := ((measurable_coneSign u) (measurableSet_singleton (0 : ℝ))).compl
    convert h using 1
    ext p
    simp [S]
  set N := ⋃ k : Fin 4, {p | (fun i => (Matrix.of u)⁻¹ i k) ⬝ᵥ lorentzPoint p = 0}
  have hN : hyperbolicMeasure N = 0 := measure_iUnion_null fun k => measure_linear_eq_zero fun h =>
    one_ne_zero (α := ℝ) <| by
      rw [← Matrix.one_apply_eq (α := ℝ) k, ← Matrix.mul_nonsing_inv _ hdet.ne'.isUnit,
        Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [congrFun h i, Pi.zero_apply, mul_zero]
  have hNm : MeasurableSet N := MeasurableSet.iUnion fun k => measurableSet_eq_fun
    ((Continuous.dotProduct continuous_const continuous_lorentzPoint).measurable) measurable_const
  have hval : straightVolume u = hyperbolicMeasure.real S := by
    have e : (fun p => (Canon.coneSign u (lorentzPoint p) : ℝ)) = S.indicator fun _ => (1 : ℝ) := by
      funext p
      obtain ⟨c, hc⟩ := Canon.exists_coords hdet.ne' (lorentzPoint p)
      by_cases h : p ∈ S
      · rw [indicator_of_mem h]
        have h' : Canon.coneSign u (lorentzPoint p) ≠ 0 := h
        rw [← hc, Canon.coneSign_sum hdet.ne'] at h' ⊢
        rw [if_pos (ite_ne_right_iff.1 h').1, sign_pos hdet]
        simp
      · rw [indicator_of_notMem h]
        simpa [S] using h
    rw [straightVolume, e, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  have hpre : MeasurableSet (toOther ⁻¹' (S ∪ N)) :=
    toOther.continuous.measurable (hS.union hNm)
  refine ⟨?_, hval.symm ▸ measureReal_nonneg⟩
  calc volume (hull w) ≤ volume (toOther ⁻¹' (S ∪ N)) := measure_mono ?_
    _ = hyperbolicMeasure (S ∪ N) := by
      rw [← hyperbolicMeasure_image_toOther hpre, image_preimage_eq _ toOther.surjective]
    _ ≤ hyperbolicMeasure S + hyperbolicMeasure N := measure_union_le _ _
    _ = ENNReal.ofReal (straightVolume u) := by
      rw [hN, add_zero, hval, ofReal_measureReal (measure_coneSign_ne_zero hu)]
  intro p hp
  obtain ⟨b, hb, hp⟩ := hp
  rw [herm_eq_sum_iff] at hp
  have hb' : lorentzPoint (toOther p) = b ᵥ* Matrix.of u := by
    rw [lorentzPoint_toOther_eq_vecMul, hp, Matrix.vecMul_vecMul]
    refine congrArg _ ?_
    ext i j
    exact (congrFun (lorentzPoint_toOther_eq_vecMul (w i)) j).symm
  by_cases hpos : ∀ k, 0 < b k
  · refine Or.inl ?_
    show Canon.coneSign u (lorentzPoint (toOther p)) ≠ 0
    rw [show lorentzPoint (toOther p) = ∑ k, b k • u k by
        rw [hb']; funext j; simp [Matrix.vecMul, dotProduct],
      Canon.coneSign_sum hdet.ne', if_pos hpos, sign_pos hdet]
    simp
  · simp only [not_forall, not_lt] at hpos
    obtain ⟨k, hk⟩ := hpos
    refine Or.inr (mem_iUnion.2 ⟨k, ?_⟩)
    show (fun i => (Matrix.of u)⁻¹ i k) ⬝ᵥ lorentzPoint (toOther p) = 0
    rw [dotProduct_comm, hb']
    show ((b ᵥ* Matrix.of u) ᵥ* (Matrix.of u)⁻¹) k = 0
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet.ne'.isUnit, Matrix.vecMul_one]
    exact le_antisymm hk (hb k)

/-- Four points in positive order have signed volume at least the real volume of their
tetrahedron; in particular it is not negative. -/
theorem volume_hull_toReal_le {w : Fin 4 → Hyperbolic.UpperHalfSpace}
    (hw : 0 < (coordMatrix w).det) :
    (volume (hull w)).toReal ≤ straightVolume fun k => lorentzPoint (toOther (w k)) := by
  obtain ⟨h, h0⟩ := volume_hull_le_straightVolume hw
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal h0).le

/-- For each `ε > 0` there are regular tetrahedra of arbitrarily large edge such that four points
near their vertices have signed volume above `v₃ - ε`. -/
theorem exists_regular_forall_near_straightVolume_gt {ε : ℝ} (hε : 0 < ε) (R₀ : ℝ) :
    ∃ R > R₀, ∃ v : Fin 4 → Canon.UpperHalfSpace3, (∀ i j, i ≠ j → dist (v i) (v j) = R) ∧
      ∃ δ > 0, ∀ w : Fin 4 → Canon.UpperHalfSpace3, (∀ i, dist (w i) (v i) ≤ δ) →
        v3 - ε < straightVolume fun k => lorentzPoint (w k) := by
  obtain ⟨R, hR, v, hv, δ, hδ, hw⟩ := exists_regular_forall_near_volume_ge (half_pos hε) R₀
  refine ⟨R, hR, fun i => toOther (v i), fun i j h => by rw [toOther.dist_eq, hv i j h], δ, hδ,
    fun w hd => ?_⟩
  obtain ⟨hdet, hvol⟩ := hw (fun i => toOther.symm (w i)) fun i => by
    rw [← toOther.dist_eq, toOther.apply_symm_apply]; exact hd i
  have hle := volume_hull_le_straightVolume hdet
  have h := ENNReal.toReal_mono (hle.1.trans_lt ENNReal.ofReal_lt_top).ne hvol
  refine lt_of_lt_of_le (lt_of_lt_of_le (by linarith : v3 - ε < v3 - ε / 2) (le_max_left _ 0))
    ((ENNReal.toReal_ofReal' (r := v3 - ε / 2)).ge.trans (h.trans ?_))
  exact (volume_hull_toReal_le hdet).trans_eq (by simp)

/-- There are straight tetrahedra of signed volume as close to `v₃` as one likes. -/
theorem exists_lt_straightVolume {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Fin 4 → Canon.UpperHalfSpace3, v3 - ε < straightVolume fun k => lorentzPoint (p k) := by
  obtain ⟨-, -, v, -, δ, hδ, h⟩ := exists_regular_forall_near_straightVolume_gt hε 0
  exact ⟨v, h v fun i => (dist_self (v i)).le.trans hδ.le⟩

end Manifold3.GromovThurston
