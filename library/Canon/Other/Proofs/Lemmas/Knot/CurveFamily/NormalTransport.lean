import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.DirectedMotion

/-!
# Carrying a unit normal along a moving direction

A continuous periodic unit field that changes continuously in time carries a unit normal given at
the start: in short steps of time the normal is projected into the next normal plane and
normalised.

## Main results

* `Canon.exists_normal_transport`: the normal along the motion.
* `Canon.IsDirectedMotion.exists_normal`: a normal along a directed motion.
-/

noncomputable section

open Set Function
open scoped RealInnerProductSpace

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit normal at one time is carried by a moving periodic unit field to all times. -/
theorem exists_normal_transport {v : ℝ → ℝ → E} (hv : Continuous (uncurry v))
    (hper : ∀ u, Periodic (v u) 1) (hunit : ∀ u s, ‖v u s‖ = 1) {n₀ : ℝ → E}
    (hn : Continuous n₀) (hnp : Periodic n₀ 1) (hn1 : ∀ s, ‖n₀ s‖ = 1)
    (horth : ∀ s, ⟪v 0 s, n₀ s⟫ = 0) :
    ∃ n : ℝ → ℝ → E, Continuous (uncurry n) ∧ (∀ u, Periodic (n u) 1) ∧ (∀ u s, ‖n u s‖ = 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s, ⟪v u s, n u s⟫ = 0) ∧ n 0 = n₀ := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous hv.continuousOn)
    1 one_pos
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
  let stop : ℕ → ℝ → ℝ := fun k u => max 0 (min (min u 1) (k / (M + 1)))
  have hstop : ∀ k, Continuous (stop k) := fun k => by fun_prop
  have hmem : ∀ k u, stop k u ∈ Icc (0 : ℝ) 1 := fun k u =>
    ⟨le_max_left _ _, max_le zero_le_one ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hclose : ∀ k u s, ‖v (stop (k + 1) u) s - v (stop k u) s‖ < 1 := fun k u s => by
    have hd : |stop (k + 1) u - stop k u| < η := by
      refine ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity)
        ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)))).trans_lt hM
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < M + 1)]
      simp
    have e : ∀ u', v u' (Int.fract s) = v u' s := fun u' => by
      rw [Int.fract, ← mul_one (⌊s⌋ : ℝ)]
      exact (hper u').sub_int_mul_eq _
    rw [← e, ← e, ← dist_eq_norm]
    exact huc (_, Int.fract s) ⟨hmem _ u, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      (_, Int.fract s) ⟨hmem _ u, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
        exact hd)
  have step : ∀ k, ∃ F : ℝ → ℝ → E, Continuous (uncurry F) ∧ (∀ u, Periodic (F u) 1) ∧
      (∀ u s, ‖F u s‖ = 1) ∧ (∀ u s, ⟪v (stop k u) s, F u s⟫ = 0) ∧ F 0 = n₀ := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => n₀, hn.comp continuous_snd, fun _ => hnp, fun _ => hn1, fun u s => ?_, rfl⟩
      simpa [stop] using horth s
    | succ k ih =>
      obtain ⟨F, hF, hFp, hF1, hFo, hF0⟩ := ih
      let w : ℝ → ℝ → E := fun u s => v (stop (k + 1) u) s
      let z : ℝ → ℝ → E := fun u s => F u s - ⟪w u s, F u s⟫ • w u s
      have hz : ∀ u s, 0 < ‖z u s‖ := fun u s => by
        refine norm_pos_iff.2 fun h => ?_
        have h1 : |⟪w u s, F u s⟫| < 1 := by
          have := abs_real_inner_le_norm (w u s - v (stop k u) s) (F u s)
          rw [inner_sub_left, hFo, sub_zero, hF1, mul_one] at this
          exact this.trans_lt (hclose k u s)
        have h2 := congrArg norm (sub_eq_zero.1 h)
        rw [hF1, norm_smul, hunit, mul_one, Real.norm_eq_abs] at h2
        linarith
      have hwc : Continuous (uncurry w) :=
        hv.comp (((hstop _).comp continuous_fst).prodMk continuous_snd)
      have hzc : Continuous (uncurry z) := hF.sub ((hwc.inner hF).smul hwc)
      refine ⟨fun u s => ‖z u s‖⁻¹ • z u s,
        (hzc.norm.inv₀ fun x => (hz x.1 x.2).ne').smul hzc,
        fun u s => by simp only [z, w, hFp u s, hper _ s], fun u s => ?_, fun u s => ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hz u s).ne']
      · show ⟪w u s, ‖z u s‖⁻¹ • z u s⟫ = 0
        rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          show ‖w u s‖ = 1 from hunit _ _]
        simp
      · have e : ∀ j, stop j 0 = 0 := fun j => by
          simp only [stop, min_eq_left (zero_le_one (α := ℝ))]
          exact max_eq_left (min_le_left _ _)
        funext s
        show ‖z 0 s‖⁻¹ • z 0 s = n₀ s
        simp [z, w, e, hF0, horth, hn1]
  obtain ⟨F, hF, hFp, hF1, hFo, hF0⟩ := step (M + 1)
  refine ⟨F, hF, hFp, hF1, fun u hu s => ?_, hF0⟩
  have e : stop (M + 1) u = u := by
    simp only [stop, Nat.cast_add, Nat.cast_one, div_self (by positivity : (M : ℝ) + 1 ≠ 0),
      min_eq_left hu.2, max_eq_right hu.1]
  simpa [e] using hFo u s

/-- Unit normals given along the curves at the start are carried along a directed motion. -/
theorem IsDirectedMotion.exists_normal {ι : Type*} {H v : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsDirectedMotion H v) {n₀ : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hn : ∀ i, Continuous (n₀ i)) (hnp : ∀ i, Periodic (n₀ i) 1) (hn1 : ∀ i s, ‖n₀ i s‖ = 1)
    (horth : ∀ i s, ⟪v 0 i s, n₀ i s⟫ = 0) :
    ∃ n : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, Continuous (uncurry fun u => n u i)) ∧ (∀ u i, Periodic (n u i) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ‖n u i s‖ = 1 ∧ ⟪v u i s, n u i s⟫ = 0) ∧ n 0 = n₀ := by
  choose n hc hp h1 ho h0 using fun i => exists_normal_transport (v := fun u => v u i)
    (h.continuous_dir i) (fun u => h.periodic_dir u i) (fun u => h.norm_dir u i) (hn i) (hnp i)
    (hn1 i) (horth i)
  exact ⟨fun u i => n i u, hc, fun u i => hp i u, fun u hu i s => ⟨h1 i u s, ho i u hu s⟩,
    funext fun i => h0 i⟩

end Canon
