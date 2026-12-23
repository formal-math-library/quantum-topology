/-
The phase at the time zero of the translates of a path.
-/
import Mathlib.Topology.EMetricSpace.Lipschitz
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.LevelTime

/-!
# Phases of translates

The phase of a path on a fixed window about the time zero falls at a positive rate when the path
is translated, where its velocity and the field of the phase are near one velocity with a positive
weighted square.  Paths of bounded velocity move by translations at most at that speed, so Lipschitz
phases of their translates are jointly continuous in the parameter and the translation.

* `FarTopology.InstantonClosed.norm_timeTranslate_sub_le`: the speed of translates.
* `FarTopology.InstantonClosed.continuousOn_phase_timeTranslate`: joint continuity.
* `FarTopology.InstantonClosed.continuousOn_neckPhase_zero`: continuity of the phase at zero.
* `FarTopology.InstantonClosed.exists_mul_le_neckPhase_translate_sub`: the rate.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace NNReal
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M]

/-- **Translates of a path of bounded velocity** move at most at that speed. -/
theorem norm_timeTranslate_sub_le {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} {w : ℝ → Form M} {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ t a x, HasDerivAt (fun r => F (r, x) a) (w t a x) t)
    (hw : ∀ t a x, ‖w t a x‖ ≤ C) (s s' : ℝ) (z : ℝ × M) :
    ‖timeTranslate s F z - timeTranslate s' F z‖ ≤ C * |s - s'| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (fun r _ => (hd r a z.2).hasDerivWithinAt) (fun r _ => hw r a z.2) (mem_univ (z.1 + s'))
    (mem_univ (z.1 + s))
  simpa [Real.norm_eq_abs] using h

/-- **Phases of translates are jointly continuous**: in the parameter they are continuous at each
translation, and in the translation Lipschitz with the path. -/
theorem continuousOn_phase_timeTranslate {ℓ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ]) → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hℓ : ∀ T F G (ε : ℝ), (∀ z, ‖F z - G z‖ ≤ ε) → |ℓ T F - ℓ T G| ≤ L * ε) {S : Set ℝ}
    {F : C(ℝ × M, Fin 3 → ℍ[ℝ])} {w : ℝ → Form M}
    (hd : ∀ t a x, HasDerivAt (fun r => F (r, x) a) (w t a x) t) (hw : ∀ t a x, ‖w t a x‖ ≤ C)
    (hc : ∀ s, ContinuousOn (fun T => ℓ T (timeTranslate s F)) S) :
    ContinuousOn (fun p : ℝ × ℝ => ℓ p.1 (timeTranslate p.2 F)) (S ×ˢ univ) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith'
    (fun p : ℝ × ℝ => ℓ p.1 (timeTranslate p.2 F)) ⟨L * C, mul_nonneg hL hC⟩
    (fun T _ => LipschitzOnWith.of_dist_le_mul fun s _ s' _ => ?_) fun s _ => hc s
  rw [Real.dist_eq, Real.dist_eq]
  exact (hℓ T _ _ _ (norm_timeTranslate_sub_le hC hd hw s s')).trans_eq (mul_assoc _ _ _).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o} {ρ : ℝ → ℝ} {R K : ℝ}

/-- **The phase at zero is continuous in the parameter** along a continuous family of paths. -/
theorem continuousOn_neckPhase_zero (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    {V : ℝ → ℝ → Form M} (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2)
    (hVK : ∀ T s, |s| ≤ R → ∀ a x, ‖V T s a x‖ ≤ K) {S : Set ℝ}
    (hVT : ∀ t a x, ContinuousOn (fun T => V T t a x) S) {E : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hE : ContinuousOn E S) :
    ContinuousOn (fun T => neckPhase f ρ 1 (fun _ => V T) 0 (E T)) S := by
  intro T₁ hT₁
  simp only [neckPhase, mul_zero, zero_add]
  refine ContinuousWithinAt.mul continuousWithinAt_const ?_
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume f.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hc := (isCompact_Icc (a := -R) (b := R)).prod (isCompact_univ (X := M))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (E T₁).continuous.continuousOn
  have hloc : ∀ᶠ T in 𝓝[S] T₁, ∀ t, |t| ≤ R → ∀ i x, ‖pathForm (E T) t i x‖ ≤ |C| + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (hE T₁ hT₁) _ hc) 1 one_pos]
      with T hT t ht i x
    refine (norm_le_pi_norm _ i).trans ((norm_le_norm_add_norm_sub' _ (E T₁ (t, x))).trans
      (add_le_add ((hC _ ⟨abs_le.1 ht, mem_univ x⟩).trans (le_abs_self C)) ?_))
    rw [← dist_eq_norm, dist_comm]
    exact (hT _ ⟨abs_le.1 ht, mem_univ x⟩).le
  have hint : Integrable fun s => |ρ s| :=
    (hρ.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R)
      fun s hs => hρs s (lt_of_not_ge fun h => hs (abs_le.1 h)))).abs
  refine continuousWithinAt_of_dominated
    (bound := fun s => |ρ s| * (3 * (|C| + 1) * K * (Manifold.frameVolume f.toFun).real univ))
    (.of_forall fun T => (hρ.mul (continuous_l2Inner_family (continuous_pathForm_apply _)
      (hV T))).aestronglyMeasurable) ?_ (hint.mul_const _) (ae_of_all _ fun t => ?_)
  · filter_upwards [hloc] with T hT
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_eq_abs]
    have h := abs_mul_l2Inner_le (f := f) hρs (κ := 0) (V := V) (K := K)
      (by simpa using hVK) T s (C := |C| + 1) (u := pathForm (E T) s) (by positivity) fun h => hT s h
    simpa using h
  by_cases ht : R < |t|
  · simp only [hρs t ht, zero_mul]
    exact continuousWithinAt_const
  refine continuousWithinAt_const.mul (continuousWithinAt_of_dominated
    (bound := fun _ : M => ∑ _a : Fin 3, (|C| + 1) * K) ?_ ?_ (integrable_const _)
    (ae_of_all _ fun x => ?_))
  · exact .of_forall fun T => (continuous_finsetSum _ fun i _ =>
      (continuous_form_slice (continuous_pathForm_apply _) t i).inner
        (continuous_form_slice (hV T) t i)).aestronglyMeasurable
  · filter_upwards [hloc] with T hT
    refine ae_of_all _ fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hT t (not_lt.1 ht) i x)
      (hVK T t (not_lt.1 ht) i x) (norm_nonneg _) (by positivity))
  · exact tendsto_finsetSum _ fun i _ => (((continuous_apply i).comp
      (continuous_eval_const (t, x))).continuousAt.comp_continuousWithinAt
        (hE T₁ hT₁)).inner (hVT t i x T₁ hT₁)

/-- **The phase at zero falls under translations** at a positive rate: the velocity of the path
and the field of the phase are near the velocity `v` on the window. -/
theorem exists_mul_le_neckPhase_translate_sub (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    {v : ℝ → Form M} (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2)
    (hpos : 0 < ∫ s, ρ s * l2Inner f (v s) (v s)) :
    ∃ k η ε : ℝ, 0 < k ∧ 0 < η ∧ 0 < ε ∧
      ∀ (V : ℝ → Form M) (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) (w : ℝ → Form M),
      (∀ a, Continuous fun p : ℝ × M => V p.1 a p.2) →
      (∀ t a x, HasDerivAt (fun r => F (r, x) a) (w t a x) t) →
      (∀ t ∈ Icc (-R - 1) (R + 1), ∀ a x, ‖w t a x - v t a x‖ ≤ ε) →
      (∀ t ∈ Icc (-R) R, ∀ a x, ‖V t a x - v t a x‖ ≤ ε) →
      ∀ s ∈ Icc (-η) η, ∀ s' ∈ Icc (-η) η, s ≤ s' → k * (s' - s) ≤
        neckPhase f ρ 1 (fun _ => V) 0 (timeTranslate s F) -
          neckPhase f ρ 1 (fun _ => V) 0 (timeTranslate s' F) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume f.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set vol := (Manifold.frameVolume f.toFun).real univ
  set m := ∫ s, ρ s * l2Inner f (v s) (v s)
  obtain ⟨u, hu, huv⟩ : ∃ u : ℝ → C(M, Fin 3 → ℍ[ℝ]), Continuous u ∧ ∀ s x a, u s x a = v s a x :=
    ⟨_, (ContinuousMap.curry ⟨fun p : ℝ × M => fun a => v p.1 a p.2, continuous_pi hv⟩).continuous,
      fun _ _ _ => rfl⟩
  obtain ⟨Kv, hKv⟩ := (isCompact_Icc (a := -R - 1) (b := R + 1)).exists_bound_of_continuousOn
    hu.continuousOn
  have hint : Integrable fun s => |ρ s| :=
    (hρ.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R)
      fun s hs => hρs s (lt_of_not_ge fun h => hs (abs_le.1 h)))).abs
  set c₀ := (∫ s, |ρ s|) * (3 * (2 * (|Kv| + 1)) * vol)
  have hc₀ : 0 ≤ c₀ := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  set ε := min 1 (m / (2 * (c₀ + 1))) / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min one_pos (by positivity))
  have hεm : c₀ * (2 * ε) ≤ m / 2 := by
    rw [hεdef, mul_div_cancel₀ _ two_ne_zero]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -R - 1) (b := R + 1)).uniformContinuousOn_of_continuous
      hu.continuousOn) ε hε
  refine ⟨m / 2, min (δ / 2) 1, ε, by positivity, lt_min (by positivity) one_pos, hε,
    fun V F w hV hF hw hVv s hs s' hs' hle => ?_⟩
  set c := s' - s
  have hc : 0 ≤ c := sub_nonneg.2 hle
  have hkey : ∀ t, |ρ t * l2Inner f (pathForm (timeTranslate s' F - timeTranslate s F) t) (V t) -
      c * (ρ t * l2Inner f (v t) (v t))| ≤ |ρ t| * (3 * (2 * (|Kv| + 1) * (2 * ε) * c) * vol) := by
    intro t
    rcases lt_or_ge R |t| with ht | ht
    · simp [hρs t ht]
    have htI : t ∈ Icc (-R) R := abs_le.1 ht
    rw [mul_left_comm c, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_l2Inner_sub_mul_le
      (fun a => continuous_form_slice (continuous_pathForm_apply _) _ a)
      (continuous_form_slice hv t) (continuous_form_slice hV t) fun a x => ?_) (abs_nonneg _)
    have hvK : ‖v t a x‖ ≤ |Kv| := by
      rw [← huv t x a]
      exact ((norm_le_pi_norm _ a).trans ((u t).norm_coe_le_norm x)).trans
        ((hKv t ⟨by linarith [htI.1], by linarith [htI.2]⟩).trans (le_abs_self _))
    have hη1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
    have hd : ‖pathForm (timeTranslate s' F - timeTranslate s F) t a x - c • v t a x‖ ≤
        2 * ε * |c| := by
      have h := (convex_Icc (t + s) (t + s')).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => F (r, x) a - r • v t a x) (f' := fun r => w r a x - v t a x) (C := 2 * ε)
        (fun r _ => ((hF r a x).sub (((hasDerivAt_id r).smul_const (v t a x)).congr_deriv
          (one_smul ℝ _))).hasDerivWithinAt) (fun r hr => ?_)
        (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      · rw [Real.norm_eq_abs, show t + s' - (t + s) = c by simp only [c]; ring] at h
        refine le_of_eq_of_le (congrArg norm ?_) h
        simp only [pathForm, ContinuousMap.sub_apply, timeTranslate_apply, Pi.sub_apply, c]
        module
      · have hrt : r ∈ Icc (-R - 1) (R + 1) :=
          ⟨by linarith [hr.1, htI.1, hs.1], by linarith [hr.2, htI.2, hs'.2]⟩
        have hd' := hunif r hrt t ⟨by linarith [htI.1], by linarith [htI.2]⟩ (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hr.1, hr.2, hs.1, hs'.2, min_le_left (δ / 2) 1])
        refine (norm_sub_le_norm_sub_add_norm_sub _ (v r a x) _).trans ?_
        have h₂ := ((norm_le_pi_norm _ a).trans ((u r - u t).norm_coe_le_norm x)).trans
          (dist_eq_norm (u r) (u t) ▸ hd'.le)
        simp only [ContinuousMap.sub_apply, Pi.sub_apply, huv] at h₂
        have h₁ := hw r hrt a x
        linarith
    refine (abs_inner_sub_smul_le hd hvK ((hVv t htI a x).trans (by linarith)) ?_).trans_eq
      (by rw [abs_of_nonneg hc])
    linarith [min_le_left 1 (m / (2 * (c₀ + 1)))]
  have hiv : Integrable fun t => ρ t * l2Inner f (v t) (v t) :=
    (hρ.mul (continuous_l2Inner_family hv hv)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R) fun t ht => by
        simp [hρs t (lt_of_not_ge fun h => ht (abs_le.1 h))])
  have hid : Integrable fun t =>
      ρ t * l2Inner f (pathForm (timeTranslate s' F - timeTranslate s F) t) (V t) := by
    simpa using integrable_neckPhase (f := f) (κ := 1) (T := 0) (V := fun _ => V) hρ hρs hV
      (timeTranslate s' F - timeTranslate s F)
  have herr := norm_integral_le_of_norm_le (hint.mul_const _)
    (ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (hkey t))
  rw [integral_sub hid (hiv.const_mul _), integral_const_mul, integral_mul_const,
    Real.norm_eq_abs] at herr
  rw [← neg_sub, ← neckPhase_sub hρ hρs (V := fun _ => V) (fun _ => hV), neckPhase]
  simp only [one_mul, zero_add, neg_mul, neg_neg, mul_zero]
  have hb := (abs_le.1 herr).1
  have he : (∫ t, |ρ t|) * (3 * (2 * (|Kv| + 1) * (2 * ε) * c) * vol) = c₀ * (2 * ε) * c := by
    simp only [c₀]
    ring
  rw [he] at hb
  nlinarith [mul_le_mul_of_nonneg_right hεm hc]

end FarTopology.InstantonClosed

end
