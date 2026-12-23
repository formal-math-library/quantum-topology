/-
Bounded normal fields along cylinders over nondegenerate closed orbits.
-/
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisTangent
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeBox
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Cylinders over nondegenerate orbits

The cylinder over a nondegenerate closed orbit is isolated: bounded solutions of the linearised
equation of holomorphic curves along it are tangent. In the coordinates of the tube such a solution
is a function on the cylinder. Its norm in mean square over the circles is a convex function of the
time, and bounded, so it is constant.

## Main results

* `SeibergWitten.VortexPosition.eq_zero_of_isNondegenerate`: bounded solutions on the cylinder.
* `SeibergWitten.VortexPosition.exists_eq_of_isNormalSolution_cylinder`: bounded normal fields are
  tangent.
-/

open Complex EmbeddedContact Metric SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexPosition

/-- A function with an increasing derivative that is bounded is constant. -/
private theorem deriv_eq_zero_of_monotone {F G : ℝ → ℝ} {M : ℝ} (hF : ∀ s, HasDerivAt F (G s) s)
    (hG : Monotone G) (hM : ∀ s, ‖F s‖ ≤ M) (a : ℝ) : G a = 0 := by
  have h (s : ℝ) : G a * (s - a) ≤ F s - F a := by
    obtain hs | rfl | hs := lt_trichotomy a s
    · obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope F G hs
        (fun s _ => (hF s).continuousAt.continuousWithinAt) fun s _ => hF s
      rw [eq_div_iff (sub_pos.2 hs).ne'] at h1
      rw [← h1]
      exact mul_le_mul_of_nonneg_right (hG hc.1.le) (sub_pos.2 hs).le
    · simp
    · obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope F G hs
        (fun s _ => (hF s).continuousAt.continuousWithinAt) fun s _ => hF s
      rw [eq_div_iff (sub_pos.2 hs).ne'] at h1
      have h2 := mul_le_mul_of_nonneg_right (hG hc.2.le) (sub_pos.2 hs).le
      linarith
  by_contra h0
  have h1 := h (a + (2 * M + 1) / G a)
  rw [add_sub_cancel_left, mul_div_cancel₀ _ h0] at h1
  linarith [abs_le.1 (hM a), abs_le.1 (hM (a + (2 * M + 1) / G a))]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}

/-- **Bounded solutions on a cylinder** over a nondegenerate orbit vanish. -/
theorem eq_zero_of_isNondegenerate (hn : T.IsNondegenerate) {η : ℂ → ℂ} (hη : ContDiff ℝ ∞ η)
    (hp : ∀ x, η (x + T.period * I) = η x) {M : ℝ} (hM : ∀ x, ‖η x‖ ≤ M)
    (h : ∀ x, fderiv ℝ η x 1 + I * fderiv ℝ η x I =
      I * flow (T.rotation x.im) (T.shear x.im) (η x)) : η = 0 := by
  have hs {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
      HasDerivAt (fun s : ℝ => f (s + t * I)) (fderiv ℝ f (s + t * I) 1) s :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id (s : ℂ)).comp_ofReal.add_const (t * I))
  have ht {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
      HasDerivAt (fun t : ℝ => f (s + t * I)) (fderiv ℝ f (s + t * I) I) t := by
    have h1 := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const I).const_add (s : ℂ))
    rwa [one_mul] at h1
  have hc {f : ℂ → ℝ} (hf : Continuous f) : Continuous fun p : ℝ × ℝ => f (p.1 + p.2 * I) := by
    fun_prop
  have hd (v : ℂ) : ContDiff ℝ ∞ fun x => fderiv ℝ η x v :=
    (hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpd (x v : ℂ) : fderiv ℝ η (x + T.period * I) v = fderiv ℝ η x v := by
    rw [← fderiv_comp_add_right, funext hp]
  let ξ (x : ℂ) : ℂ := fderiv ℝ η x 1
  have hξ : ContDiff ℝ ∞ ξ := hd 1
  -- the derivative along the line is a solution, too
  have h1 (s t : ℝ) : fderiv ℝ ξ (s + t * I) 1 + I * fderiv ℝ ξ (s + t * I) I =
      I * flow (T.rotation t) (T.shear t) (ξ (s + t * I)) := by
    have h2 := (hs hξ s t).add ((hs (hd I) s t).const_mul I)
    have h3 := (((hs hη s t).const_mul (I * T.rotation t)).add
      ((hs hη s t).star.const_mul (T.shear t))).const_mul I
    have h4 := h2.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
    · have h5 : fderiv ℝ (fun x => fderiv ℝ η x I) (s + t * I) 1 = fderiv ℝ ξ (s + t * I) I := by
        have h6 := ((hη.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
          (s + t * I)).hasFDerivAt
        have h7 (v : ℂ) := (h6.clm_apply (hasFDerivAt_const v _)).fderiv
        have h8 : IsSymmSndFDerivAt ℝ η (s + t * I) := hη.contDiffAt.isSymmSndFDerivAt (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 le_top)
        simpa [h7, ξ] using h8 1 I
      rw [h5] at h4
      exact h4
    · have h4 := h (s + t * I)
      rwa [show (s + t * I : ℂ).im = t by simp] at h4
  have h2 (s t : ℝ) : ⟪η (s + t * I), fderiv ℝ ξ (s + t * I) 1⟫ = ‖ξ (s + t * I)‖ ^ 2 +
      (⟪I * η (s + t * I), fderiv ℝ ξ (s + t * I) I⟫ +
        ⟪I * fderiv ℝ η (s + t * I) I, ξ (s + t * I)⟫) := by
    have h3 := h (s + t * I)
    rw [show (s + t * I : ℂ).im = t by simp] at h3
    have h4 := h1 s t
    have h5 := congrArg re h3
    have h6 := congrArg im h3
    have h7 := congrArg re h4
    have h8 := congrArg im h4
    simp only [flow, add_re, add_im, mul_re, mul_im, I_re, I_im, conj_re, conj_im, ofReal_re,
      ofReal_im] at h5 h6 h7 h8
    rw [← real_inner_self_eq_norm_sq]
    simp only [Complex.inner, mul_re, mul_im, map_mul, I_re, I_im, conj_re, conj_im]
    linear_combination (η (s + t * I)).re * h7 + (η (s + t * I)).im * h8 -
      (ξ (s + t * I)).re * h5 - (ξ (s + t * I)).im * h6
  have h3 (a s : ℝ) : ξ (s + a * I) = 0 := by
    have hηc := hη.continuous
    have hξc := hξ.continuous
    have hdc (v : ℂ) : Continuous fun x => fderiv ℝ ξ x v :=
      ((hξ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    have h4 (s : ℝ) := SmoothDivision.hasDerivAt_intervalIntegral_of_continuous
      (F := fun s t => ‖η (s + t * I)‖ ^ 2) (F' := fun s t => 2 * ⟪η (s + t * I), ξ (s + t * I)⟫)
      (fun s t => (hs hη s t).norm_sq) (fun s => by fun_prop)
      (hc (f := fun x => 2 * ⟪η x, ξ x⟫) (by fun_prop)) a (a + T.period) s
    have h5 (s : ℝ) := SmoothDivision.hasDerivAt_intervalIntegral_of_continuous
      (F := fun s t => 2 * ⟪η (s + t * I), ξ (s + t * I)⟫) (F' := fun s t =>
        2 * (⟪η (s + t * I), fderiv ℝ ξ (s + t * I) 1⟫ + ⟪ξ (s + t * I), ξ (s + t * I)⟫))
      (fun s t => ((hs hη s t).inner ℝ (hs hξ s t)).const_mul 2) (fun s => by fun_prop)
      (hc (f := fun x => 2 * (⟪η x, fderiv ℝ ξ x 1⟫ + ⟪ξ x, ξ x⟫)) (by fun_prop)) a (a + T.period) s
    have h6 (s : ℝ) : ∫ t in a..a + T.period, 2 * (⟪η (s + t * I), fderiv ℝ ξ (s + t * I) 1⟫ +
        ⟪ξ (s + t * I), ξ (s + t * I)⟫) = ∫ t in a..a + T.period, 4 * ‖ξ (s + t * I)‖ ^ 2 := by
      have h7 (t : ℝ) := (((ht hη s t).const_mul I).inner ℝ (ht hξ s t)).const_mul 2
      have h8 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := a + T.period)
        (fun t _ => h7 t) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h9 : (s + (a + T.period : ℝ) * I : ℂ) = s + a * I + T.period * I := by
        push_cast
        ring
      rw [h9, hp, show ξ (s + a * I + T.period * I) = ξ (s + a * I) from hpd _ 1, sub_self] at h8
      rw [← sub_eq_zero, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← h8]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [h2, real_inner_self_eq_norm_sq]
      ring
    have h7 := deriv_eq_zero_of_monotone (M := M ^ 2 * |a + T.period - a|) h4
      (monotone_of_deriv_nonneg (fun s => (h5 s).differentiableAt) fun s => ?_) fun s => ?_
    · by_contra h8
      have h9 : 0 < ∫ t in a..a + T.period, 4 * ‖ξ (s + t * I)‖ ^ 2 :=
        intervalIntegral.integral_pos (lt_add_of_pos_right _ T.period_pos) (by fun_prop)
          (fun t _ => by positivity) ⟨a, ⟨le_rfl, le_add_of_nonneg_right T.period_pos.le⟩,
              by positivity⟩
      have h10 := h5 s
      rw [funext h7, h6] at h10
      exact h9.ne (h10.unique (hasDerivAt_const s 0)).symm
    · rw [(h5 s).deriv, h6]
      exact intervalIntegral.integral_nonneg (le_add_of_nonneg_right T.period_pos.le) fun t _ =>
          by positivity
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
  funext x
  have h4 := congrFun (hn (fun t : ℝ => η (x.re + t * I)) (fun t => ?_) fun t => ?_) x.im
  · rwa [re_add_im] at h4
  · have h4 := h (x.re + t * I)
    rw [show fderiv ℝ η (x.re + t * I) 1 = 0 from h3 t x.re, zero_add,
      show (x.re + t * I : ℂ).im = t by simp] at h4
    exact mul_left_cancel₀ I_ne_zero h4 ▸ ht hη x.re t
  · rw [← hp (x.re + t * I)]
    push_cast
    ring_nf

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- **Cylinders over nondegenerate orbits** do not move: bounded solutions of the linearised
equation along a surface `Z` are tangent on the cylinders in `Z`. -/
theorem exists_eq_of_isNormalSolution_cylinder
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (hn : T.IsNondegenerate) {Z : Set (ℝ × Y)} (hZ : univ ×ˢ T.orbit ⊆ Z) {V : ℝ × Y → ℍ[ℝ]}
    (hV : IsNormalSolution he v Z V) (hb : ∃ M, ∀ p, ‖V p‖ ≤ M) {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsAxisChart he v K Z Ψ J) (h0 : (Ψ 0).2 ∈ T.orbit) :
    ∃ a, boxQuaternion he Ψ 0 (a, 0) = V (Ψ 0) := by
  let η (x : ℂ) : ℂ := ⟨(V (T.lineBox (x, 0))).imJ, (V (T.lineBox (x, 0))).imK⟩
  have h1 (x : ℂ) : T.lineBox (x, 0) ∈ Z := hZ ⟨mem_univ _, (x.im, 0), rfl, rfl⟩
  have hQ (x : ℂ) := LinearTube.isBox_lineBox (he := he) hT.field_eq x.im
  have hW (t : ℝ) : IsOpen {c : ℂ × ℂ | ‖c.2‖ < T.radius ∧ |c.1.im - t| < T.period / 2} :=
    (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt ((continuous_im.comp continuous_fst).sub continuous_const).abs continuous_const)
  have h2 (x : ℂ) : ((x, 0) : ℂ × ℂ) ∈
      {c : ℂ × ℂ | ‖c.2‖ < T.radius ∧ |c.1.im - x.im| < T.period / 2} :=
    ⟨by simpa using T.radius_pos, by simpa using T.period_pos⟩
  have h3 (x : ℂ) : boxQuaternion he T.lineBox (x, 0) (⟨(V (T.lineBox (x, 0))).re,
      (V (T.lineBox (x, 0))).imI⟩, η x) = V (T.lineBox (x, 0)) := by
    rw [LinearTube.boxQuaternion_lineBox (by simpa using T.radius_pos)]
    ext <;> simp [flow, η]
  have h4 (x : ℂ) : ContDiffAt ℝ ∞ η x ∧ fderiv ℝ η x 1 + I * fderiv ℝ η x I =
      I * flow (T.rotation x.im) (T.shear x.im) (η x) := by
    obtain ⟨K, Ψ, J, g, hp, hΨ, hg⟩ := hV _ (h1 x)
    obtain ⟨h5, h6⟩ := hg.fderiv_add_eq hΨ (hQ x) (hW x.im) (fun _ _ => hv1 _) (hQ x).contDiffOn
      (fun _ => boxQuaternion_apply (hQ x)) (f := fun _ => 0) (η := η) (h2 x) hp
      (.of_forall fun _ => contDiffAt_const) (.of_forall h1)
      (.of_forall fun y => ⟨_, by simpa using h3 y⟩)
    let L : ℂ →L[ℝ] ℂ := (I * T.rotation x.im) • ContinuousLinearMap.id ℝ ℂ +
      T.shear x.im • (conjCLE : ℂ →L[ℝ] ℂ)
    have h7 : HasFDerivAt (fun z => T.lineStructure (x, z)) (L.smulRight
        ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp
          ((conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))) 0 :=
      (L.hasFDerivAt.smul_const _).const_add _
    have h8 := fderiv_planeTerm (q := (0, 0, 0)) h7 (η x, fderiv ℝ η x 1, fderiv ℝ η x I)
    refine ⟨h5.self_of_nhds, h6.trans ?_⟩
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]
    rw [h8]
    simp [LinearTube.lineStructure_apply, L, flow]
    linear_combination fderiv ℝ η x 1 * I_mul_I
  obtain ⟨M, hM⟩ := hb
  have h5 : η = 0 := eq_zero_of_isNondegenerate hn (contDiff_iff_contDiffAt.2 fun x => (h4 x).1)
    (fun x => ?_) (M := M) (fun x => ?_) fun x => (h4 x).2
  · obtain ⟨⟨t, z⟩, rfl : z = 0, hx⟩ := h0
    let x : ℂ := ⟨(Ψ 0).1, t⟩
    have hΨ : Ψ 0 = T.lineBox (x, 0) := Prod.ext rfl hx.symm
    obtain ⟨a, ha⟩ := h.exists_eq_of_graph (hQ x) (hW x.im) (f := fun _ => 0) (h2 x) hΨ
      (differentiableAt_const 0) (.of_forall h1)
      ⟨(V (T.lineBox (x, 0))).re, (V (T.lineBox (x, 0))).imI⟩
    have h6 := h3 x
    rw [h5] at h6
    exact ⟨a, by simpa [hΨ] using ha.trans (by simpa using h6)⟩
  · have h5 : T.lineBox (x + T.period * I, 0) = T.lineBox (x, 0) :=
      Prod.ext (by simp [LinearTube.lineBox]) ((T.eq_iff _ _ (by simpa using T.radius_pos)
        (by simpa using T.radius_pos)).2 ⟨rfl, -1, by simp⟩)
    simp only [η, h5]
  · refine le_trans ?_ (hM (T.lineBox (x, 0)))
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, normSq_apply, sq ‖V _‖,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [η]
    nlinarith [sq_nonneg (V (T.lineBox (x, 0))).re, sq_nonneg (V (T.lineBox (x, 0))).imI]

end SeibergWitten.VortexPosition
