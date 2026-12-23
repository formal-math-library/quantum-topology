/-
Solutions near a rigid one with the same clocks are gauge equivalent.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SliceSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.TimeSlices
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeDensity
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart

/-!
# Uniqueness near rigid solutions

For a moving one-form let a solution of the Seiberg-Witten equations on the line be isolated for
given times of some clocks.  For small changes of the equations any two solutions near it with the
same clocks are gauge equivalent.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.eventually_exists_gaugeField_eq`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open SeibergWitten (direction imQ spinorSMul)
open Real (smoothTransition)
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}

/-- The clock does not see gauge transformations. -/
private theorem curvatureMean_gaugeField_path (b : ℝ → ℝ) (η : D.Slice → Fin 3 → ℝ)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : ∀ t, IsSmoothField (z t))
    {g : ℝ → D.Slice → ℂ} (hg : ∀ t, g t ∈ gaugeGroup D.Slice) :
    curvatureMean D.isLocalFrameOn D.field b η
      (fun t => gaugeField D.isLocalFrameOn D.field (g t) (z t)) =
        curvatureMean D.isLocalFrameOn D.field b η z := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  simp only [curvatureMean, SeibergWitten.LargeField.starCurvature_gaugeField hn
    (fun q => SeibergWitten.dotProduct_direction_self D.isLocalFrameOn D.field (D.field_ne_zero q))
      (hg _) (hz _)]

/-- The one-form of a section. -/
private theorem two_smul_imPart_extendedSection {Y : Type*} (k : Extended Y) (y : Y) :
    (2 : ℝ) • imPart (extendedSection k y).fst = k.2.1 y := by
  funext i
  fin_cases i <;> simp [imPart, extendedSection_apply, SeibergWitten.imQ_imI,
    SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]

/-- The spinors of limits of pairs that are close to others do not vanish. -/
private theorem spinor_ne_zero_of_areClose {l : Filter ℝ} [l.NeBot]
    {q : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {N δ : ℝ} (hN : 0 < N)
    {v v' : ℝ → MonopoleFloer.Field D.Slice} {x : MonopoleFloer.Field D.Slice}
    (hv : ∀ t, IsSmoothField (v t)) (hv' : ∀ t, IsSmoothField (v' t))
    (hcl : ∀ t, AreClose D.isLocalFrameOn D.field (q t) N δ (v t) (v' t))
    (hx : TendsToField D.frame l v x) : x.2 ≠ 0 := by
  intro h0
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  set V := (frameVolume D.frame).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hr : 0 < 1 / (N ^ 2 * (V + 1)) := by positivity
  set r := 1 / (N ^ 2 * (V + 1))
  obtain ⟨t, ht⟩ := (hx.2 [] r hr).exists
  have h1 := integral_mono (integrable_frameVolume D.isLocalFrameOn
    ((hv' t).2.continuous.inner (hv t).2.continuous))
      (integrable_const (μ := frameVolume D.frame) (N * r)) fun q => ?_
  · rw [integral_const, smul_eq_mul] at h1
    have h2 := (div_le_iff₀ hN).1 ((hcl t).le_inner.trans h1)
    have h3 : r * (N ^ 2 * (V + 1)) = 1 := div_mul_cancel₀ 1 (by positivity)
    nlinarith [mul_pos hr (pow_pos hN 2)]
  · have h2 : ‖(v t).2 q‖ < r := by
      have h2 : ‖(v t).2 q - x.2 q‖ < r := ht q
      rwa [h0, Pi.zero_apply, sub_zero] at h2
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul ((hcl t).norm_le q).2.1 h2.le (norm_nonneg _) hN.le)

/-- One-forms are gauge invariant. -/
private theorem turnField_form (g : D.Slice → ℂ) (a : D.Slice → Fin 3 → ℝ) :
    turnField D.isLocalFrameOn D.field g (a, 0) = (a, 0) :=
  Prod.ext rfl (funext fun q => by simp [turnField, spinorSMul])

section Flow

variable {q : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  (hq : ∀ t, IsTame D.isLocalFrameOn D.field (q t)) {a : ℝ → D.Slice → Fin 3 → ℝ}
  {v : ℝ → MonopoleFloer.Field D.Slice}
  (hv : IsFlowOn D.isLocalFrameOn D.field (fun t x => (a t, 0) + q t x) univ v)
include hq hv

/-- Gauge transformations that do not depend on the time carry solutions to solutions. -/
private theorem isFlowOn_gaugeField {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    IsFlowOn D.isLocalFrameOn D.field (fun t x => (a t, 0) + q t x) univ
      fun t => gaugeField D.isLocalFrameOn D.field g (v t) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  refine hv.gaugeField D.contMDiff_field D.field_ne_zero hg fun t _ x hx => ?_
  rw [turnField_add, apply_gaugeField_of_isTame (hq t) D.field_ne_zero hn hg hx, turnField_form]

omit hq in
/-- The equation, with the one-form apart. -/
private theorem timeDeriv_eq (t : ℝ) : timeDeriv 1 v t =
    -(MonopoleFloer.gradient D.isLocalFrameOn D.field (q t) (v t) + (a t, 0)) := by
  rw [hv.2 t (mem_univ t), gradient_eq_add D.isLocalFrameOn D.field fun x => (a t, 0) + q t x,
    gradient_eq_add D.isLocalFrameOn D.field (q t)]
  abel

/-- Solutions in a moving gauge. -/
private theorem timeDeriv_gaugeField_exp_eq {β : ℝ → D.Slice → ℝ}
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => β p.1 p.2) (t : ℝ) :
    (let v' (t : ℝ) := gaugeField D.isLocalFrameOn D.field
      (fun q => Complex.exp (β t q * Complex.I)) (v t);
    timeDeriv 1 v' t = -(MonopoleFloer.gradient D.isLocalFrameOn D.field (q t) (v' t) + (a t, 0)) -
      orbitDirection D.isLocalFrameOn D.field (v' t) fun q => -deriv (fun s => β s q) t) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hg : (fun q => Complex.exp (β t q * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa using exp_mem_gaugeGroup (hβ.comp (contMDiff_const.prodMk contMDiff_id) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (β t)) 1
  have h1 := timeDeriv_gaugeField_exp D.isLocalFrameOn D.field_ne_zero hβ hv.1 t
  refine h1.trans (congrArg (· - _) ?_)
  rw [timeDeriv_eq hv, turnField_neg, turnField_add,
    gradient_gaugeField (hq t) D.field_ne_zero hn hg (isSmoothField_slice hv.1 t), turnField_form]

end Flow

variable (h : D.IsRigidLine w S b η x y z) (Q : TameFamily D.isLocalFrameOn D.field E)
  {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0)) {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ}
  (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => θ n p.1 p.2)
  (hθS : ∀ n t, S ≤ |t| → θ n t = 0)
  (hθ0 : TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0)
  {z' : Fin 2 → ℕ → ℝ → MonopoleFloer.Field D.Slice}
  (hz : ∀ i n, ∃ x' y', IsPerturbedLine D.isLocalFrameOn D.field
    (smallChange Q w (θ n) S (ε n)) x' y' (z' i n))
  (hzz : ∀ i, ∀ r > 0, ∀ᶠ n in atTop,
    IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' i n) z)
include h hε hθ hθS hθ0 hz hzz

/-- **Solutions near a rigid one** with the same clocks are gauge equivalent, for small changes of
the moving one-form. -/
theorem IsRigidLine.eventually_exists_gaugeField_eq
    (hc : ∀ n i, curvatureMean D.isLocalFrameOn D.field (b i) (η i) (z' 0 n) =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) (z' 1 n)) :
    ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice,
      ∀ t, gaugeField D.isLocalFrameOn D.field g (z' 0 n t) = z' 1 n t := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hzs := h.isMovingLine.smooth
  obtain ⟨N, hN, h1⟩ := h.exists_areClose Q
  obtain ⟨r₀, hr₀, K, hK, h2⟩ := h.isRigidWith.exists_near_le hu hu0 (fun _ _ _ => rfl) hzs
  obtain ⟨δ, hδ, h3⟩ := exists_eq_of_slices (he := he) hu hu0 hN hK
  obtain ⟨r₁, hr₁, h4⟩ := h1 δ hδ
  filter_upwards [h.eventually_exists_slices Q hε hθ hθS hθ0 hz hzz (lt_min hr₀ hr₁),
    hε.norm.eventually_le_const (show ‖(0 : E × E)‖ < r₁ / 2 by simpa using hr₁)] with
      n ⟨g, α, β, hg, hα, hβ, ha, hs⟩ hεn
  let ε' (t : ℝ) := smoothTransition (-t - S) • (ε n).1 + smoothTransition (t - S) • (ε n).2
  have hε' (t : ℝ) : ‖ε' t‖ ≤ r₁ := by
    have h5 (s : ℝ) (ε : E) : ‖smoothTransition s • ε‖ ≤ ‖ε‖ := by
      rw [norm_smul, Real.norm_of_nonneg (smoothTransition.nonneg s)]
      exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one s)
    linarith [norm_add_le (smoothTransition (-t - S) • (ε n).1)
      (smoothTransition (t - S) • (ε n).2), h5 (-t - S) (ε n).1, h5 (t - S) (ε n).2,
      norm_fst_le (ε n), norm_snd_le (ε n)]
  have hflow (i : Fin 2) : IsFlowOn D.isLocalFrameOn D.field
      (fun t x => (w t + θ n t, 0) + Q.map (ε' t) x) univ (z' i n) := by
    obtain ⟨x', y', h5⟩ := hz i n
    exact ⟨h5.smooth, fun t _ => h5.flow t⟩
  have hq (t : ℝ) := Q.isTame (ε' t)
  have hv := isFlowOn_gaugeField hq (hflow 0) (hg 0)
  have hX := isFlowOn_gaugeField hq (hflow 1) (hg 1)
  set v : ℝ → MonopoleFloer.Field D.Slice :=
    fun t => gaugeField D.isLocalFrameOn D.field (g 0) (z' 0 n t)
  set X : ℝ → MonopoleFloer.Field D.Slice :=
    fun t => gaugeField D.isLocalFrameOn D.field (g 1) (z' 1 n t)
  have hvt := timeDeriv_eq hv
  have hvt' := timeDeriv_gaugeField_exp_eq hq hX hβ
  have hgβ (t : ℝ) : (fun q => Complex.exp (β t q * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa using exp_mem_gaugeGroup (hβ.comp (contMDiff_const.prodMk contMDiff_id) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (β t)) 1
  have hv' : IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field
      (fun q => Complex.exp (β t q * Complex.I)) (X t) :=
    isSmoothFamily_gaugeField he hu hu0 hX.1 (G := fun t q => Complex.exp (β t q * Complex.I))
      ((show ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) from
        (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff hβ) fun t q =>
          Complex.norm_exp_ofReal_mul_I _
  set v' : ℝ → MonopoleFloer.Field D.Slice := fun t => gaugeField D.isLocalFrameOn D.field
      (fun q => Complex.exp (β t q * Complex.I)) (X t)
  have hcl (t : ℝ) : AreClose D.isLocalFrameOn D.field (Q.map (ε' t)) N δ (v t) (v' t) := by
    obtain ⟨-, -, g', hg', h5, h6⟩ := hs t
    exact h4 _ t _ _ (isSmoothField_slice hv.1 t) (isSmoothField_slice hv' t) (hε' t)
      ⟨g', hg', h5.trans (min_le_right _ _), h6.trans (min_le_right _ _)⟩
  have hW (i : Fin m) := isTestField_clockField (he := he) (h.contDiff_weight i)
    (h.hasCompactSupport_weight i) (h.contMDiff_test i)
  have hft {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (t : ℝ) :
      fieldInner D.frame (v' t - v t) (orbitDirection he D.field 0 f) = 0 := by
    rw [fieldInner_orbitDirection_zero, integral_const_mul, (hs t).1 f hf, mul_zero]
  have hone (t : ℝ) :
      fieldInner D.frame (v' t) (orbitDirection he D.field (v t) fun _ => 1) = 0 := by
    rw [fieldInner_orbitDirection_one, ← (hs t).2.1]
    exact integral_congr_ae (ae_of_all _ fun q => real_inner_comm _ _)
  have hclock (i : Fin m) : ∫ p : ℝ × D.Slice, ⟪clockField he (b i) (η i) p.1 p.2,
      extendedSection (fun q => -deriv (fun s => β s q) p.1, v' p.1 - v p.1) p.2⟫
        ∂(volume.prod (frameVolume D.frame)) = 0 := by
    have h5 := curvatureMean_sub he hu hu0 (h.contDiff_weight i).continuous
      (h.hasCompactSupport_weight i) (h.contMDiff_test i) hv.1 hv' (V := fun t => extendedSection
        (fun q => -deriv (fun s => β s q) t, v' t - v t)) fun t q =>
          (two_smul_imPart_extendedSection (fun q => -deriv (fun s => β s q) t, v' t - v t) q).symm
    rw [← h5, curvatureMean_gaugeField_path _ _ (isSmoothField_slice hX.1) hgβ,
      curvatureMean_gaugeField_path _ _ (isSmoothField_slice (hflow 1).1) fun _ => hg 1,
      curvatureMean_gaugeField_path _ _ (isSmoothField_slice (hflow 0).1) fun _ => hg 0, hc,
      sub_self]
  have horb (f : ℝ → D.Slice → ℝ) (hf : IsTestField univ f) (i : Fin m) : ∫ p : ℝ × D.Slice,
      ⟪clockField he (b i) (η i) p.1 p.2, orbitVariation he D.field v f p.1 p.2⟫
        ∂(volume.prod (frameVolume D.frame)) = 0 := by
    have hft (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t) :=
      hf.1.comp (contMDiff_const.prodMk contMDiff_id)
    have hgf (t : ℝ) : (fun q => Complex.exp (f t q * Complex.I)) ∈ gaugeGroup D.Slice := by
      simpa using exp_mem_gaugeGroup (hft t) 1
    have hvf : IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field
        (fun q => Complex.exp (f t q * Complex.I)) (v t) :=
      isSmoothFamily_gaugeField he hu hu0 hv.1 (G := fun t q => Complex.exp (f t q * Complex.I))
        ((show ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) from
          (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff hf.1) fun t q =>
            Complex.norm_exp_ofReal_mul_I _
    have h5 := curvatureMean_sub he hu hu0 (h.contDiff_weight i).continuous
      (h.hasCompactSupport_weight i) (h.contMDiff_test i) hv.1 hvf
        (V := orbitVariation he D.field v f) fun t q => ?_
    · rw [← h5, curvatureMean_gaugeField_path _ _ (isSmoothField_slice hv.1) hgf, sub_self]
    · rw [gaugeField_exp_fst (he := he) (hft t)]
      funext j
      simp only [orbitVariation, pathGradient_eq]
      fin_cases j <;> simp [imPart, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
        SeibergWitten.imQ_imK]
  have hdense (f : ℝ → D.Slice → ℝ) (hf : IsTestField univ f) (τ : ℝ) (hτ : τ > 0) :
      ∃ k, IsTestField univ k ∧ pathMean D.frame (fun t q => f t q -
        (pathHessian he D.field 1 (fun t q => imQ ((v t).1 q)) (fun t => (v t).2)
          (orbitVariation he D.field v k) t q).fst.re) ≤ τ := by
    obtain ⟨x', y', h5⟩ := hz 0 n
    obtain ⟨g', hg', h6⟩ := h5.exists_tendsto_atTop
    have h7 := isSmoothField_slice h5.smooth
    have hx := h5.tendsto_atBot.isSmoothField he h7
    have hy := h6.isSmoothField he h7
    have h8 := h5.tendsto_atBot.gaugeField hn (hg 0) h7 hx
    have h9 := h6.gaugeField hn (hg 0) h7 hy
    have hvs := isSmoothField_slice hv.1
    have hvs' := isSmoothField_slice hv'
    have h10 {l : Filter ℝ} [l.NeBot] {x : MonopoleFloer.Field D.Slice}
        (hx : TendsToField D.frame l v x) : x.2 ≠ 0 :=
      spinor_ne_zero_of_areClose hN hvs hvs' hcl hx
    exact exists_pathMean_sub_gaugeDirection_le hv.1 h8 h9
      ⟨isSmoothField_gaugeField (he := he) hn (hg 0) hx, h10 h8⟩
      ⟨isSmoothField_gaugeField (he := he) hn (hg 0) hy, h10 h9⟩ hf hτ
  obtain ⟨h5, h6⟩ := h3 (fun t => Q.map (ε' t)) (fun t => w t + θ n t) v v'
    (fun t q => -deriv (fun s => β s q) t) (fun i => clockField he (b i) (η i)) hq
    (fun t => (h.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_id)).add
      ((hθ n).comp (contMDiff_const.prodMk contMDiff_id))) hv.1 hv'
    (FarTopology.InstantonClosed.contMDiff_timeDeriv hβ).neg hvt hvt' hcl (fun t f hf => hft hf t)
    hone (fun i => (hW i).1.continuous) (fun i => (hW i).2.1) (h2 v α hv.1 hα fun t q =>
      ⟨(ha t q).1.trans (min_le_left _ _), (ha t q).2.1.trans (min_le_left _ _),
        (ha t q).2.2.trans (min_le_left _ _)⟩) hclock horb hdense
  have h7 (t : ℝ) : β t = β 0 := funext fun q => is_const_of_deriv_eq_zero
    ((hβ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp))
      (fun s => neg_eq_zero.1 (congrFun (congrFun h6 s) q)) t 0
  refine ⟨_, mul_mem_gaugeGroup (mul_mem_gaugeGroup (hg 0) (inv_mem_gaugeGroup (hgβ 0)))
    (inv_mem_gaugeGroup (hg 1)), fun t => ?_⟩
  rw [← gaugeField_gaugeField hu0 (inv_mem_gaugeGroup (hg 1)) (mul_mem_gaugeGroup (hg 0)
    (inv_mem_gaugeGroup (hgβ 0))), ← gaugeField_gaugeField hu0 (inv_mem_gaugeGroup (hgβ 0)) (hg 0)]
  have h8 : gaugeField D.isLocalFrameOn D.field (g 0) (z' 0 n t) = gaugeField D.isLocalFrameOn
      D.field (fun q => Complex.exp (β 0 q * Complex.I)) (X t) :=
    (congrFun h5 t).symm.trans (by simp only [v', h7 t])
  rw [h8, gaugeField_inv_gaugeField hu0 (hgβ 0), gaugeField_inv_gaugeField hu0 (hg 1)]

end FurtherProofs.MonopoleKnot.SliceDatum
