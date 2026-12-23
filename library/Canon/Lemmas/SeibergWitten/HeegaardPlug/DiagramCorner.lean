/-
The coordinates of two crossing curves of a Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The corners of a Heegaard diagram

Each curve of a Heegaard diagram has a collar with coordinates `x + i y`, in which it is given by
`y = 0`. We compare the coordinates of two collars near a point where their curves cross.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugDiagram.linearIndependent`: the directions of the two curves.
* `SeibergWitten.HeegaardPlug.IsPlugDiagram.exists_corner`: the change of the coordinates.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set Topology
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Where the curves `im z = 0` and `im (f z) = 0` cross, the distances from them control the
distance from the crossing. -/
theorem exists_eventually_norm_sq_le {f : ℂ → ℂ} {x y : ℝ} (hf : DifferentiableAt ℝ f x)
    (hx : f x = y) (h : (fderiv ℝ f x 1).im ≠ 0) : ∃ C : ℝ, ∀ᶠ z : ℂ in 𝓝 (x : ℂ),
      ‖z - x‖ ^ 2 + ‖f z - y‖ ^ 2 ≤ C * (z.im ^ 2 + (f z).im ^ 2) := by
  have h1 : HasFDerivAt (fun z : ℂ => (z.im, (f z).im))
      (imCLM.prod (imCLM.comp (fderiv ℝ f x))) x :=
    imCLM.hasFDerivAt.prodMk (imCLM.hasFDerivAt.comp (x : ℂ) hf.hasFDerivAt)
  have h2 : Function.Injective (imCLM.prod (imCLM.comp (fderiv ℝ f x))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 : v.im = 0 := congrArg Prod.fst hv
    have h4 : v = v.re • (1 : ℂ) := by
      apply Complex.ext <;> simp [h3]
    have h5 : (fderiv ℝ f x v).im = 0 := congrArg Prod.snd hv
    rw [h4, map_smul, smul_im, smul_eq_mul, mul_eq_zero, or_iff_left h] at h5
    exact Complex.ext h5 h3
  obtain ⟨c, hc⟩ := (h1.isTheta_sub (LinearMap.isClosedEmbedding_of_injective
    (f := (imCLM.prod (imCLM.comp (fderiv ℝ f x))).toLinearMap)
      (LinearMap.ker_eq_bot.2 h2)).isInducing).2.bound
  obtain ⟨c', hc'⟩ := hf.isBigO_sub.bound
  refine ⟨(1 + c' ^ 2) * c ^ 2, ?_⟩
  filter_upwards [hc, hc'] with z hz hz'
  have h3 : ‖(z.im, (f z).im) - ((x : ℂ).im, (f x).im)‖ ^ 2 ≤ z.im ^ 2 + (f z).im ^ 2 := by
    rw [hx, ofReal_im, ofReal_im, Prod.norm_def, ← sq_abs z.im, ← sq_abs (f z).im]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
    obtain ⟨h3, -⟩ | ⟨h3, -⟩ := max_cases |z.im| |(f z).im| <;> rw [h3]
    exacts [le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)]
  have h4 : ‖z - x‖ ^ 2 ≤ c ^ 2 * (z.im ^ 2 + (f z).im ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  have h5 : ‖f z - y‖ ^ 2 ≤ c' ^ 2 * ‖z - x‖ ^ 2 := by
    rw [← hx, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz' 2
  calc ‖z - x‖ ^ 2 + ‖f z - y‖ ^ 2 ≤ (1 + c' ^ 2) * ‖z - x‖ ^ 2 := by linarith
    _ ≤ (1 + c' ^ 2) * (c ^ 2 * (z.im ^ 2 + (f z).im ^ 2)) := by gcongr
    _ = _ := by ring

/-- A map that preserves areas changes the one-form `y dx` by the derivative of a function. -/
theorem exists_fderiv_eq_im_mul_re_sub {f : ℂ → ℂ} {x y ρ C : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball (x : ℂ) ρ)) (hx : f x = y)
    (hC : ∀ z ∈ ball (x : ℂ) ρ, ‖fderiv ℝ f z‖ ≤ C)
    (h : ∀ z ∈ ball (x : ℂ) ρ, (conj (fderiv ℝ f z 1) * fderiv ℝ f z I).im = 1) :
    ∃ k : ℂ → ℝ, ContDiffOn ℝ ∞ k (ball (x : ℂ) ρ) ∧ ∀ z ∈ ball (x : ℂ) ρ,
      |k z| ≤ (1 + C ^ 2) * ‖z - x‖ ^ 2 ∧
        ∀ v : ℂ, fderiv ℝ k z v = z.im * v.re - (f z).im * (fderiv ℝ f z v).re := by
  let α (z : ℂ) : ℂ →L[ℝ] ℝ := z.im • reCLM - (f z).im • reCLM.comp (fderiv ℝ f z)
  have h1 (z : ℂ) (hz : z ∈ ball (x : ℂ) ρ) : ContDiffAt ℝ ∞ f z :=
    hf.contDiffAt (isOpen_ball.mem_nhds hz)
  have h2 : ContDiffOn ℝ ∞ α (ball (x : ℂ) ρ) := fun z hz => by
    have h3 : ContDiffAt ℝ ∞ (fderiv ℝ f) z := (h1 z hz).fderiv_right (by simp)
    exact ContDiffAt.contDiffWithinAt ((imCLM.contDiff.contDiffAt.smul contDiffAt_const).sub
      ((imCLM.contDiff.contDiffAt.comp z (h1 z hz)).smul
        ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM).contDiff.contDiffAt.comp z h3)))
  have h3 (z : ℂ) (hz : z ∈ ball (x : ℂ) ρ) (u v : ℂ) : fderiv ℝ α z u v = fderiv ℝ α z v u := by
    have h4 : HasFDerivAt f (fderiv ℝ f z) z := ((h1 z hz).differentiableAt (by simp)).hasFDerivAt
    have h5 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
      (((h1 z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h6 := (imCLM.hasFDerivAt (x := z)).smul_const reCLM |>.sub
      ((imCLM.hasFDerivAt.comp z h4).smul
        ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM).hasFDerivAt.comp z h5))
    have h7 (u v : ℂ) : fderiv ℝ α z u v = u.im * v.re - ((f z).im *
        (fderiv ℝ (fderiv ℝ f) z u v).re + (fderiv ℝ f z u).im * (fderiv ℝ f z v).re) := by
      rw [show fderiv ℝ α z = _ from h6.fderiv]
      simp
    have h8 : fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ (fderiv ℝ f) z v u :=
      ((h1 z hz).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) u v
    have h9 (v : ℂ) : fderiv ℝ f z v = v.re * fderiv ℝ f z 1 + v.im * fderiv ℝ f z I := by
      have h9 : v = v.re • (1 : ℂ) + v.im • I := by simp
      conv_lhs => rw [h9, map_add, map_smul, map_smul]
      rfl
    have h10 := h z hz
    rw [h7, h7, h8, h9 u, h9 v]
    simp only [mul_im, mul_re, add_im, add_re, conj_re, conj_im, ofReal_re, ofReal_im] at h10 ⊢
    linear_combination (u.re * v.im - u.im * v.re) * h10
  obtain ⟨K, hK⟩ := (convex_ball (x : ℂ) ρ).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball (h2.differentiableOn (by simp)) h3
  have h4 (z : ℂ) (hz : z ∈ ball (x : ℂ) ρ) : HasFDerivAt (fun z => K z - K x) (α z) z :=
    (hK z hz).sub_const _
  refine ⟨fun z => K z - K x, (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).2
    ⟨fun z hz => (h4 z hz).differentiableAt.differentiableWithinAt,
      h2.congr fun z hz => (h4 z hz).fderiv⟩, fun z hz => ⟨?_, fun v => ?_⟩⟩
  · have hC' : 0 ≤ C := (norm_nonneg _).trans (hC z hz)
    have hs : closedBall (x : ℂ) ‖z - x‖ ⊆ ball (x : ℂ) ρ :=
      closedBall_subset_ball (mem_ball_iff_norm.1 hz)
    have hx' : (x : ℂ) ∈ closedBall (x : ℂ) ‖z - x‖ := mem_closedBall_self (norm_nonneg _)
    have h5 (u : ℂ) (hu : u ∈ closedBall (x : ℂ) ‖z - x‖) : ‖f u - f x‖ ≤ C * ‖u - x‖ :=
      (convex_closedBall (x : ℂ) ‖z - x‖).norm_image_sub_le_of_norm_fderiv_le
        (fun u hu => (h1 u (hs hu)).differentiableAt (by simp)) (fun u hu => hC u (hs hu)) hx' hu
    have h6 (u : ℂ) (hu : u ∈ closedBall (x : ℂ) ‖z - x‖) : ‖α u‖ ≤ (1 + C ^ 2) * ‖z - x‖ := by
      have h7 : ‖u - x‖ ≤ ‖z - x‖ := mem_closedBall_iff_norm.1 hu
      have h8 : |u.im| ≤ ‖z - x‖ := by simpa using (abs_im_le_norm (u - x)).trans h7
      have h9 : |(f u).im| ≤ C * ‖z - x‖ := by
        refine le_trans ?_ ((h5 u hu).trans (by gcongr))
        simpa [hx] using abs_im_le_norm (f u - f x)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h10 : ‖fderiv ℝ f u v‖ ≤ C * ‖v‖ :=
        (fderiv ℝ f u).le_of_opNorm_le (hC u (hs hu)) v
      calc ‖α u v‖ = |u.im * v.re - (f u).im * (fderiv ℝ f u v).re| := rfl
        _ ≤ |u.im| * |v.re| + |(f u).im| * |(fderiv ℝ f u v).re| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_sub _ _
        _ ≤ ‖z - x‖ * ‖v‖ + C * ‖z - x‖ * (C * ‖v‖) := by
          gcongr
          exacts [abs_re_le_norm v, (abs_re_le_norm _).trans h10]
        _ = (1 + C ^ 2) * ‖z - x‖ * ‖v‖ := by ring
    have h7 := (convex_closedBall (x : ℂ) ‖z - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u hu => (hK u (hs hu)).hasFDerivWithinAt) h6 hx' (mem_closedBall_iff_norm.2 le_rfl)
    rw [← Real.norm_eq_abs, sq ‖z - x‖, ← mul_assoc]
    exact h7
  · rw [(h4 z hz).fderiv]
    rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T w δ : ℝ} [RiemannSurface S]

/-- The direction of the edge of a collar is tangent to the curve. -/
theorem IsCollar.exists_eq_velocity (ha : IsCurveFamily a) {i : Fin g} {P : ℂ → S}
    (h : IsCollar (range (a i)) w δ P) (hδ : 0 < δ) (x : ℝ) : ∃ (s : Circle) (r : ℝ), r ≠ 0 ∧
      a i s = P x ∧ (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x (1 : ℂ)) = r * velocity (a i) s := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P x :=
    h.contMDiffOn.contMDiffAt (hO.mem_nhds (by simpa using hδ))
  have h2 : HasDerivAt (fun t : ℝ => (x + t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (x : ℂ)
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℂ, A = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x := ⟨_, rfl⟩
  have h3 : A = fderiv ℝ (fun z => chartAt ℂ (P x) (P z)) x := by
    refine hA.trans ((h1.mdifferentiableAt (by simp)).mfderiv.trans ?_)
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have h4 : DifferentiableAt ℝ (fun z => chartAt ℂ (P x) (P z)) x :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp (x : ℂ) h1).contDiffAt.differentiableAt
      (by simp)
  have h5 : Function.Injective A := hA ▸ h.injective_mfderiv x (by simpa using hδ)
  obtain ⟨s, hs⟩ := (h.mem_iff x (by simpa using hδ)).2 (by simp)
  have h6 : IsTangentVector (range (a i)) (P x) (A 1) := by
    refine ⟨fun t => P (x + t), by simp, fun t => (h.mem_iff _ (by simpa using hδ)).2 (by simp),
      ContinuousAt.comp_of_eq h1.continuousAt h2.continuousAt (by simp), ?_⟩
    rw [h3]
    exact h4.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  rw [← hs, CurveFamily.isTangentVector_range_iff (ha.contMDiff i) (ha.injective i)
    (ha.velocity_ne_zero i)] at h6
  obtain ⟨r, hr⟩ := h6
  refine ⟨s, r, ?_, hs, hA ▸ hr⟩
  rintro rfl
  rw [ofReal_zero, zero_mul] at hr
  exact one_ne_zero (h5 (hr.trans (map_zero A).symm))

/-- The curves of a diagram cross, in terms of their collars. -/
theorem IsPlugDiagram.linearIndependent (hD : IsPlugDiagram a b c T) (hδ : 0 < δ)
    {P P' : ℂ → S} {i j : Fin g} (hP : IsCollar (range (a i)) w δ P)
    (hP' : IsCollar (range (b j)) w δ P') {x y : ℝ} (h : P x = P' y) :
    LinearIndependent ℝ ![(show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x (1 : ℂ)),
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P' y (1 : ℂ))] := by
  obtain ⟨s, r, hr, hs, h1⟩ := hP.exists_eq_velocity hD.isCurveFamily_lower hδ x
  obtain ⟨t, r', hr', ht, h2⟩ := hP'.exists_eq_velocity hD.isCurveFamily_upper hδ y
  rw [h1, h2]
  have h3 := hD.crosses i j s t (hs.trans (h.trans ht.symm))
  refine LinearIndependent.pair_iff.2 fun k l hkl => ?_
  have h4 : l = 0 := by
    have h5 := congrArg (fun z => (conj (velocity (a i) s) * z).im) hkl
    have h6 : (conj (velocity (a i) s) * velocity (a i) s).im = 0 := by
      rw [mul_comm, mul_conj, ofReal_im]
    have h7 : conj (velocity (a i) s) * (k • (r * velocity (a i) s) +
        l • (r' * velocity (b j) t)) = (k * r : ℝ) * (conj (velocity (a i) s) * velocity (a i) s) +
          (l * r' : ℝ) * (conj (velocity (a i) s) * velocity (b j) t) := by
      simp only [real_smul]
      push_cast
      ring
    simp only [h7, add_im, im_ofReal_mul, h6, mul_zero, zero_add, zero_im] at h5
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right h3)).resolve_right hr'
  have h5 : velocity (a i) s ≠ 0 := hD.isCurveFamily_lower.velocity_ne_zero i s
  simpa [h4, hr, h5] using hkl

/-- **The corners of a diagram**: near a point of two curves, the coordinates `f` of one collar as a
function of those of the other. The sum of the distances from the curves is the distance from the
point, up to a factor. If `f` preserves areas, then the difference of the one-forms `y dx` of the
collars is the derivative of a function `k` that vanishes at the point to second order. -/
theorem IsPlugDiagram.exists_corner (hD : IsPlugDiagram a b c T) (hδ : 0 < δ) {P P' : ℂ → S}
    {i j : Fin g} (hP : IsCollar (range (a i)) w δ P) (hP' : IsCollar (range (b j)) w δ P')
    {x y : ℝ} (h : P x = P' y) : ∃ ρ > 0, ∃ C, ∃ f : ℂ → ℂ, f x = y ∧
      ContDiffOn ℝ ∞ f (ball (x : ℂ) ρ) ∧
      (∀ z ∈ ball (x : ℂ) ρ, |z.im| < δ ∧ |(f z).im| < δ ∧ P' (f z) = P z ∧
        ‖z - x‖ ^ 2 + ‖f z - y‖ ^ 2 ≤ C * (z.im ^ 2 + (f z).im ^ 2)) ∧
      ((∀ z ∈ ball (x : ℂ) ρ, (conj (fderiv ℝ f z 1) * fderiv ℝ f z I).im = 1) →
        ∃ k : ℂ → ℝ, ContDiffOn ℝ ∞ k (ball (x : ℂ) ρ) ∧ ∀ z ∈ ball (x : ℂ) ρ,
          |k z| ≤ C * ‖z - x‖ ^ 2 ∧
            ∀ v : ℂ, fderiv ℝ k z v = z.im * v.re - (f z).im * (fderiv ℝ f z v).re) := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hx : |(x : ℂ).im| < δ := by simpa using hδ
  have hy : |(y : ℂ).im| < δ := by simpa using hδ
  obtain ⟨φ, h1, h2⟩ := hP'.isLocalDiffeomorphAt hy
  let f (z : ℂ) : ℂ := φ.symm (P z)
  have hfx : f x = y := by
    change φ.symm (P x) = y
    rw [h, h2 h1]
    exact φ.left_inv h1
  have hW : IsOpen ({z : ℂ | |z.im| < δ} ∩ P ⁻¹' φ.target) :=
    hP.contMDiffOn.continuousOn.isOpen_inter_preimage hO φ.open_target
  have hfW : ContDiffOn ℝ ∞ f ({z : ℂ | |z.im| < δ} ∩ P ⁻¹' φ.target) :=
    (φ.contMDiffOn_invFun.comp (hP.contMDiffOn.mono inter_subset_left)
      inter_subset_right).contDiffOn
  have hxW : (x : ℂ) ∈ {z : ℂ | |z.im| < δ} ∩ P ⁻¹' φ.target := by
    refine ⟨hx, ?_⟩
    rw [mem_preimage, h, h2 h1]
    exact φ.map_source h1
  have hPf (z : ℂ) (hz : z ∈ {z : ℂ | |z.im| < δ} ∩ P ⁻¹' φ.target) : P' (f z) = P z :=
    (h2 (φ.map_target hz.2)).trans (φ.right_inv hz.2)
  have hf' : ContDiffAt ℝ ∞ f x := hfW.contDiffAt (hW.mem_nhds hxW)
  have h3 : (fderiv ℝ f x 1).im ≠ 0 := by
    intro h4
    have h5 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P' (f x) := by
      rw [hfx]
      exact (hP'.contMDiffOn.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
    have h6 : P' ∘ f =ᶠ[𝓝 (x : ℂ)] P := (hW.eventually_mem hxW).mono hPf
    have h7 := h6.mfderiv_eq.symm.trans (mfderiv_comp (x : ℂ) h5
      (hf'.differentiableAt (by simp)).mdifferentiableAt)
    obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℂ, A = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P' y := ⟨_, rfl⟩
    have h8 : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x (1 : ℂ)) = A (fderiv ℝ f x 1) := by
      rw [h7, mfderiv_eq_fderiv, hfx, hA]
      rfl
    have h9 : fderiv ℝ f x 1 = (fderiv ℝ f x 1).re • (1 : ℂ) := by
      apply Complex.ext <;> simp [h4]
    have h10 := hD.linearIndependent hδ hP hP' h
    rw [h8, h9, map_smul, ← hA] at h10
    refine one_ne_zero (LinearIndependent.pair_iff.1 h10 1 (-(fderiv ℝ f x 1).re) ?_).1
    rw [one_smul, neg_smul]
    exact add_neg_cancel _
  obtain ⟨C₀, hC₀⟩ := exists_eventually_norm_sq_le (hf'.differentiableAt (by simp)) hfx h3
  have h4 : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), |(f z).im| < δ :=
    hf'.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rwa [hfx]))
  have h5 : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), ‖fderiv ℝ f z‖ < ‖fderiv ℝ f x‖ + 1 :=
    (hf'.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt continuousAt_const
      (lt_add_one _)
  obtain ⟨ρ, hρ, h6⟩ := eventually_nhds_iff_ball.1
    (((hW.eventually_mem hxW).and h4).and (hC₀.and h5))
  refine ⟨ρ, hρ, max C₀ (1 + (‖fderiv ℝ f x‖ + 1) ^ 2), f, hfx,
    hfW.mono fun z hz => (h6 z hz).1.1, fun z hz => ⟨(h6 z hz).1.1.1, (h6 z hz).1.2,
      hPf z (h6 z hz).1.1, (h6 z hz).2.1.trans ?_⟩, fun h7 => ?_⟩
  · gcongr
    exact le_max_left _ _
  · obtain ⟨k, hk, h8⟩ := exists_fderiv_eq_im_mul_re_sub (hfW.mono fun z hz => (h6 z hz).1.1) hfx
      (fun z hz => (h6 z hz).2.2.le) h7
    refine ⟨k, hk, fun z hz => ⟨(h8 z hz).1.trans ?_, (h8 z hz).2⟩⟩
    gcongr
    exact le_max_right _ _

end SeibergWitten.HeegaardPlug

end
