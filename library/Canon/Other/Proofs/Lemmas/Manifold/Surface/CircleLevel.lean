import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Region
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.Chart
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelCircles
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Level circles of maps to the circle

A map of a closed oriented surface to the circle without real lift is made smooth, and a regular
level of it is a finite family of circles. If each of them separated the surface, the angle off
the level, corrected by the numbers of circles on whose upper side a point lies, would be a lift.

## Main results

* `Canon.exists_smooth_circleMap`: the smooth map with `1` as regular value;
* `Canon.exists_fibreCurves`: the circles of a regular level;
* `Canon.exists_nonseparating_curve_of_no_lift`: one of the circles does not separate.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon

variable (S : ClosedOrientedManifold 2)

instance : SecondCountableTopology S.carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier

/-- A map to the circle without lift gives a smooth one without lift for which `1` is a regular
value and is not the value at a given point. -/
theorem exists_smooth_circleMap (q : S.carrier) (f : C(S.carrier, Circle))
    (hf : ¬∃ θ : C(S.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x) :
    ∃ w : S.carrier → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ w ∧ (∀ x, ‖w x‖ = 1) ∧ w q ≠ 1 ∧
      (¬∃ θ : C(S.carrier, ℝ), ∀ x, (Circle.exp (θ x) : ℂ) = w x) ∧
      ∀ x, w x = 1 → mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) x ≠ 0 := by
  obtain ⟨h, hh, -⟩ := (continuous_subtype_val.comp f.continuous).exists_contMDiff_approx
    (𝓡 2) (⊤ : ℕ∞) (continuous_const (y := (1 / 2 : ℝ))) fun _ => by norm_num
  have hclose : ∀ x, ‖h x - (f x : ℂ)‖ < 1 / 2 := fun x => by
    have h1 := hh x
    rw [dist_eq_norm] at h1
    exact h1
  have hre : ∀ x, 0 < (h x * conj (f x : ℂ)).re := fun x => by
    have h1 : ‖h x * conj (f x : ℂ) - 1‖ < 1 / 2 := by
      rw [show h x * conj (f x : ℂ) - 1 = (h x - f x) * conj (f x : ℂ) by
        rw [sub_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num,
        norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
      exact hclose x
    have h2 := (Complex.abs_re_le_norm _).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith
  have hne : ∀ x, h x ≠ 0 := fun x h0 => by simpa [h0] using hre x
  set g : S.carrier → ℂ := fun x => ((‖h x‖⁻¹ : ℝ) : ℂ) * h x with hg
  have hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g := fun x =>
    (((((contDiffAt_norm ℝ (hne x)).inv (norm_ne_zero_iff.2 (hne x)) :
      ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹) (h x)).continuousLinearMap_comp
      Complex.ofRealCLM).mul contDiffAt_id).contMDiffAt.comp x (h.contMDiff x))
  have hg1 : ∀ x, ‖g x‖ = 1 := fun x => by simp [hg, hne x]
  have hgre : ∀ x, 0 < (g x * conj (f x : ℂ)).re := fun x => by
    rw [hg, mul_assoc, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne x))) (hre x)
  -- a regular height avoiding the point
  obtain ⟨σ, hσ1, hσq⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * (g q).im ≤ 0 := by
    rcases le_total (g q).im 0 with h' | h'
    exacts [⟨1, one_pow 2, by rwa [one_mul]⟩, ⟨-1, by norm_num, by linarith⟩]
  obtain ⟨t, ⟨ht0, ht1⟩, htreg⟩ := exists_regularValue (f := fun x => σ * (g x).im)
    (contMDiff_const.mul (Complex.imCLM.contDiff.contMDiff.comp hgs))
  have hs : (σ * t) ^ 2 < 1 := by rw [mul_pow, hσ1, one_mul]; nlinarith
  set c : ℂ := ⟨√(1 - (σ * t) ^ 2), σ * t⟩ with hc
  have hcn : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    simp only [hc]
    rw [Real.mul_self_sqrt (by linarith)]
    ring
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hcn]; norm_num
  set w : S.carrier → ℂ := fun x => g x * conj c with hw
  have hwg : ∀ x, g x = w x * c := fun x => by
    rw [hw]; rw [mul_assoc, mul_comm _ c, hcc, mul_one]
  have hws : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ w :=
    ((contDiff_id (𝕜 := ℝ) (E := ℂ)).mul contDiff_const).contMDiff.comp hgs
  have hw1 : ∀ x, ‖w x‖ = 1 := fun x => by simp [hw, hg1 x, hcn]
  have heq : ∀ x, w x = 1 → σ * (g x).im = t := fun x hx => by
    rw [hwg x, hx, one_mul]
    simp only [hc]
    rw [← mul_assoc, ← sq, hσ1, one_mul]
  refine ⟨w, hws, hw1, fun hq => ?_, fun ⟨θ, hθ⟩ => hf ?_, fun x hx h0 => ?_⟩
  · have := heq q hq
    linarith
  · have hcont : Continuous fun x => Complex.arg (g x * conj (f x : ℂ)) := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      exact (Complex.continuousAt_arg (Or.inl (hgre x))).comp
        (f := fun x => g x * conj (f x : ℂ)) (hgs.continuous.mul
          (Complex.continuous_conj.comp (continuous_subtype_val.comp f.continuous))).continuousAt
    refine ⟨⟨fun x => θ x + Complex.arg c - Complex.arg (g x * conj (f x : ℂ)), by fun_prop⟩,
      fun x => Circle.ext ?_⟩
    have ha : ∀ z : ℂ, ‖z‖ = 1 → (Circle.exp (Complex.arg z) : ℂ) = z := fun z hz => by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz, Complex.ofReal_one, one_mul]
      exact Circle.coe_exp _
    show (Circle.exp (θ x + Complex.arg c - _) : ℂ) = _
    rw [Circle.exp_sub, Circle.exp_add, Circle.coe_div, Circle.coe_mul, hθ, ha c hcn, ← hwg,
      ha _ (by rw [norm_mul, Complex.norm_conj, hg1 x, one_mul]; exact Circle.norm_coe _),
      div_eq_iff (fun hz => by simpa [hz] using hgre x),
      mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  · obtain ⟨z, hxz, hz⟩ := htreg x (heq x hx)
    set e := chartAt (EuclideanSpace ℝ (Fin 2)) z
    set p := e x
    have hp : e.symm p = x := e.left_inv hxz
    have hpt : p ∈ e.target := e.map_source hxz
    set G : EuclideanSpace ℝ (Fin 2) → ℂ := fun y => w (e.symm y) with hG
    have hGd : ContDiffAt ℝ ∞ G p := (contMDiffOn_iff_contDiffOn.1
      (hws.comp_contMDiffOn contMDiffOn_chart_symm)).contDiffAt (e.open_target.mem_nhds hpt)
    have hGf := (hGd.differentiableAt (by simp)).hasFDerivAt
    have hre0 : Complex.reCLM.comp (fderiv ℝ G p) = 0 := by
      refine IsLocalMax.hasFDerivAt_eq_zero (f := fun y => (G y).re) (a := p) ?_
        (Complex.reCLM.hasFDerivAt.comp p hGf)
      refine .of_forall fun y => ?_
      show (G y).re ≤ (G p).re
      rw [show G p = 1 by rw [hG]; simp [hp, hx]]
      exact (Complex.re_le_norm _).trans_eq (hw1 _)
    have him0 : Complex.imCLM.comp (fderiv ℝ G p) = 0 := by
      have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm p :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas _ z) hpt
      have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) (e.symm p)
          (mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) (e.symm p)) :=
        ((Complex.imCLM.contDiff.contMDiff.comp hws).mdifferentiable (by simp) _).hasMFDerivAt
      rw [hp, h0, ← hp] at h2
      have h3 := h2.comp p h1.hasMFDerivAt
      refine (Complex.imCLM.hasFDerivAt.comp p hGf).unique ?_
      refine (hasMFDerivAt_iff_hasFDerivAt.1 h3).congr_fderiv ?_
      ext v
      rfl
    have hzero : fderiv ℝ G p = 0 := ContinuousLinearMap.ext fun v =>
      Complex.ext (DFunLike.congr_fun hre0 v) (DFunLike.congr_fun him0 v)
    refine hz ?_
    have heq' : (fun x => σ * (g x).im) ∘ e.symm = fun y => σ * (G y * c).im :=
      funext fun y => by simp only [comp_apply, hG, ← hwg]
    rw [heq']
    have hF := (Complex.imCLM.hasFDerivAt.comp p (hGf.mul_const c)).const_mul σ
    refine hF.fderiv.trans ?_
    rw [hzero]
    ext v
    simp

/-- Near a point of the regular level `1` the surface is a plane on which the level is the real
axis, with the imaginary part positive above it. -/
theorem exists_circleLevel_chart {w : S.carrier → ℂ} (hws : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ w)
    {x : S.carrier} (hx : w x = 1) (hreg : mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) x ≠ 0)
    {O : Set S.carrier} (hO : O ∈ 𝓝 x) :
    ∃ η : ℂ → S.carrier, IsOpenEmbedding η ∧ η 0 = x ∧ range η ⊆ O ∧
      ∀ z, ∃ c > (0 : ℝ), (w (η z)).im = c * z.im := by
  obtain ⟨e, he, heO⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) x
    BoundarylessManifold.isInteriorPoint hO
  have hu := (Complex.imCLM.contDiff.contMDiff (n := ∞)).comp hws
  have hd : fderiv ℝ (fun z => (w (e z)).im) 0 ≠ 0 := by
    intro h0
    refine hreg ?_
    set D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := differential 𝓘(ℝ, ℂ) (𝓡 2) e 0
    have hD : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank ℝ ℂ = finrank ℝ (EuclideanSpace ℝ (Fin 2)) by
        simp [Complex.finrank_real_complex])).1
      (show Injective D.toLinearMap from he.injective_mfderiv 0)
    have h2 := mfderiv_comp (0 : ℂ) (hu.mdifferentiable (by simp) (e 0))
      (he.contMDiff.mdifferentiable (by simp) 0)
    rw [mfderiv_eq_fderiv] at h2
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := hD v
    have h3 := DFunLike.congr_fun (h2.symm.trans h0) u
    rw [he.apply_zero] at h3
    exact h3
  obtain ⟨χ, hχ, hχ0, hχc⟩ := exists_straighten (f := fun z => (w (e z)).im)
    ((hu.comp he.contMDiff).contDiff) (by simp [he.apply_zero, hx]) hd
  exact ⟨e ∘ χ, he.isOpenEmbedding.comp
    (.of_continuous_injective_isOpenMap hχ.contDiff.continuous hχ.injective hχ.isOpenMap),
    by rw [comp_apply, hχ0, he.apply_zero], (range_comp_subset_range _ _).trans heO, hχc⟩

/-- A regular fibre of a smooth map of norm one is a finite family of disjoint simple closed
curves. -/
theorem exists_fibreCurves {w : S.carrier → ℂ} (hws : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ w)
    (hw1 : ∀ x, ‖w x‖ = 1)
    (hreg : ∀ x, w x = 1 → mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) x ≠ 0) :
    ∃ (n : ℕ) (γ : Fin n → SimpleClosedCurve (𝓡 2) S.carrier),
      (∀ i k y, y ∈ (γ i).range → y ∈ (γ k).range → i = k) ∧
      ∀ y, w y = 1 ↔ ∃ i, y ∈ (γ i).range := by
  have hwc := hws.continuous
  let M : TopologicalSpace.Opens S.carrier :=
    ⟨{x | 0 < (w x).re}, isOpen_lt continuous_const (Complex.continuous_re.comp hwc)⟩
  have hone : ∀ y, 0 < (w y).re → (w y).im = 0 → w y = 1 := fun y h1 h2 => by
    refine Complex.ext ?_ h2
    have h := hw1 y
    rw [Complex.norm_def, Complex.normSq_apply, h2, mul_zero, add_zero,
      Real.sqrt_mul_self h1.le] at h
    exact h
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun y => (w y).im :=
    (Complex.imCLM.contDiff.contMDiff (n := ∞)).comp hws
  have hdiff : ∀ x : M, differential (𝓡 2) 𝓘(ℝ) (fun y : M => (w y).im) x =
      (differential (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) x).comp
        (differential (𝓡 2) (𝓡 2) (Subtype.val : M → S.carrier) x) := fun x =>
    differential_comp (g := fun y => (w y).im) (f := (Subtype.val : M → S.carrier))
      (hu.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x)
  have hregM : ∀ x : M, (w x).im = 0 → ¬IsCriticalPoint (𝓡 2) (fun y : M => (w y).im) x := by
    rintro x hx ⟨-, h0⟩
    refine hreg x (hone x x.2 hx) ?_
    show differential (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) x = 0
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := (ManifoldOrientation.bijective_differential_val (I := 𝓡 2) M x).2 v
    exact DFunLike.congr_fun ((hdiff x).symm.trans h0) u
  have hcomp : IsCompact ((fun y : M => (w y).im) ⁻¹' {(0 : ℝ)}) := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    refine IsClosed.isCompact ?_
    convert isClosed_eq hwc continuous_const (g := fun _ => (1 : ℂ)) using 1
    refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hone x x.2 hx
    · have hy' : w y = 1 := hy
      exact ⟨⟨y, by simp [M, hy']⟩, by simp [hy'], rfl⟩
  have : LocallyCompactSpace S.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : LocallyCompactSpace M := M.isOpen.locallyCompactSpace
  obtain ⟨n, j, hj, hjinj, hjc, hjsurj, hjor⟩ :=
    TQFT.exists_levelCircles finrank_euclideanSpace_fin (S.orientation.restrict M)
      (hu.comp contMDiff_subtype_val) hcomp (fun _ _ => BoundarylessManifold.isInteriorPoint) hregM
  -- the circles as curves
  have hscale : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * π * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  let γ : Fin n → SimpleClosedCurve (𝓡 2) S.carrier := fun i =>
    { toFun := fun t => (j i (Circle.exp (2 * π * t))).1
      contMDiff_toFun := contMDiff_subtype_val.comp ((hj i).comp hscale)
      periodic := fun t => by
        show (j i (Circle.exp (2 * π * (t + 1)))).1 = (j i (Circle.exp (2 * π * t))).1
        rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
      injective_mod := fun s t h => by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
          (congrArg Prod.snd (hjinj (a₁ := (i, _)) (a₂ := (i, _)) (Subtype.ext h)))
        refine ⟨-k, ?_⟩
        have : 2 * π * (t + k - s) = 0 := by rw [mul_sub, mul_add, hk]; ring
        push_cast
        linarith [(mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne']
      immersion := fun t => by
        set s := 2 * π * t
        have hz : (w (j i (Circle.exp s))).im = 0 := hjc i _
        obtain ⟨u, hu0⟩ : ∃ u, 0 < differential (𝓡 2) 𝓘(ℝ) (fun y : M => (w y).im)
            (j i (Circle.exp s)) u := by
          by_contra! hle
          refine hregM _ hz ⟨(hu.comp contMDiff_subtype_val).mdifferentiable (by simp) _, ?_⟩
          show differential (𝓡 2) 𝓘(ℝ) (fun y : M => (w y).im) (j i (Circle.exp s)) = 0
          refine ContinuousLinearMap.ext fun v => ?_
          have h1 := hle v
          have h2 := hle (-v)
          rw [map_neg] at h2
          exact le_antisymm h1 (neg_nonpos.1 h2)
        have hbij := (hjor i s u hu0).bijective
        set v : EuclideanSpace ℝ (Fin 2) :=
          differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) s 1
        have hv : v ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.fst
          (hbij.1 (a₁ := ((1, 0) : ℝ × ℝ)) (a₂ := 0)
            (show TQFT.planeMap v u (1, 0) = TQFT.planeMap v u 0 by simp [h0])))
        have hsc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * π * t) t
            ((2 * π) • ContinuousLinearMap.id ℝ ℝ) :=
          ((hasFDerivAt_id t).const_mul (2 * π)).hasMFDerivAt
        have hj' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) s :=
          ((hj i).comp contMDiff_circleExp).mdifferentiable (by simp) s
        have hd := ((contMDiff_subtype_val (I := 𝓡 2) (U := M)).mdifferentiable (n := ∞)
          (by simp) (j i (Circle.exp s))).hasMFDerivAt.comp t (hj'.hasMFDerivAt.comp t hsc)
        show mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
          (Subtype.val ∘ (fun t => j i (Circle.exp t)) ∘ fun t : ℝ => 2 * π * t) t 1 ≠ 0
        rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
          (Subtype.val ∘ (fun t => j i (Circle.exp t)) ∘ fun t : ℝ => 2 * π * t) t = _
            from hd.mfderiv]
        intro h0
        have h1 : differential (𝓡 2) (𝓡 2) (Subtype.val : M → S.carrier) (j i (Circle.exp s))
            ((2 * π) • v) = 0 := by
          rw [show (2 * π) • v = differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) s
            ((2 * π) • (1 : ℝ)) from (map_smul _ _ _).symm]
          exact h0
        exact smul_ne_zero Real.two_pi_pos.ne' hv
          ((ManifoldOrientation.bijective_differential_val (I := 𝓡 2) M _).1
            (h1.trans (map_zero _).symm)) }
  set L : Fin n → Set S.carrier := fun i => (γ i).range
  have hL : ∀ i y, y ∈ L i ↔ ∃ z, (j i z).1 = y := fun i y => by
    refine ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨z, hz⟩ => ?_⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨s / (2 * π), ?_⟩
    show (j i (Circle.exp (2 * π * (s / (2 * π))))).1 = y
    rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hL1 : ∀ i y, y ∈ L i → w y = 1 := fun i y hy => by
    obtain ⟨z, rfl⟩ := (hL i y).1 hy
    exact hone _ (j i z).2 (hjc i z)
  have hLdis : ∀ i k y, y ∈ L i → y ∈ L k → i = k := fun i k y hi hk => by
    obtain ⟨z, rfl⟩ := (hL i y).1 hi
    obtain ⟨z', hz'⟩ := (hL k _).1 hk
    exact (congrArg Prod.fst (hjinj (a₁ := (k, z')) (a₂ := (i, z)) (Subtype.ext hz'))).symm
  have hLcov : ∀ y, w y = 1 → ∃ i, y ∈ L i := fun y hy => by
    obtain ⟨i, z, hz⟩ := hjsurj ⟨y, by simp [M, hy]⟩ (by simp [hy])
    exact ⟨i, (hL i y).2 ⟨z, congrArg Subtype.val hz⟩⟩
  exact ⟨n, γ, hLdis, fun y => ⟨hLcov y, fun ⟨i, hi⟩ => hL1 i y hi⟩⟩

/-- A map to the circle without lift gives a circle off a given point which does not separate. -/
theorem exists_nonseparating_curve_of_no_lift [ConnectedSpace S.carrier] (q : S.carrier)
    (f : C(S.carrier, Circle)) (hf : ¬∃ θ : C(S.carrier, ℝ), ∀ x, Circle.exp (θ x) = f x) :
    ∃ γ : SimpleClosedCurve (𝓡 2) S.carrier, q ∉ γ.range ∧ IsPreconnected γ.rangeᶜ := by
  obtain ⟨w, hws, hw1, hwq, hno, hreg⟩ := exists_smooth_circleMap S q f hf
  have hwc := hws.continuous
  have hone : ∀ y, 0 < (w y).re → (w y).im = 0 → w y = 1 := fun y h1 h2 => by
    refine Complex.ext ?_ h2
    have h := hw1 y
    rw [Complex.norm_def, Complex.normSq_apply, h2, mul_zero, add_zero,
      Real.sqrt_mul_self h1.le] at h
    exact h
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun y => (w y).im :=
    (Complex.imCLM.contDiff.contMDiff (n := ∞)).comp hws
  obtain ⟨n, γ, hLdis, hLw⟩ := exists_fibreCurves S hws hw1 hreg
  set L : Fin n → Set S.carrier := fun i => (γ i).range
  have hL1 : ∀ i y, y ∈ L i → w y = 1 := fun i y hy => (hLw y).2 ⟨i, hy⟩
  have hLcl : ∀ i, IsClosed (L i) := fun i => by
    rw [show L i = (γ i).toFun '' Icc 0 (0 + 1) from ((γ i).periodic.image_Icc one_pos 0).symm]
    exact (isCompact_Icc.image (γ i).contMDiff_toFun.continuous).isClosed
  have hLcov : ∀ y, w y = 1 → ∃ i, y ∈ L i := fun y hy => (hLw y).1 hy
  by_contra! hsep
  have hq : ∀ i, q ∉ L i := fun i h => hwq (hL1 i q h)
  -- charts along the circles
  have hchart : ∀ i, ∀ x ∈ L i, ∀ᶠ y in 𝓝 x, (0 < (w y).re ∧ ∀ k, y ∈ L k → k = i) := by
    intro i x hx
    refine ((Complex.continuous_re.comp hwc).continuousAt.eventually_const_lt
      (show (0 : ℝ) < (w x).re by simp [hL1 i x hx])).and (eventually_all.2 fun k => ?_)
    by_cases hk : k = i
    · exact .of_forall fun y _ => hk
    · exact eventually_of_mem ((hLcl k).isOpen_compl.mem_nhds fun h => hk (hLdis k i x h hx))
        fun y hy h => absurd h hy
  -- upper and lower sides
  have hside : ∀ i, ∃ A B : Set S.carrier, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = (L i)ᶜ ∧
      ∀ x ∈ L i, (∀ᶠ y in 𝓝 x, 0 < (w y).im → y ∈ A) ∧ ∀ᶠ y in 𝓝 x, (w y).im < 0 → y ∈ B := by
    intro i
    obtain ⟨u, v, hu', hv', hsub, ⟨a, ha⟩, ⟨b, hb⟩, huv⟩ : ∃ u v : Set S.carrier, IsOpen u ∧
        IsOpen v ∧ (L i)ᶜ ⊆ u ∪ v ∧ ((L i)ᶜ ∩ u).Nonempty ∧ ((L i)ᶜ ∩ v).Nonempty ∧
        ¬((L i)ᶜ ∩ (u ∩ v)).Nonempty := by
      simpa [IsPreconnected, and_assoc] using hsep (γ i) (hq i)
    set A := (L i)ᶜ ∩ u
    set B := (L i)ᶜ ∩ v
    have hA : IsOpen A := (hLcl i).isOpen_compl.inter hu'
    have hB : IsOpen B := (hLcl i).isOpen_compl.inter hv'
    have hdis : Disjoint A B := disjoint_left.2 fun y h1 h2 => huv ⟨y, h1.1, h1.2, h2.2⟩
    have hun : A ∪ B = (L i)ᶜ := by
      rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
    -- each side lies in one of the parts near a point of the circle
    have hloc : ∀ (P : ℝ → Prop) (H : Set ℂ), IsPreconnected H → (0 : ℂ) ∈ closure H →
        (∀ z : ℂ, z ∈ H ↔ P z.im) → ¬P 0 → (∀ c > (0 : ℝ), ∀ r, P (c * r) ↔ P r) →
        ∀ x ∈ L i, (∀ᶠ y in 𝓝 x, P (w y).im → y ∈ A) ≠ ∀ᶠ y in 𝓝 x, P (w y).im → y ∈ B := by
      intro P H hH h0H hHP hP0 hPc x hx
      obtain ⟨η, hη, hη0, hηO, hηc⟩ := exists_circleLevel_chart S hws (hL1 i x hx)
        (hreg x (hL1 i x hx)) (hchart i x hx)
      have hmem : ∀ z ∈ H, η z ∈ (L i)ᶜ ∧ P (w (η z)).im := fun z hz => by
        obtain ⟨c, hc, hcz⟩ := hηc z
        have hP : P (w (η z)).im := by rw [hcz, hPc c hc]; exact (hHP z).1 hz
        exact ⟨fun h => hP0 (by simpa [hL1 i _ h] using hP), hP⟩
      have hne : ∀ T ∈ 𝓝 x, ∃ z ∈ H, η z ∈ T := fun T hT => by
        rw [← hη0] at hT
        obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 h0H _ (hη.continuous.continuousAt hT)
        exact ⟨z, hz2, hz1⟩
      have hin : η '' H ⊆ A ∨ η '' H ⊆ B := by
        refine (hH.image η hη.continuous.continuousOn).subset_or_subset hA hB hdis ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [hun]
        exact (hmem z hz).1
      have hev : ∀ T, η '' H ⊆ T → ∀ᶠ y in 𝓝 x, P (w y).im → y ∈ T := fun T hT => by
        filter_upwards [hη0 ▸ hη.isOpen_range.mem_nhds (mem_range_self 0)] with y hy hP
        obtain ⟨z, rfl⟩ := hy
        obtain ⟨c, hc, hcz⟩ := hηc z
        rw [hcz, hPc c hc] at hP
        exact hT ⟨z, (hHP z).2 hP, rfl⟩
      intro heq
      have hboth : (∀ᶠ y in 𝓝 x, P (w y).im → y ∈ A) ∧ ∀ᶠ y in 𝓝 x, P (w y).im → y ∈ B := by
        rcases hin with h | h
        exacts [⟨hev A h, heq ▸ hev A h⟩, ⟨heq ▸ hev B h, hev B h⟩]
      obtain ⟨z, hz, hzA, hzB⟩ := hne _ (hboth.1.and hboth.2)
      exact disjoint_left.1 hdis (hzA (hmem z hz).2) (hzB (hmem z hz).2)
    have hup := hloc (0 < ·) {z | 0 < z.im} ((convex_halfSpace_im_gt 0).isPreconnected)
      (by rw [Complex.closure_setOfPred_lt_im]; exact le_refl (0 : ℝ))
      (fun _ => Iff.rfl) (lt_irrefl _)
      fun c hc r => mul_pos_iff_of_pos_left hc
    have hdown := hloc (· < 0) {z | z.im < 0} ((convex_halfSpace_im_lt 0).isPreconnected)
      (by rw [Complex.closure_setOfPred_im_lt]; exact le_refl (0 : ℝ))
      (fun _ => Iff.rfl) (lt_irrefl _)
      fun c hc r => smul_neg_iff_of_pos_left hc
    -- the choice is constant along the circle
    have hconst : ∀ P : ℝ → Prop, (∀ x ∈ L i,
        (∀ᶠ y in 𝓝 x, P (w y).im → y ∈ A) ≠ ∀ᶠ y in 𝓝 x, P (w y).im → y ∈ B) →
        (∀ x ∈ L i, ∀ᶠ y in 𝓝 x, P (w y).im → y ∈ A) ∨
          ∀ x ∈ L i, ∀ᶠ y in 𝓝 x, P (w y).im → y ∈ B := by
      intro P hP
      have hU : ∀ T : Set S.carrier, IsOpen {x | ∀ᶠ y in 𝓝 x, P (w y).im → y ∈ T} := fun T =>
        isOpen_setOfPred_eventually_nhds
      have hcon : IsPreconnected (L i) :=
        isPreconnected_range ((γ i).contMDiff_toFun.continuous)
      refine (isPreconnected_iff_subset_of_disjoint.1 hcon) _ _ (hU A) (hU B) ?_ ?_
      · intro x hx
        by_contra h
        exact hP x hx (propext ⟨fun h' => absurd (Or.inl h') h, fun h' => absurd (Or.inr h') h⟩)
      · refine eq_empty_of_forall_notMem fun x ⟨hx, h1, h2⟩ => hP x hx ?_
        exact propext ⟨fun _ => h2, fun _ => h1⟩
    have hnot : ∀ T T' : Set S.carrier, IsOpen T → IsOpen T' → T'.Nonempty → Disjoint T T' →
        T ∪ T' = (L i)ᶜ → ¬∀ x ∈ L i, (∀ᶠ y in 𝓝 x, 0 < (w y).im → y ∈ T) ∧
          ∀ᶠ y in 𝓝 x, (w y).im < 0 → y ∈ T := by
      intro T T' hT hT' hne hd hTT h
      have hop : IsOpen (T ∪ L i) := isOpen_iff_mem_nhds.2 fun x hx => by
        rcases hx with hx | hx
        · exact mem_of_superset (hT.mem_nhds hx) subset_union_left
        filter_upwards [(h x hx).1, (h x hx).2, hchart i x hx] with y h1 h2 h3
        rcases lt_trichotomy (w y).im 0 with hy | hy | hy
        · exact Or.inl (h2 hy)
        · obtain ⟨k, hk⟩ := hLcov y (hone y h3.1 hy)
          exact Or.inr (h3.2 k hk ▸ hk)
        · exact Or.inl (h1 hy)
      have hcl : (T ∪ L i)ᶜ = T' := by
        refine Set.ext fun y => ⟨fun hy => ?_, fun hy hy' => ?_⟩
        · exact ((hTT.symm ▸ fun h' => hy (Or.inr h')) : y ∈ T ∪ T').resolve_left
            fun h' => hy (Or.inl h')
        · rcases hy' with h' | h'
          · exact disjoint_left.1 hd h' hy
          · exact (hTT ▸ Or.inr hy : y ∈ (L i)ᶜ) h'
      obtain ⟨x, hx⟩ : (L i).Nonempty := range_nonempty _
      have := IsClopen.eq_univ ⟨⟨by rw [hcl]; exact hT'⟩, hop⟩ ⟨x, Or.inr hx⟩
      rw [this, compl_univ] at hcl
      exact hne.ne_empty hcl.symm
    rcases hconst (0 < ·) hup with hu1 | hu1 <;> rcases hconst (· < 0) hdown with hd1 | hd1
    · exact absurd (fun x hx => ⟨hu1 x hx, hd1 x hx⟩) (hnot A B hA hB ⟨b, hb⟩ hdis hun)
    · exact ⟨A, B, hA, hB, hdis, hun, fun x hx => ⟨hu1 x hx, hd1 x hx⟩⟩
    · exact ⟨B, A, hB, hA, hdis.symm, by rw [union_comm, hun],
        fun x hx => ⟨hu1 x hx, hd1 x hx⟩⟩
    · exact absurd (fun x hx => ⟨hu1 x hx, hd1 x hx⟩)
        (hnot B A hB hA ⟨a, ha⟩ hdis.symm (by rw [union_comm, hun]))
  choose A B hA hB hdis hun hAB using hside
  -- the corrected angle
  set F : S.carrier → ℝ := fun y =>
    Complex.arg (-w y) + ∑ i, (A i).indicator (fun _ => 2 * π) y with hF
  have hind : ∀ k x, x ∉ L k → ContinuousAt ((A k).indicator fun _ => 2 * π) x := by
    intro k x hx
    rcases (hun k ▸ hx : x ∈ A k ∪ B k) with h | h
    · refine (continuousAt_const (y := 2 * π)).congr 
        (eventually_of_mem ((hA k).mem_nhds h) fun y hy => ?_)
      rw [indicator_of_mem hy]
    · refine (continuousAt_const (y := (0 : ℝ))).congr 
        (eventually_of_mem ((hB k).mem_nhds h) fun y hy => ?_)
      rw [indicator_of_notMem (fun h' => disjoint_left.1 (hdis k) h' hy)]
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : w x = 1
    · obtain ⟨i, hi⟩ := hLcov x hx
      have hsplit : F = fun y => (Complex.arg (-w y) + (A i).indicator (fun _ => 2 * π) y) +
          ∑ k ∈ Finset.univ.erase i, (A k).indicator (fun _ => 2 * π) y := funext fun y => by
        rw [hF, add_assoc, Finset.add_sum_erase _ (fun k => (A k).indicator (fun _ => 2 * π) y)
          (Finset.mem_univ i)]
      rw [hsplit]
      refine ContinuousAt.add ?_ (tendsto_finsetSum _ fun k hk =>
        hind k x fun h => (Finset.mem_erase.1 hk).1 (hLdis k i x h hi))
      have hc : ContinuousAt (fun y => Complex.arg (w y) + π) x :=
        ((Complex.continuousAt_arg (x := w x) (Or.inl (by simp [hx]))).comp
          hwc.continuousAt).add continuousAt_const
      refine hc.congr ?_
      filter_upwards [(hAB i x hi).1, (hAB i x hi).2, hchart i x hi] with y h1 h2 h3
      have hnB : ∀ {y}, y ∈ B i → y ∉ A i := fun hy h' => disjoint_left.1 (hdis i) h' hy
      rcases lt_trichotomy (w y).im 0 with hy | hy | hy
      · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hy, indicator_of_notMem (hnB (h2 hy)),
          add_zero]
      · obtain ⟨k, hk⟩ := hLcov y (hone y h3.1 hy)
        rw [h3.2 k hk] at hk
        rw [hone y h3.1 hy, Complex.arg_one, Complex.arg_neg_one, indicator_of_notMem
          (fun h' => (hun i ▸ Or.inl h' : y ∈ (L i)ᶜ) hk), zero_add, add_zero]
      · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hy, indicator_of_mem (h1 hy)]
        ring
    · refine ContinuousAt.add ?_
        (tendsto_finsetSum _ fun k _ => hind k x fun h => hx (hL1 k x h))
      refine (Complex.continuousAt_arg (x := -w x) ?_).comp (f := fun y => -w y)
        hwc.neg.continuousAt
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      refine hx (hone x (lt_of_le_of_ne (by simpa using h.1) fun h0 => ?_) (by simpa using h.2))
      have h1 := hw1 x
      rw [show w x = 0 from Complex.ext h0.symm (by simpa using h.2)] at h1
      simp at h1
  refine hno ⟨⟨fun y => F y + π, hFc.add continuous_const⟩, fun y => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∑ i, (A i).indicator (fun _ => 2 * π) y = k * (2 * π) := by
    refine ⟨∑ i, (A i).indicator (fun _ => (1 : ℤ)) y, ?_⟩
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : y ∈ A i <;> simp [h]
  show (Circle.exp (F y + π) : ℂ) = w y
  have harg : (Circle.exp (Complex.arg (-w y)) : ℂ) = -w y := by
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (-w y), norm_neg, hw1, Complex.ofReal_one,
      one_mul]
    exact Circle.coe_exp _
  rw [hF]
  simp only
  rw [hk, Circle.exp_add, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.coe_mul,
    harg, Circle.coe_exp, Complex.exp_pi_mul_I]
  ring

end Canon
