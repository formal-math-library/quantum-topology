/-
The size of sections that are given by polynomials in a linear tube, and of their derivatives.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.HolomorphicVortex
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetBound
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# The size of sections given by polynomials

In a linear tube let a normal section be given by the polynomials with the roots `a`, up to a phase
and a positive factor. Its derivative at a zero is not small. So where the section is small, the
product of the distances to all roots but one is bounded below.

## Main results

* `SeibergWitten.VortexEnd.norm_sub_le_of_pathDeriv_le`: fields with bounded derivatives.
* `SeibergWitten.VortexEnd.IsTubeSection.exists_le_prod`: all roots but one are far away.
-/

open FurtherProofs.MonopoleKnot hiding pathDeriv
open Complex Filter Manifold MonopoleFloer Polynomial
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The derivative of the polynomials of sheets. -/
theorem hasFDerivAt_eval_sheetPolynomial {m : ℕ} {a : Fin m → ℂ → ℂ} {ς : ℂ} {c : ℂ × ℂ}
    (ha : ∀ i, DifferentiableAt ℂ (a i) (ς * c.1)) :
    HasFDerivAt (fun c : ℂ × ℂ => (sheetPolynomial 1 a (ς * c.1)).eval c.2)
      (∑ i, (∏ j ∈ Finset.univ.erase i, (c.2 - a j (ς * c.1))) •
        (ContinuousLinearMap.snd ℂ ℂ ℂ - (deriv (a i) (ς * c.1) * ς) •
          ContinuousLinearMap.fst ℂ ℂ ℂ)) c := by
  have h1 (i : Fin m) : HasFDerivAt (fun c : ℂ × ℂ => c.2 - a i (ς * c.1))
      (ContinuousLinearMap.snd ℂ ℂ ℂ - (deriv (a i) (ς * c.1) * ς) •
          ContinuousLinearMap.fst ℂ ℂ ℂ) c := by
    refine hasFDerivAt_snd.sub ?_
    have h2 : HasDerivAt (fun b => a i (ς * b)) (deriv (a i) (ς * c.1) * ς) c.1 :=
      ((ha i).hasDerivAt.comp c.1 ((hasDerivAt_id c.1).const_mul ς)).congr_deriv (by rw [mul_one])
    exact h2.comp_hasFDerivAt c hasFDerivAt_fst
  have h2 := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => h1 i
  refine h2.congr_of_eventuallyEq (.of_forall fun c => ?_)
  simp [sheetPolynomial, eval_prod]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {κ ν k ρ s : ℝ} {p : ℝ × ℂ}

/-- Derivatives along quaternions in the coordinates of a flat tube. -/
private theorem pathDeriv_eq_fderiv
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p)) (w : ℍ[ℝ]) :
    VortexSurface.pathDeriv e f s (T p) w = fderiv ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) (s, p)
      (w.re, w.imI, ν * w.imI * I * p.2 + ⟨w.imJ, w.imK⟩) := by
  refine (VortexSurface.pathDeriv_tube (he := he) T hp hf w).trans (congrArg _ ?_)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [LinearTube.field]
  · simp [LinearTube.field, hν, flow]
    ring

/-- **Fields with bounded derivatives** change slowly in a tube. -/
theorem norm_sub_le_of_pathDeriv_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) {C : ℝ}
    (hC : ∀ t y k, ‖VortexSurface.pathDeriv e f t y (unit k)‖ ≤ C) {q q' : ℝ × ℝ × ℂ}
    (hq : ‖q.2.2‖ < T.radius) (hq' : ‖q'.2.2‖ < T.radius) :
    ‖f q'.1 (T q'.2) - f q.1 (T q.2)‖ ≤ (4 + 2 * |ν| * T.radius) * C * ‖q' - q‖ := by
  have h1 : Convex ℝ {q : ℝ × ℝ × ℂ | ‖q.2.2‖ < T.radius} := by
    have h2 := (convex_ball (0 : ℂ) T.radius).linear_preimage
      ((LinearMap.snd ℝ ℝ ℂ).comp (LinearMap.snd ℝ ℝ (ℝ × ℂ)))
    simpa only [Set.preimage, mem_ball_zero_iff] using! h2
  refine h1.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun q : ℝ × ℝ × ℂ => f q.1 (T q.2))
    (fun q hq => differentiableAt_comp_tube hf hq) (fun q hq => ?_) hq hq'
  replace hq : ‖q.2.2‖ < T.radius := hq
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC q.1 (T q.2) 0)
  have hr := T.radius_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
  set z : ℂ := d.2.2 - ν * d.2.1 * I * q.2.2 with hz
  obtain ⟨w, hw⟩ : ∃ w : ℍ[ℝ], w.re = d.1 ∧ w.imI = d.2.1 ∧ w.imJ = z.re ∧ w.imK = z.im :=
    ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have h2 : fderiv ℝ (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) q d =
      VortexSurface.pathDeriv e f q.1 (T q.2) w := by
    rw [pathDeriv_eq_fderiv he hν hq (differentiableAt_comp_tube hf hq), hw.1, hw.2.1, hw.2.2.1,
      hw.2.2.2]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change _ = _ + z
    rw [hz]
    ring
  have h3 : VortexSurface.pathDeriv e f q.1 (T q.2) w =
      w.re • VortexSurface.pathDeriv e f q.1 (T q.2) (unit 0) +
        w.imI • VortexSurface.pathDeriv e f q.1 (T q.2) (unit 1) +
        w.imJ • VortexSurface.pathDeriv e f q.1 (T q.2) (unit 2) +
        w.imK • VortexSurface.pathDeriv e f q.1 (T q.2) (unit 3) := by
    simp [VortexSurface.pathDeriv, unit]
  have h4 : |d.1| ≤ ‖d‖ := norm_fst_le d
  have h5 : |d.2.1| ≤ ‖d‖ := (norm_fst_le d.2).trans (norm_snd_le d)
  have h6 : ‖z‖ ≤ (1 + |ν| * T.radius) * ‖d‖ := by
    have h7 : ‖d.2.2‖ ≤ ‖d‖ := (norm_snd_le d.2).trans (norm_snd_le d)
    have h8 : ‖(ν * d.2.1 * I * q.2.2 : ℂ)‖ ≤ |ν| * ‖d‖ * T.radius := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      gcongr
    refine (norm_sub_le _ _).trans ((add_le_add h7 h8).trans_eq (by ring))
  have h7 := (abs_re_le_norm z).trans h6
  have h8 := (abs_im_le_norm z).trans h6
  have h9 {x L : ℝ} (hx : |x| ≤ L) (k : Fin 4) :
      ‖x • VortexSurface.pathDeriv e f q.1 (T q.2) (unit k)‖ ≤ L * C := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hx (hC _ _ _) (norm_nonneg _) ((abs_nonneg _).trans hx)
  rw [h2, h3, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (h9 h4 0) (h9 h5 1)) (h9 h7 2))
    (h9 h8 3)).trans_eq (by ring)

variable {ς S d : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {R : Set (ℝ × ℝ × ℂ)} {σ σ₀ P B : ℝ → Y → ℍ[ℝ]}
  {θ h : ℝ → Y → ℝ} {Ω : Set (ℝ × Y)}

/-- A section that is given by polynomials, in terms of one complex function. -/
theorem IsTubeSection.eventually_eq (hT : T.IsAdapted he u v b₀) (hp : ‖p.2‖ < T.radius)
    (hσ₀ : IsTubeSection he u T ν ς k a R σ₀ θ h)
    (hR : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), x ∈ R ∧ σ₀ x.1 (T x.2) = σ x.1 (T x.2)) :
    ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), σ x.1 (T x.2) = orbitSpinor
      (h x.1 (T x.2) * exp (θ x.1 (T x.2) * I) * (exp (k * x.2.1 * I) *
        (sheetPolynomial 1 a (ς * (flatPoint ν 1 x.1 x.2).1)).eval (flatPoint ν 1 x.1 x.2).2)) := by
  have hrad : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖x.2.2‖ < T.radius :=
    (isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hp
  filter_upwards [hR, hrad] with x hx hx'
  have h1 : (ς * (flatPoint ν 1 x.1 x.2).1 : ℂ) = ⟨ς * x.1, ς * x.2.1⟩ :=
    Complex.ext (by simp [flatPoint]) (by simp [flatPoint])
  have h2 : (flatPoint ν 1 x.1 x.2).2 = exp (-(ν * x.2.1 * I)) * x.2.2 := by simp [flatPoint]
  rw [← hx.2, hσ₀.eq_smul x.1 x.2 hx.1, hT.direction_eq x.2 hx', smul_orbitSpinor,
    spinorSMul_orbitSpinor, h1, h2]
  congr 1
  ring

/-- The derivatives of a section that is given by polynomials. -/
theorem IsTubeSection.exists_norm_pathDeriv_le (hT : T.IsAdapted he u v b₀)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hς : ς = 1 ∨ ς = -1)
    (ha : IsSheets T.period (ς * ν * T.period) S a) (hd : 0 < d)
    (hσ₀ : IsTubeSection he u T ν ς k a R σ₀ θ h) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : ℝ → Y → ℍ[ℝ]) (s : ℝ) (p : ℝ × ℂ), ‖p.2‖ < T.radius → S + d ≤ ς * s →
        (∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), x ∈ R ∧ σ₀ x.1 (T x.2) = σ x.1 (T x.2)) →
        ∀ i, ‖VortexSurface.pathDeriv e σ s (T p) (unit i)‖ ≤
          C * (∑ i, ∏ j ∈ Finset.univ.erase i,
              ‖exp (-(ν * p.1 * I)) * p.2 - a j ⟨ς * s, ς * p.1⟩‖ +
            ∏ j, ‖exp (-(ν * p.1 * I)) * p.2 - a j ⟨ς * s, ς * p.1⟩‖) := by
  obtain ⟨K, hK, hKa⟩ := ha.exists_norm_le_of_le T.period_pos hd
  obtain ⟨H, hH⟩ := hσ₀.exists_le []
  choose M hM using fun i : Fin 4 => hσ₀.exists_le [i]
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  refine ⟨∑ i, |M i| + |H| * ∑ i, |M i| + |H| * |k| + |H| * (1 + K), by positivity,
    fun σ s p hp hs hR i => ?_⟩
  have h1 := hσ₀.eventually_eq hT hp hR
  have hb : (ς * (flatPoint ν 1 s p).1 : ℂ) = ⟨ς * s, ς * p.1⟩ :=
    Complex.ext (by simp [flatPoint]) (by simp [flatPoint])
  have hz : (flatPoint ν 1 s p).2 = exp (-(ν * p.1 * I)) * p.2 := by simp [flatPoint]
  set r : Fin m → ℝ := fun j => ‖exp (-(ν * p.1 * I)) * p.2 - a j ⟨ς * s, ς * p.1⟩‖ with hr
  set Q := ∑ i, ∏ j ∈ Finset.univ.erase i, r j
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg _
  have hA := hasFDerivAt_eval_sheetPolynomial (a := a) (ς := ς) (c := flatPoint ν 1 s p) fun i => by
    rw [hb]
    exact (ha.differentiableOn i).differentiableAt ((isOpen_lt continuous_const
      continuous_re).mem_nhds (by change S < ς * s; linarith))
  obtain ⟨h2, h3⟩ := fderiv_phase_mul k (hA.differentiableAt.restrictScalars ℝ)
  have hθ1 := differentiableAt_comp_tube (s := s) hσ₀.contMDiff_phase hp
  have hh1 := differentiableAt_comp_tube (s := s) hσ₀.contMDiff_factor hp
  have h4 := ((ofRealCLM.hasFDerivAt.comp (s, p) hh1.hasFDerivAt).mul
    ((ofRealCLM.hasFDerivAt.comp (s, p) hθ1.hasFDerivAt).mul_const I).cexp).mul h2.hasFDerivAt
  obtain ⟨h5, h6⟩ := fderiv_orbitSpinor h4.differentiableAt
  have h7 : (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) =ᶠ[𝓝 (s, p)] _ := h1
  have h8 := h5.congr_of_eventuallyEq h7
  rw [pathDeriv_eq_fderiv he hν hp h8, h7.fderiv_eq]
  refine (congrArg norm (h6 _)).trans_le ?_
  rw [norm_orbitSpinor, h4.fderiv]
  clear h1 h4 h5 h6 h7 h8
  simp only [add_apply, smul_apply, h3, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, ← pathDeriv_eq_fderiv he hν hp hθ1,
    ← pathDeriv_eq_fderiv he hν hp hh1]
  have hE (x y : ℝ) : ‖exp (x * y * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have hu : ‖(⟨(unit i).re, (unit i).imI⟩ : ℂ)‖ ≤ 1 ∧ ‖(⟨(unit i).imJ, (unit i).imK⟩ : ℂ)‖ ≤ 1 ∧
      |(unit i).imI| ≤ 1 := by
    refine ⟨(norm_le_abs_re_add_abs_im _).trans ?_, (norm_le_abs_re_add_abs_im _).trans ?_, ?_⟩ <;>
      fin_cases i <;> simp [unit]
  have h9 : ‖(sheetPolynomial 1 a (ς * (flatPoint ν 1 s p).1)).eval (flatPoint ν 1 s p).2‖ =
      ∏ j, r j := by
    rw [hb, hz, sheetPolynomial, eval_prod, norm_prod]
    simp [hr]
  have h10 (v w : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      ‖fderiv ℝ (fun c : ℂ × ℂ => (sheetPolynomial 1 a (ς * c.1)).eval c.2) (flatPoint ν 1 s p)
        (v, w)‖ ≤ (1 + K) * Q := by
    rw [(hA.restrictScalars ℝ).fderiv, ContinuousLinearMap.coe_restrictScalars',
      sum_apply, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    have h11 := (hKa i ⟨ς * s, ς * p.1⟩ hs).2
    rw [smul_apply, smul_eq_mul, norm_mul, norm_prod, mul_comm, hb, hz]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add hw ?_)
    change ‖deriv (a i) ⟨ς * s, ς * p.1⟩ * ς * v‖ ≤ K
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, hς1, mul_one]
    exact (mul_le_mul h11 hv (norm_nonneg _) hK).trans_eq (mul_one K)
  have h11 : |h s (T p)| ≤ |H| := (hH s (T p)).2.trans (le_abs_self H)
  have h12 : |VortexSurface.pathDeriv e θ s (T p) (unit i)| ≤ ∑ i, |M i| :=
    ((hM i s (T p)).1.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have h13 : |VortexSurface.pathDeriv e h s (T p) (unit i)| ≤ ∑ i, |M i| :=
    ((hM i s (T p)).2.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  set A := (sheetPolynomial 1 a (ς * (flatPoint ν 1 s p).1)).eval (flatPoint ν 1 s p).2
  have h14 := h10 ⟨(unit i).re, (unit i).imI⟩
    ((1 : ℝ) * exp (-(ν * p.1 * I)) * (ν * (unit i).imI * I * p.2 + ⟨(unit i).imJ, (unit i).imK⟩ -
      ν * (unit i).imI * I * p.2)) hu.1 (by
        have h15 : ‖exp (-(ν * p.1 * I))‖ = 1 := by rw [exp_neg, norm_inv, hE, inv_one]
        rw [add_sub_cancel_left, ofReal_one, one_mul, norm_mul, h15, one_mul]
        exact hu.2.1)
  refine (norm_add_le_of_le (r₁ := |H| * (|k| * ∏ j, r j + (1 + K) * Q))
    (r₂ := (∏ j, r j) * (|H| * ∑ i, |M i| + ∑ i, |M i|)) ?_ ?_).trans ?_
  · rw [Pi.mul_apply, Function.comp_apply, ofRealCLM_apply, norm_mul, norm_mul, norm_mul, hE,
      norm_exp_ofReal_mul_I, one_mul, mul_one, norm_real, Real.norm_eq_abs]
    refine mul_le_mul h11 (norm_add_le_of_le ?_ h14) (norm_nonneg _) (abs_nonneg _)
    rw [norm_mul, h9, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => norm_nonneg _)
    exact mul_le_of_le_one_right (abs_nonneg k) hu.2.2
  · rw [norm_mul, norm_mul, hE, one_mul, h9]
    refine mul_le_mul_of_nonneg_left (norm_add_le_of_le ?_ ?_)
      (Finset.prod_nonneg fun j _ => norm_nonneg _)
    · rw [norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_I, one_mul, one_mul, norm_real,
        norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul h11 h12 (abs_nonneg _) (abs_nonneg _)
    · rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs]
      exact h13
  · have hr0 : 0 ≤ ∏ j, r j := Finset.prod_nonneg fun j _ => norm_nonneg _
    have hM0 : 0 ≤ ∑ i, |M i| := by positivity
    have h15 : 0 ≤ (∑ i, |M i| + |H| * ∑ i, |M i| + |H| * |k|) * Q := by positivity
    have h16 : 0 ≤ |H| * (1 + K) * ∏ j, r j := by positivity
    linarith

/-- The size of a section that is given by polynomials. -/
theorem IsTubeSection.norm_eq (hT : T.IsAdapted he u v b₀) (hp : ‖p.2‖ < T.radius)
    (hσ₀ : IsTubeSection he u T ν ς k a R σ₀ θ h) (hR : (s, p) ∈ R) : ‖σ₀ s (T p)‖ =
      h s (T p) * ∏ j, ‖exp (-(ν * p.1 * I)) * p.2 - a j ⟨ς * s, ς * p.1⟩‖ := by
  obtain ⟨c, hc, hh⟩ := hσ₀.exists_pos
  have h1 : ‖exp (k * p.1 * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [hσ₀.eq_smul s p hR, hT.direction_eq p hp, smul_orbitSpinor, spinorSMul_orbitSpinor,
    norm_orbitSpinor, norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, h1, one_mul, one_mul,
    norm_real, Real.norm_of_nonneg (hc.le.trans (hh s (T p))), sheetPolynomial, eval_prod,
    norm_prod]
  simp

/-- **Small sections that are given by polynomials**: all roots but one are far away. -/
theorem IsTubeSection.exists_le_prod (hT : T.IsAdapted he u v b₀)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hς : ς = 1 ∨ ς = -1)
    (ha : IsSheets T.period (ς * ν * T.period) S a) (hd : 0 < d)
    (hσ₀ : IsTubeSection he u T ν ς k a R σ₀ θ h)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) : ∃ c : ℝ, 0 < c ∧
      ∀ (s : ℝ) (p : ℝ × ℂ), ‖p.2‖ < T.radius → S + d ≤ ς * s → (s, T p) ∈ Ω →
        (∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), x ∈ R ∧ σ₀ x.1 (T x.2) = σ x.1 (T x.2)) →
        ‖σ s (T p)‖ ≤ c → ∃ i, c ≤ ∏ j ∈ Finset.univ.erase i,
          ‖exp (-(ν * p.1 * I)) * p.2 - a j ⟨ς * s, ς * p.1⟩‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := hσ₀.exists_norm_pathDeriv_le hT hν hς ha hd
  obtain ⟨C₂, h2⟩ := hσ.exists_normalVector_le
  obtain ⟨c₀, hc₀, hh⟩ := hσ₀.exists_pos
  have h3 {g : ℝ → ℝ} (hg : Continuous g) {b : ℝ} (hb : g 0 < b) : ∀ᶠ c in 𝓝[>] (0 : ℝ), g c < b :=
    (hg.tendsto 0).eventually_lt_const hb |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc0, hc1, hc2, hc3, hc4⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and
    ((h3 (g := fun c => c) (by fun_prop) hc₀).and
      ((h3 (g := fun c => |C₂| * c ^ 2) (b := 3 / 4) (by fun_prop) (by norm_num)).and
        ((h3 (g := fun c => 16 * C₁ * c) (by fun_prop) (by simpa using hc₀)).and
          (h3 (g := fun c => 16 * C₁ * m * c) (b := 1) (by fun_prop) (by norm_num)))))).exists
  replace hc0 : 0 < c := hc0
  refine ⟨c, hc0, fun s p hp hs hΩ hR hle => ?_⟩
  set r : Fin m → ℝ := fun j => ‖exp (-(ν * p.1 * I)) * p.2 - a j ⟨ς * s, ς * p.1⟩‖
  have h4 : ‖σ s (T p)‖ = h s (T p) * ∏ j, r j := by
    obtain ⟨h4, h5⟩ := hR.self_of_nhds
    exact (congrArg norm h5).symm.trans (hσ₀.norm_eq hT hp h4)
  have h5 : ‖normalVector e σ s (T p) (orbitSpinor 1)‖ ≤
      4 * (C₁ * (∑ i, ∏ j ∈ Finset.univ.erase i, r j + ∏ j, r j)) := by
    refine (norm_sum_le_of_le _ (n := fun _ : Fin 4 => C₁ * (∑ i, ∏ j ∈ Finset.univ.erase i, r j +
      ∏ j, r j)) fun i _ => ?_).trans_eq (by simp)
    have h6 := norm_inner_le_norm (𝕜 := ℝ) (VortexSurface.pathDeriv e σ s (T p) (unit i))
      (orbitSpinor 1)
    rw [norm_orbitSpinor, norm_one, mul_one] at h6
    rw [norm_smul, norm_unit, mul_one]
    exact h6.trans (h1 σ s p hp hs hR i)
  have h6 := h2 s (T p) hΩ (orbitSpinor 1) (by
    rw [hT.field_eq p hp, hT.direction_eq p hp]
    exact imQ_mul_orbitSpinor 1)
  rw [norm_orbitSpinor, norm_one, one_pow, mul_one] at h6
  have h7 : c₀ * ∏ j, r j ≤ c := by
    refine le_trans ?_ (h4.symm.trans_le hle)
    exact mul_le_mul_of_nonneg_right (hh s (T p)) (Finset.prod_nonneg fun j _ => norm_nonneg _)
  by_contra! h8
  have h9 : ∑ i, ∏ j ∈ Finset.univ.erase i, r j ≤ m * c := by
    refine (Finset.sum_le_card_nsmul _ _ c fun i _ => (h8 i).le).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h10 : 16 * C₁ * ∏ j, r j < 1 := by
    refine lt_of_mul_lt_mul_left ?_ hc₀.le
    have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 16 * C₁)
    linarith
  have h11 := mul_le_mul_of_nonneg_left h9 hC₁
  have h12 : ‖normalVector e σ s (T p) (orbitSpinor 1)‖ ^ 2 < (1 / 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (norm_nonneg _) two_ne_zero
  have h13 : C₂ * ‖σ s (T p)‖ ^ 2 ≤ |C₂| * c ^ 2 := mul_le_mul (le_abs_self C₂)
    (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _) (abs_nonneg _)
  linarith [(abs_le.1 h6).1]

end SeibergWitten.VortexEnd
