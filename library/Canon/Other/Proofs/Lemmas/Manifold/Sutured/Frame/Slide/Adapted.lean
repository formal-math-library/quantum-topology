import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Equations adapted to a finger

Near one ray of a finger the equation of the discs, the height and the equation of the sheet are
blended into the angle, the last coordinate and a function of it. The blends have the zeros and
signs of the originals near the square of the ray, and differentials proportional to theirs there.

## Main results

* `Canon.Sutured.Frame.IsFingerChart.exists_adapted`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- The blend of `b` towards `a` by `χ`. -/
private def blend (χ a b : N → ℝ) (y : N) : ℝ := b y + χ y * (a y - b y)

section Blend

variable {χ a b : N → ℝ} {y : N}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Where the cutoff is one the blend is the new function. -/
private theorem blend_of_one (h : χ y = 1) : blend χ a b y = a y := by simp [blend, h]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Off the cutoff the blend is the old function. -/
private theorem blend_of_zero (h : χ y = 0) : blend χ a b y = b y := by simp [blend, h]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A blend of functions with the same sign has it. -/
private theorem blend_sign (hχ : χ y ∈ Icc (0 : ℝ) 1) (hp : 0 < a y ↔ 0 < b y)
    (hz : a y = 0 ↔ b y = 0) :
    (0 < blend χ a b y ↔ 0 < b y) ∧ (blend χ a b y = 0 ↔ b y = 0) := by
  simp only [blend]
  rcases lt_trichotomy (b y) 0 with h | h | h
  · have ha : a y < 0 := lt_of_le_of_ne (not_lt.1 (mt hp.1 h.not_gt)) (mt hz.1 h.ne)
    have hlt : b y + χ y * (a y - b y) < 0 := by
      rcases hχ.2.lt_or_eq with h1 | h1
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hχ.1 ha.le]
      · rw [h1]; linarith
    exact ⟨⟨fun h' => absurd h' hlt.not_gt, fun h' => absurd h' h.not_gt⟩,
      ⟨fun h' => absurd h' hlt.ne, fun h' => absurd h' h.ne⟩⟩
  · simp [h, hz.2 h]
  · have ha := hp.2 h
    have hgt : 0 < b y + χ y * (a y - b y) := by
      rcases hχ.2.lt_or_eq with h1 | h1
      · nlinarith [mul_nonneg hχ.1 ha.le]
      · rw [h1]; linarith
    exact ⟨iff_of_true hgt h, ⟨fun h' => absurd h' hgt.ne', fun h' => absurd h' h.ne'⟩⟩

/-- A blend supported where the new function is smooth is smooth. -/
private theorem contMDiff_blend (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) {U : Set N} (hU : IsOpen U)
    (hs : tsupport χ ⊆ U) (ha : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ a U) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (blend χ a b) := by
  refine hb.add (contMDiff_of_tsupport fun x hx => ?_)
  exact (hχ x).mul (((ha.contMDiffAt (hU.mem_nhds (hs (tsupport_mul_subset_left hx))))).sub (hb x))

/-- Where both functions vanish with differentials proportional by a positive factor, so does the
differential of the blend. -/
private theorem mfderiv_blend (hχd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) χ y)
    (hb : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) b y) (hχ : χ y ∈ Icc (0 : ℝ) 1)
    (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) a y) (hab : a y = b y) {l : ℝ} (hl : 0 < l)
    (hd : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a y v =
      (l * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b y v) : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (blend χ a b) y v =
      (c * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b y v) : ℝ) := by
  refine ⟨1 + χ y * (l - 1), ?_, fun v => ?_⟩
  · rcases hχ.2.lt_or_eq with h | h
    · nlinarith [mul_nonneg hχ.1 hl.le]
    · rw [h]; linarith
  have hf : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (blend χ a b) y _ :=
    hb.hasMFDerivAt.add (hχd.hasMFDerivAt.mul (ha.hasMFDerivAt.sub hb.hasMFDerivAt))
  rw [hf.mfderiv]
  have e : a y - b y = 0 := sub_eq_zero.2 hab
  change (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b y v) +
      (χ y * ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a y v) -
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b y v)) +
      (a y - b y) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) χ y v)) = _
  rw [e, zero_mul, add_zero, show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a y v) = _ from hd v]
  ring

end Blend

/-- A function in coordinates gives the differential in the manifold. -/
private theorem mfderiv_eq_comp_symm {e : OpenPartialHomeomorph (ℂ × ℝ) N} {y : N}
    (hy : y ∈ e.target) (hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    {f : N → ℝ} {L : ℂ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt (f ∘ e) L (e.symm y))
    (v : TangentSpace (𝓡 3) y) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v =
      L (show ℂ × ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm y v) := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm y (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm y) :=
    ((hs.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (hf.hasMFDerivAt.comp y h1).congr_of_eventuallyEq
    ((e.eventually_right_inverse hy).mono fun z hz => show f z = f (e (e.symm z)) by rw [hz])
  rw [h2.mfderiv]
  rfl

/-- A function that vanishes on both sides of a point of a level of the last coordinate has a
differential that is a multiple of that coordinate. -/
private theorem eq_smul_snd {f : ℂ × ℝ → ℝ} {p : ℂ × ℝ} {L : ℂ × ℝ →L[ℝ] ℝ}
    (hf : HasFDerivAt f L p) (h0 : ∀ᶠ q in 𝓝 p, q.2 = p.2 → f q = 0) (u : ℂ × ℝ) :
    L u = u.2 * L (0, 1) := by
  have hL : ∀ z : ℂ, L (z, 0) = 0 := fun z => by
    have hc : HasDerivAt (fun τ : ℝ => p + τ • ((z, 0) : ℂ × ℝ)) (z, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((z, 0) : ℂ × ℝ)).const_add p
    have hf' : HasFDerivAt f L (p + (0 : ℝ) • ((z, 0) : ℂ × ℝ)) := by simpa using hf
    refine (hf'.comp_hasDerivAt 0 hc).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(hc.continuousAt.tendsto).eventually (by simpa using h0)] with τ hτ
    exact hτ (by simp)
  calc L u = L ((u.1, 0) + u.2 • (0, 1)) := by congr 1; ext <;> simp
    _ = u.2 * L (0, 1) := by rw [map_add, map_smul, hL, zero_add, smul_eq_mul]

/-- A function with the derivative of sign `s` along vertical lines about a zero has the sign of
`s` times the height over the zero. -/
private theorem sign_eq_of_vertical {f : ℂ × ℝ → ℝ} {p : ℂ × ℝ} {s : ℝ} {U : Set (ℂ × ℝ)}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (h0 : ∀ᶠ q in 𝓝 p, q.2 = p.2 → f q = 0) (hd : 0 < s * fderiv ℝ f p (0, 1)) :
    ∀ᶠ q in 𝓝 p, (0 < f q ↔ 0 < s * (q.2 - p.2)) ∧ (f q = 0 ↔ q.2 = p.2) := by
  have hc : ContinuousAt (fun q => s * fderiv ℝ f q (0, 1)) p :=
    continuousAt_const.mul (((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hp)).clm_apply continuousAt_const)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (h0.and ((hU.eventually_mem hp).and (hc.eventually_const_lt hd)))
  filter_upwards [ball_mem_nhds p hr] with q hq
  have hseg : ∀ x : ℝ, |x - p.2| ≤ |q.2 - p.2| → dist ((q.1, x) : ℂ × ℝ) p < r := fun x hx => by
    refine lt_of_le_of_lt ?_ hq
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le_max le_rfl hx
  have hzero : f (q.1, p.2) = 0 := (hball (hseg _ (by simp))).1 rfl
  have hderiv : ∀ x ∈ uIcc p.2 q.2, HasDerivAt (fun x => s * f (q.1, x))
      (s * fderiv ℝ f (q.1, x) (0, 1)) x ∧ 0 < s * fderiv ℝ f (q.1, x) (0, 1) := fun x hx => by
    obtain ⟨-, hxU, hpos⟩ := hball (hseg x (abs_sub_left_of_mem_uIcc hx))
    exact ⟨((((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
      ).comp_hasDerivAt x ((hasDerivAt_const x q.1).prodMk (hasDerivAt_id x))).const_mul s, hpos⟩
  have hmono : StrictMonoOn (fun x => s * f (q.1, x)) (uIcc p.2 q.2) :=
    strictMonoOn_of_deriv_pos (convex_uIcc _ _)
      (fun x hx => (hderiv x hx).1.continuousAt.continuousWithinAt) fun x hx => by
        rw [(hderiv x (interior_subset hx)).1.deriv]
        exact (hderiv x (interior_subset hx)).2
  have hs : s ≠ 0 := fun e => by simp [e] at hd
  have e : f q = f (q.1, q.2) := rfl
  rcases lt_trichotomy q.2 p.2 with h | h | h
  · have h1 := hmono right_mem_uIcc left_mem_uIcc h
    simp only [hzero, mul_zero, ← e] at h1
    have hne : f q ≠ 0 := fun h2 => by simp [h2] at h1
    refine ⟨⟨fun h2 => ?_, fun h2 => ?_⟩, iff_of_false hne h.ne⟩
    · have : s < 0 := by nlinarith
      nlinarith
    · have : s < 0 := by nlinarith
      nlinarith
  · have h1 : f q = 0 := by rw [e, h]; exact hzero
    simp [h1, h]
  · have h1 := hmono left_mem_uIcc right_mem_uIcc h
    simp only [hzero, mul_zero, ← e] at h1
    have hne : f q ≠ 0 := fun h2 => by simp [h2] at h1
    refine ⟨⟨fun h2 => ?_, fun h2 => ?_⟩, iff_of_false hne h.ne'⟩
    · have : 0 < s := by nlinarith
      exact mul_pos this (by linarith)
    · have : 0 < s := by nlinarith
      nlinarith

/-- The differential of the angle from the direction of `v` at a point of its ray. -/
private theorem hasFDerivAt_rayAngle {v : ℂ} {ρ : ℝ} (hv : v ≠ 0) (hρ : 0 < ρ) (x : ℝ) :
    HasFDerivAt (fun p : ℂ × ℝ => (p.1 / v).arg)
      (ρ⁻¹ • Complex.imCLM.comp (((ContinuousLinearMap.mul ℝ ℂ v⁻¹).comp
        (ContinuousLinearMap.fst ℝ ℂ ℝ)))) ((ρ : ℂ) * v, x) := by
  have hmem : (ρ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hρ
  have hlog := (Complex.hasStrictDerivAt_log hmem).hasDerivAt.complexToReal_fderiv
  have hdiv : HasFDerivAt (fun p : ℂ × ℝ => v⁻¹ * p.1)
      ((ContinuousLinearMap.mul ℝ ℂ v⁻¹).comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
      ((ρ : ℂ) * v, x) :=
    ((ContinuousLinearMap.mul ℝ ℂ v⁻¹).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have he : v⁻¹ * ((ρ : ℂ) * v) = (ρ : ℂ) := by field_simp
  have h := Complex.imCLM.hasFDerivAt.comp _ ((by rw [he]; exact hlog :
    HasFDerivAt Complex.log _ (v⁻¹ * ((ρ : ℂ) * v))).comp ((ρ : ℂ) * v, x) hdiv)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun p => by simp [Complex.log_im, div_eq_inv_mul])
  ext u <;> simp [← Complex.ofReal_inv]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Along the ray of `v` the equation of the discs is, to first order, a multiple of one sign of
the angle, and beside the ray it has that sign. -/
private theorem Frame.IsFingerChart.exists_raySign {F : Frame O P} {φ : N → ℂ} {i : Fin F.card}
    {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsFingerChart φ i M Lv e) {v : ℂ} (hv : v ∈ M) :
    ∃ (σ : ℝ) (d : ℝ), σ ≠ 0 ∧ 0 < d ∧
      (∀ ρ x : ℝ, ρ ∈ Icc (1 : ℝ) (1 + d) → x ∈ Icc (0 : ℝ) 1 →
        ∃ κ : ℝ, 0 < σ * κ ∧ HasFDerivAt (fun p => (F.disc (e p)).im)
          (κ • Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ v⁻¹).comp
            (ContinuousLinearMap.fst ℝ ℂ ℝ))) ((ρ : ℂ) * v, x)) ∧
      ∀ p : ℂ × ℝ, ‖p.1‖ ∈ Icc (1 : ℝ) (1 + d) → |(p.1 / v).arg| < d → p.2 ∈ Icc (0 : ℝ) 1 →
        (0 < (p.1 / v).arg ↔ 0 < σ * (F.disc (e p)).im) ∧
          ((p.1 / v).arg = 0 ↔ (F.disc (e p)).im = 0) := by
  set f : ℂ × ℝ → ℝ := fun p => (F.disc (e p)).im
  have hfs : ContDiffOn ℝ ∞ f e.source :=
    ((Complex.imCLM.contMDiff.comp F.contMDiff).comp_contMDiffOn
      he.isLevelChart.contMDiffOn).contDiffOn
  have hvn := he.norm_ray v hv
  have hv0 : v ≠ 0 := fun e => by simp [e] at hvn
  have hsrc : ∀ ρ x : ℝ, ρ ∈ Icc (1 : ℝ) 4 → x ∈ Icc (0 : ℝ) 1 →
      (((ρ : ℂ) * v, x) : ℂ × ℝ) ∈ fingerBox := fun ρ x hρ hx => by
    refine ⟨?_, abs_le.2 ⟨by linarith [hx.1], hx.2⟩⟩
    simp only [norm_mul, hvn, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [hρ.1])]
    exact hρ.2
  have hdisc : ∀ ρ x : ℝ, ρ ∈ Icc (1 : ℝ) 4 → x ∈ Icc (0 : ℝ) 1 →
      e ((ρ : ℂ) * v, x) ∈ discSet P F.core F.disc := fun ρ x hρ hx => by
    refine (he.disc_iff _ (hsrc ρ x hρ hx) hx.1).2 ?_
    have h0 : 0 < ρ := by linarith [hρ.1]
    simp only [norm_mul, hvn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact ⟨hρ.1, by rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]⟩
  have hzero : ∀ ρ x : ℝ, ρ ∈ Icc (1 : ℝ) 4 → x ∈ Icc (0 : ℝ) 1 → f ((ρ : ℂ) * v, x) = 0 :=
    fun ρ x hρ hx => by simp [f, show F.disc _ = 1 from (hdisc ρ x hρ hx).2]
  have hd : ∀ ρ x : ℝ, ρ ∈ Icc (1 : ℝ) 4 → x ∈ Icc (0 : ℝ) 1 →
      HasFDerivAt f (fderiv ℝ f ((ρ : ℂ) * v, x)) ((ρ : ℂ) * v, x) := fun ρ x hρ hx =>
    ((hfs.contDiffAt (e.open_source.mem_nhds (he.box_subset (hsrc ρ x hρ hx)))).differentiableAt
      (by simp)).hasFDerivAt
  set κ : ℝ × ℝ → ℝ := fun q => fderiv ℝ f ((q.1 : ℂ) * v, q.2) (Complex.I * v, 0)
  have hform : ∀ ρ x : ℝ, ρ ∈ Ico (1 : ℝ) 4 → x ∈ Icc (0 : ℝ) 1 → ∀ u : ℂ × ℝ,
      fderiv ℝ f ((ρ : ℂ) * v, x) u = κ (ρ, x) * (v⁻¹ * u.1).im := fun ρ x hρ hx u => by
    have hρ' : ρ ∈ Icc (1 : ℝ) 4 := ⟨hρ.1, hρ.2.le⟩
    have h1 : fderiv ℝ f ((ρ : ℂ) * v, x) (v, 0) = 0 := by
      have hc : HasDerivWithinAt (fun τ : ℝ => (((τ : ℂ) * v, x) : ℂ × ℝ)) (v, 0) (Icc ρ 4) ρ :=
        ((by simpa using ((hasDerivAt_id ρ).ofReal_comp).mul_const v :
          HasDerivAt (fun τ : ℝ => (τ : ℂ) * v) v ρ).prodMk (hasDerivAt_const ρ x)).hasDerivWithinAt
      refine ((uniqueDiffOn_Icc hρ.2) ρ (left_mem_Icc.2 hρ.2.le)).eq_deriv _
        ((hd ρ x hρ' hx).comp_hasDerivWithinAt ρ hc) ?_
      exact ((hasDerivWithinAt_const ρ (Icc ρ 4) (0 : ℝ)).congr
        (fun τ hτ => hzero τ x ⟨hρ.1.trans hτ.1, hτ.2⟩ hx) (hzero ρ x hρ' hx))
    have h2 : fderiv ℝ f ((ρ : ℂ) * v, x) (0, 1) = 0 := by
      have hc : HasDerivWithinAt (fun τ : ℝ => (((ρ : ℂ) * v, τ) : ℂ × ℝ)) (0, 1) (Icc 0 1) x :=
        ((hasDerivAt_const x ((ρ : ℂ) * v)).prodMk (hasDerivAt_id x)).hasDerivWithinAt
      refine ((uniqueDiffOn_Icc zero_lt_one) x hx).eq_deriv _
        ((hd ρ x hρ' hx).comp_hasDerivWithinAt x hc) ?_
      exact ((hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)).congr
        (fun τ hτ => hzero ρ τ hρ' hτ) (hzero ρ x hρ' hx))
    have hu : u = (v⁻¹ * u.1).re • ((v, 0) : ℂ × ℝ) + u.2 • ((0, 1) : ℂ × ℝ) +
        (v⁻¹ * u.1).im • ((Complex.I * v, 0) : ℂ × ℝ) := by
      have h : u.1 = ((v⁻¹ * u.1).re : ℂ) * v + ((v⁻¹ * u.1).im : ℂ) * (Complex.I * v) := by
        rw [← mul_assoc, ← add_mul, Complex.re_add_im, mul_comm, mul_inv_cancel_left₀ hv0]
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, mul_zero, add_zero]
      exact h
    conv_lhs => rw [hu]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, smul_zero, smul_zero, zero_add,
      zero_add, smul_eq_mul, mul_comm]
  have hne : ∀ ρ x : ℝ, ρ ∈ Ico (1 : ℝ) 4 → x ∈ Icc (0 : ℝ) 1 → κ (ρ, x) ≠ 0 := by
    intro ρ x hρ hx h0
    have hρ' : ρ ∈ Icc (1 : ℝ) 4 := ⟨hρ.1, hρ.2.le⟩
    have ht := e.map_source (he.box_subset (hsrc ρ x hρ' hx))
    refine F.regular _ (hdisc ρ x hρ' hx) (ContinuousLinearMap.ext fun w => ?_)
    refine (mfderiv_eq_comp_symm (L := fderiv ℝ f ((ρ : ℂ) * v, x)) ht
      he.isLevelChart.contMDiffOn_symm ?_ w).trans ?_
    · rw [e.left_inv (he.box_subset (hsrc ρ x hρ' hx))]
      exact hd ρ x hρ' hx
    · rw [hform ρ x hρ hx, h0, zero_mul]; rfl
  set B : Set (ℝ × ℝ) := Icc (1 : ℝ) 3 ×ˢ Icc (0 : ℝ) 1
  have hBpre : IsPreconnected B := isPreconnected_Icc.prod isPreconnected_Icc
  have hκc : ContinuousOn κ B := by
    refine ((hfs.continuousOn_fderiv_of_isOpen e.open_source (by simp)).comp
      (by fun_prop) fun q hq => he.box_subset (hsrc _ _ ⟨hq.1.1, by linarith [hq.1.2]⟩ hq.2)
        ).clm_apply continuousOn_const
  have hκne : ∀ q ∈ B, κ q ≠ 0 := fun q hq =>
    hne q.1 q.2 ⟨hq.1.1, by linarith [hq.1.2]⟩ hq.2
  have hB1 : ((1 : ℝ), (0 : ℝ)) ∈ B := ⟨⟨le_rfl, by norm_num⟩, left_mem_Icc.2 zero_le_one⟩
  set σ : ℝ := if 0 < κ (1, 0) then 1 else -1
  have hσ : ∀ q ∈ B, 0 < σ * κ q := fun q hq => by
    have key : 0 < κ (1, 0) ↔ 0 < κ q := by
      constructor <;> intro h <;> by_contra h'
      · obtain ⟨w, hw, hw'⟩ := hBpre.intermediate_value hq hB1 hκc ⟨not_lt.1 h', h.le⟩
        exact hκne w hw hw'
      · obtain ⟨w, hw, hw'⟩ := hBpre.intermediate_value hB1 hq hκc ⟨not_lt.1 h', h.le⟩
        exact hκne w hw hw'
    by_cases h : 0 < κ q
    · simp [σ, key.2 h, h]
    · simp only [σ, if_neg (mt key.1 h)]
      linarith [lt_of_le_of_ne (not_lt.1 h) (hκne q hq)]
  obtain ⟨g, hg, hgM⟩ : ∃ g > 0, ∀ w ∈ M, w ≠ v → g ≤ ‖w - v‖ := by
    rcases (M.erase v).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun w hw hne' => absurd (h ▸ Finset.mem_erase.2 ⟨hne', hw⟩ :
        w ∈ (∅ : Finset ℂ)) (by simp)⟩
    · exact ⟨(M.erase v).inf' h fun w => ‖w - v‖,
        (Finset.lt_inf'_iff _).2 fun w hw => norm_pos_iff.2
          (sub_ne_zero.2 (Finset.ne_of_mem_erase hw)),
        fun w hw hne' => Finset.inf'_le _ (Finset.mem_erase.2 ⟨hne', hw⟩)⟩
  -- near the ray the discs' map has positive real part
  set Kr : Set (ℂ × ℝ) := ((fun ρ : ℝ => (ρ : ℂ) * v) '' Icc 1 2) ×ˢ Icc (0 : ℝ) 1
  have hKr : IsCompact Kr :=
    (isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)).prod isCompact_Icc
  obtain ⟨r, hr, hrre⟩ : ∃ r > 0, cthickening r Kr ⊆
      e.source ∩ (fun p => (F.disc (e p)).re) ⁻¹' Ioi 0 := by
    refine hKr.exists_cthickening_subset_open
      (((Complex.continuous_re.comp F.contMDiff.continuous).comp_continuousOn e.continuousOn
        ).isOpen_inter_preimage e.open_source isOpen_Ioi) ?_
    rintro ⟨z, x⟩ ⟨⟨ρ, hρ, rfl⟩, hx⟩
    have hρ4 : ρ ∈ Icc (1 : ℝ) 4 := ⟨hρ.1, by linarith [hρ.2]⟩
    exact ⟨he.box_subset (hsrc ρ x hρ4 hx), by
      simp [show F.disc (e ((ρ : ℂ) * v, x)) = 1 from (hdisc ρ x hρ4 hx).2]⟩
  set d := min (min g (r / 2)) 1
  have hd0 : 0 < d := lt_min (lt_min hg (half_pos hr)) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdg : d ≤ g := (min_le_left _ _).trans (min_le_left _ _)
  have hdr : 2 * d ≤ r := by
    linarith [(min_le_left (min g (r / 2)) 1).trans (min_le_right g (r / 2))]
  refine ⟨σ, d, by unfold σ; split_ifs <;> norm_num, hd0, fun ρ x hρ hx => ?_,
    fun p hρ hθ hx => ?_⟩
  · have hρ' : ρ ∈ Ico (1 : ℝ) 4 := ⟨hρ.1, by linarith [hρ.2]⟩
    refine ⟨κ (ρ, x), hσ _ ⟨⟨hρ.1, by linarith [hρ.2]⟩, hx⟩, ?_⟩
    refine (hd ρ x ⟨hρ'.1, hρ'.2.le⟩ hx).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    rw [hform ρ x hρ' hx]
    simp
  set ρ := ‖p.1‖ with hρdef
  have hρ4 : ρ ∈ Icc (1 : ℝ) 4 := ⟨hρ.1, by linarith [hρ.2]⟩
  set γ : ℝ → ℂ × ℝ := fun θ => ((ρ : ℂ) * Complex.exp (θ * Complex.I) * v, p.2)
  have hγn : ∀ θ, ‖(γ θ).1‖ = ρ := fun θ => by
    simp [γ, hvn, Complex.norm_exp_ofReal_mul_I, ρ]
  have hγbox : ∀ θ, γ θ ∈ fingerBox := fun θ =>
    ⟨by rw [hγn]; exact hρ4.2, abs_le.2 ⟨by show -1 ≤ p.2; linarith [hx.1], hx.2⟩⟩
  have hp : p = γ (p.1 / v).arg := by
    refine Prod.ext ?_ rfl
    have h := Complex.norm_mul_exp_arg_mul_I (p.1 / v)
    rw [norm_div, hvn, div_one] at h
    show p.1 = (ρ : ℂ) * Complex.exp ((p.1 / v).arg * Complex.I) * v
    rw [hρdef, h, div_mul_cancel₀ _ hv0]
  have hne' : ∀ θ : ℝ, θ ≠ 0 → |θ| < d → f (γ θ) ≠ 0 := by
    intro θ hθ0 hθd hf0
    have hnear : ‖Complex.exp (θ * Complex.I) * v - v‖ ≤ |θ| := by
      rw [← sub_one_mul, norm_mul, hvn, mul_one]
      simpa [mul_comm] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))
    have hre0 : 0 < (F.disc (e (γ θ))).re := by
      refine (hrre (mem_cthickening_of_dist_le (γ θ) ((ρ : ℂ) * v, p.2) r Kr
        ⟨⟨ρ, ⟨hρ4.1, by linarith [hρ.2]⟩, rfl⟩, hx⟩ ?_)).2
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have e0 : (γ θ).1 - (ρ : ℂ) * v = (ρ : ℂ) * (Complex.exp (θ * Complex.I) * v - v) := by
        simp only [γ]; ring
      rw [e0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ4.1])]
      calc ρ * ‖Complex.exp (θ * Complex.I) * v - v‖ ≤ 2 * d :=
            mul_le_mul (by linarith [hρ.2]) (hnear.trans hθd.le) (norm_nonneg _) (by norm_num)
        _ ≤ r := hdr
    have hoff : e (γ θ) ∈ offCores P F.core := by
      refine ⟨?_, fun j => ?_⟩
      · by_contra h
        have hmem := he.box_subset (hγbox θ)
        rcases hx.1.lt_or_eq with h' | h'
        · exact h ((he.isLevelChart.pos_iff _ hmem).2 h').le
        · exact h ((he.isLevelChart.eq_zero_iff _ hmem).2 h'.symm).ge
      · rcases eq_or_ne j i with rfl | hj
        · obtain ⟨h1, h2⟩ := he.core_iff _ (hγbox θ) hx.1
          by_contra h
          have h3 := h1.1 (le_of_lt (not_le.1 h))
          rw [hγn] at h3 h2
          exact (not_le.1 h).ne' (h2.2 (le_antisymm h3 hρ.1))
        · exact (he.core_neg j hj _ (hγbox θ) hx.1).le
    have h1 : F.disc (e (γ θ)) = 1 := by
      have hn := F.norm_eq_one _ hoff
      refine Complex.ext ?_ (by simpa [f] using hf0)
      have h2 : (F.disc (e (γ θ))).re * (F.disc (e (γ θ))).re +
          (F.disc (e (γ θ))).im * (F.disc (e (γ θ))).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      rw [show (F.disc (e (γ θ))).im = 0 from hf0] at h2
      rw [Complex.one_re]
      nlinarith
    have hmem := ((he.disc_iff _ (hγbox θ) hx.1).1 ⟨hoff, h1⟩).2
    rw [hγn] at hmem
    have hquot : (γ θ).1 / (ρ : ℂ) = Complex.exp (θ * Complex.I) * v := by
      simp only [γ, mul_assoc]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [hρ4.1]))
    rw [hquot] at hmem
    have heq : Complex.exp (θ * Complex.I) * v = v := by
      by_contra h
      linarith [hgM _ hmem h]
    have h2 := congrArg Complex.arg (show Complex.exp (θ * Complex.I) = 1 from
      mul_right_cancel₀ hv0 (heq.trans (one_mul v).symm))
    have hπ := Real.two_le_pi
    have hθ1 := abs_lt.1 hθd
    rw [Complex.arg_exp_mul_I, Complex.arg_one, (toIocMod_eq_self _).2
      ⟨by linarith, by linarith⟩] at h2
    exact hθ0 h2
  obtain ⟨κ₀, hκ₀, hd₀⟩ : ∃ κ₀, 0 < σ * κ₀ ∧ HasDerivAt (fun θ => f (γ θ)) κ₀ 0 := by
    refine ⟨ρ * κ (ρ, p.2), ?_, ?_⟩
    · have := hσ (ρ, p.2) ⟨⟨hρ.1, by linarith [hρ.2]⟩, hx⟩
      nlinarith [hρ.1]
    have hγd : HasDerivAt γ ((ρ : ℂ) * Complex.I * v, 0) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
      have h1 := ((h0.cexp.const_mul (ρ : ℂ)).mul_const v).prodMk (hasDerivAt_const (0 : ℝ) p.2)
      simpa [γ] using h1
    have h0 : γ 0 = ((ρ : ℂ) * v, p.2) := by simp [γ]
    have h := ((by rw [h0]; exact hd ρ p.2 hρ4 hx :
      HasFDerivAt f (fderiv ℝ f ((ρ : ℂ) * v, p.2)) (γ 0))).comp_hasDerivAt (0 : ℝ) hγd
    refine h.congr_deriv ?_
    rw [hform ρ p.2 ⟨hρ4.1, by linarith [hρ.2]⟩ hx]
    have e3 : v⁻¹ * ((ρ : ℂ) * Complex.I * v) = (ρ : ℂ) * Complex.I := by field_simp
    rw [e3]
    simp [mul_comm]
  set θ := (p.1 / v).arg with hθdef
  have hf0 : f (γ 0) = 0 := by
    simpa [γ] using hzero ρ p.2 hρ4 hx
  by_cases hθ0 : θ = 0
  · have : (F.disc (e p)).im = 0 := by rw [hp, hθ0]; exact hf0
    simp [hθ0, this]
  have hfne : f (γ θ) ≠ 0 := hne' θ hθ0 hθ
  -- on the arc from the ray to the point the equation has one sign, that of its first derivative
  have hsign : 0 < θ * (σ * f (γ θ)) := by
    by_contra hneg
    have hcont : ContinuousOn (fun t => f (γ t)) (uIcc 0 θ) :=
      hfs.continuousOn.comp (by fun_prop) fun t _ => he.box_subset (hγbox t)
    have hslope : Tendsto (slope (fun t => f (γ t)) 0) (𝓝[≠] 0) (𝓝 κ₀) :=
      hasDerivAt_iff_tendsto_slope.1 hd₀
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t * (σ * f (γ t)) := by
      filter_upwards [(hslope.const_mul σ).eventually_const_lt hκ₀, self_mem_nhdsWithin]
        with t ht ht0
      rw [slope_def_field, hf0, sub_zero, sub_zero] at ht
      have e2 : t * (σ * f (γ t)) = σ * (f (γ t) / t) * (t * t) := by
        field_simp
      rw [e2]
      exact mul_pos ht (mul_self_pos.2 ht0)
    obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hκ₀
    have hgc : ContinuousOn (fun t => σ * f (γ t)) (uIcc 0 θ) := continuousOn_const.mul hcont
    have hg0 : ∀ t ∈ uIcc 0 θ, t ≠ 0 → σ * f (γ t) ≠ 0 := fun t ht ht0 =>
      mul_ne_zero hσ0 (hne' t ht0 (lt_of_le_of_lt (by simpa using abs_sub_left_of_mem_uIcc ht) hθ))
    rcases lt_or_gt_of_ne hθ0 with h | h
    · set t₀ := max θ (-(δ / 2))
      have ht₀ : t₀ < 0 := max_lt h (by linarith)
      have h1 : 0 < t₀ * (σ * f (γ t₀)) := hδt (by
        rw [Real.dist_eq, sub_zero, abs_of_neg ht₀]
        linarith [le_max_right θ (-(δ / 2))]) ht₀.ne
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (le_max_left θ (-(δ / 2)))
        (hgc.mono (by rw [uIcc_of_ge h.le]; exact Icc_subset_Icc le_rfl ht₀.le))
        (show (0 : ℝ) ∈ Icc (σ * f (γ t₀)) (σ * f (γ θ)) from
          ⟨le_of_not_gt fun h' => h1.not_ge (mul_nonpos_of_nonpos_of_nonneg ht₀.le h'.le),
            le_of_not_gt fun h' => hneg (mul_pos_of_neg_of_neg h h')⟩)
      exact hg0 z (by rw [uIcc_of_ge h.le]; exact ⟨hz.1, hz.2.trans ht₀.le⟩)
        (fun e => by linarith [hz.2]) hz0
    · set t₀ := min θ (δ / 2)
      have ht₀ : 0 < t₀ := lt_min h (by linarith)
      have h1 : 0 < t₀ * (σ * f (γ t₀)) := hδt (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₀]
        linarith [min_le_right θ (δ / 2)]) ht₀.ne'
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (min_le_left θ (δ / 2))
        (hgc.mono (by rw [uIcc_of_le h.le]; exact Icc_subset_Icc ht₀.le le_rfl))
        (show (0 : ℝ) ∈ Icc (σ * f (γ θ)) (σ * f (γ t₀)) from
          ⟨le_of_not_gt fun h' => hneg (mul_pos h h'),
            le_of_not_gt fun h' => h1.not_ge (mul_nonpos_of_nonneg_of_nonpos ht₀.le h'.le)⟩)
      exact hg0 z (by rw [uIcc_of_le h.le]; exact ⟨ht₀.le.trans hz.1, hz.2⟩)
        (fun e => by linarith [hz.1]) hz0
  have hp' : (F.disc (e p)).im = f (γ θ) := by rw [← hp]
  rw [hp']
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, iff_of_false hθ0 hfne⟩
  · exact pos_of_mul_pos_right hsign h.le
  · exact pos_of_mul_pos_left hsign h.le

/-- Adapted equations at the ray of `v`: global functions that are the angle, the last coordinate
and a function `w` of it near the segment `e (v, [0, c])`, with the zeros, the signs and up to
positive factors the differentials of the originals. -/
theorem Frame.IsFingerChart.exists_adapted {F : Frame O P} {φ : N → ℂ} (hφ : P.IsSheet φ)
    {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsFingerChart φ i M Lv e) {v : ℂ} (hv : v ∈ M) {c : ℝ} (hc : c < 1) :
    ∃ (q h u : N → ℝ) (w : ℝ → ℝ) (σ : ℝ), σ ≠ 0 ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x ∈ Icc (0 : ℝ) c, ∀ᶠ y in 𝓝 (e (v, x)), q y = ((e.symm y).1 / v).arg ∧
        h y = (e.symm y).2 ∧ u y = w (e.symm y).2) ∧
      (∀ y, (0 < h y ↔ 0 < P.height y) ∧ (h y = 0 ↔ P.height y = 0)) ∧
      (∀ y, P.height y = 0 → ∃ a : ℝ, 0 < a ∧ ∀ X, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y X =
        (a * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y X) : ℝ)) ∧
      (∀ y, 0 ≤ P.height y → φ y = 1 →
        (∃ a : ℝ, 0 < a ∧ ∀ X, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y X =
          (a * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y X) : ℝ)) ∧
        ∀ᶠ z in 𝓝 y, (0 < u z ↔ 0 < (φ z).im) ∧ (u z = 0 ↔ (φ z).im = 0)) ∧
      (∀ y ∈ offCores P F.core, 0 < (F.disc y).re →
        (0 < q y ↔ 0 < σ * (F.disc y).im) ∧ (q y = 0 ↔ (F.disc y).im = 0)) ∧
      ∀ y ∈ discSet P F.core F.disc, ∃ a : ℝ, 0 < a ∧ ∀ X, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q y X =
        (a * (σ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (F.disc z).im) y X)) : ℝ) := by
  obtain ⟨σ, d, hσ, hd, hdiscd, hdiscs⟩ := he.exists_raySign hv
  obtain ⟨s₁, hclimb⟩ := he.climbs
  have hvn := he.norm_ray v hv
  have hv0 : v ≠ 0 := fun h => by simp [h] at hvn
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ > 0, ∀ Z ∈ closedBall v δ,
      |(Z / v).arg| < d ∧ ‖Z‖ < 1 + min d 1 ∧ 0 < (Z / v).re := by
    refine nhds_basis_closedBall.eventually_iff.1 ?_
    have hc : Continuous fun Z : ℂ => Z / v := continuous_id.div_const v
    have h1 : Complex.slitPlane ∈ 𝓝 (v / v) := by
      rw [div_self hv0]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
    have harg : ContinuousAt (fun Z : ℂ => (Z / v).arg) v :=
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (mem_of_mem_nhds h1))
        hc.continuousAt
    refine (harg.abs.eventually (gt_mem_nhds (by simpa [div_self hv0] using hd))).and
      ((continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖v‖ < 1 + min d 1 by rw [hvn]; linarith [lt_min hd one_pos]))).and
      ((Complex.continuous_re.comp hc).continuousAt.eventually (lt_mem_nhds ?_)))
    simp [div_self hv0]
  set c' := (1 + c) / 2
  set Kc : Set (ℂ × ℝ) := closedBall v δ ×ˢ Icc (-(1 / 2)) c'
  set Vi : Set (ℂ × ℝ) := ball v δ ×ˢ Ioo (-(1 / 2)) c'
  have hKc : IsCompact Kc := (isCompact_closedBall v δ).prod isCompact_Icc
  have hKfacts : ∀ p ∈ Kc, |(p.1 / v).arg| < d ∧ ‖p.1‖ < 1 + min d 1 ∧ 0 < (p.1 / v).re ∧
      |p.2| < 1 := fun p hp => ⟨(hδd _ hp.1).1, (hδd _ hp.1).2.1, (hδd _ hp.1).2.2,
    abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2, show c' < 1 by simp only [c']; linarith]⟩⟩
  have hKbox : ∀ p ∈ Kc, p ∈ fingerBox := fun p hp =>
    ⟨by linarith [(hKfacts p hp).2.1, min_le_right d 1], (hKfacts p hp).2.2.2.le⟩
  have hKsrc : Kc ⊆ e.source := fun p hp => he.box_subset (hKbox p hp)
  set K : Set N := e '' Kc
  have hK : IsCompact K := hKc.image_of_continuousOn (e.continuousOn.mono hKsrc)
  set S : Set N := e '' ({v} ×ˢ Icc 0 c)
  have hVi : Vi ⊆ Kc := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hSV : ({v} : Set ℂ) ×ˢ Icc 0 c ⊆ Vi := fun p hp => by
    refine ⟨?_, by linarith [hp.2.1], ?_⟩
    · rw [mem_singleton_iff.1 hp.1]; exact mem_ball_self hδ
    · linarith [hp.2.2, show c < c' by simp only [c']; linarith]
  have hS : IsCompact S := (isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
    (e.continuousOn.mono ((hSV.trans hVi).trans hKsrc))
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (⊤ : ℕ∞)) (𝓡 3) hS.isClosed ((image_mono hSV).trans
      (interior_maximal (image_mono hVi)
        (e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) (hVi.trans hKsrc))) :
      S ⊆ interior K)
  have hts : tsupport χ ⊆ K := closure_minimal (fun y hy => by_contra fun hn => hy (hχ0 y hn))
    hK.isClosed
  set Ω : Set (ℂ × ℝ) := e.source ∩ {p | 0 < (p.1 / v).re ∧ |p.2| < 1}
  have hΩ : IsOpen Ω := e.open_source.inter ((isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_fst.div_const v))).inter
      (isOpen_lt continuous_snd.abs continuous_const))
  set U : Set N := e '' Ω
  have hU : IsOpen U := e.isOpen_image_of_subset_source hΩ inter_subset_left
  have hKU : K ⊆ U :=
    image_mono fun p hp => ⟨hKsrc hp, (hKfacts p hp).2.2.1, (hKfacts p hp).2.2.2⟩
  have hχU : tsupport χ ⊆ U := hts.trans hKU
  have hUt : U ⊆ e.target := by rintro _ ⟨p, hp, rfl⟩; exact e.map_source hp.1
  have hsymm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm U :=
    he.isLevelChart.contMDiffOn_symm.mono hUt
  have hUΩ : MapsTo e.symm U Ω := by
    rintro _ ⟨p, hp, rfl⟩; rwa [e.left_inv hp.1]
  set w : ℝ → ℝ := fun x => (φ (e (2 * v, x))).im
  have hf : ContDiffOn ℝ ∞ (fun p => (φ (e p)).im) e.source :=
    ((Complex.imCLM.contMDiff.comp hφ.contMDiff).comp_contMDiffOn
      he.isLevelChart.contMDiffOn).contDiffOn
  have h2v : ∀ x : ℝ, |x| < 1 → ((2 * v, x) : ℂ × ℝ) ∈ fingerBox := fun x hx =>
    ⟨by norm_num [hvn], hx.le⟩
  have hqa : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => (p.1 / v).arg) Ω := fun p hp => by
    refine ((Complex.imCLM.contDiff.contDiffAt.comp p (((Complex.contDiffAt_log
      (Complex.mem_slitPlane_iff.2 (.inl hp.2.1))).restrict_scalars ℝ).comp p
        (contDiffAt_fst.div_const v))).congr_of_eventuallyEq ?_).contDiffWithinAt
    exact Eventually.of_forall fun q => by simp [Complex.log_im]
  have hwa : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => w p.2) Ω :=
    hf.comp (contDiffOn_const.prodMk contDiff_snd.contDiffOn)
      fun p hp => he.box_subset (h2v _ hp.2.2)
  set qa : N → ℝ := fun y => ((e.symm y).1 / v).arg
  set ha : N → ℝ := fun y => (e.symm y).2
  set ua : N → ℝ := fun y => w (e.symm y).2
  have hqaU : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ qa U := hqa.contMDiffOn.comp hsymm hUΩ
  have hhaU : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ ha U :=
    (contDiff_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ)).contMDiff.comp_contMDiffOn hsymm
  have huaU : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ ua U := hwa.contMDiffOn.comp hsymm hUΩ
  have hdim : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (F.disc z).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hqb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => σ * (F.disc z).im := contMDiff_const.mul hdim
  have hφim : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have hheight := P.isCompactSide.contMDiff
  have hdat : ∀ {g : N → ℝ}, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U → ∀ y ∈ U,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y := fun hg y hy =>
    (hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hσd : ∀ y X, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => σ * (F.disc z).im) y X =
      (σ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (F.disc z).im) y X) : ℝ) := fun y X =>
    DFunLike.congr_fun ((hdim.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul σ).mfderiv X
  have hoff : ∀ y ∉ tsupport χ, χ =ᶠ[𝓝 y] (0 : N → ℝ) := fun y hy =>
    notMem_tsupport_iff_eventuallyEq.1 hy
  refine ⟨blend χ qa fun z => σ * (F.disc z).im, blend χ ha P.height,
    blend χ ua fun z => (φ z).im, w, σ, hσ,
    contMDiff_blend χ.contMDiff hqb hU hχU hqaU,
    contMDiff_blend χ.contMDiff hheight hU hχU hhaU,
    contMDiff_blend χ.contMDiff hφim hU hχU huaU, fun x hx => ?_, fun y => ?_, fun y hy => ?_,
    fun y hy0 hy1 => ?_, fun y hy hre => ?_, fun y hy => ?_⟩
  · filter_upwards [nhds_le_nhdsSet (mem_image_of_mem e (mk_mem_prod (mem_singleton v) hx)) hχ1]
      with y hy
    exact ⟨blend_of_one hy, blend_of_one hy, blend_of_one hy⟩
  · by_cases hy : χ y = 0
    · simp [blend_of_zero hy]
    obtain ⟨p, hp, rfl⟩ := hts (subset_tsupport _ hy)
    refine blend_sign (hχ _) ?_ ?_ <;> simp only [ha, e.left_inv (hKsrc hp)]
    exacts [(he.isLevelChart.pos_iff p (hKsrc hp)).symm,
      (he.isLevelChart.eq_zero_iff p (hKsrc hp)).symm]
  · by_cases hyt : y ∈ tsupport χ
    · obtain ⟨p, hp, rfl⟩ := hts hyt
      have hsrc := hKsrc hp
      have hp2 : p.2 = 0 := (he.isLevelChart.eq_zero_iff p hsrc).1 hy
      have hh : ContDiffOn ℝ ∞ (P.height ∘ e) e.source :=
        (hheight.comp_contMDiffOn he.isLevelChart.contMDiffOn).contDiffOn
      have hL : HasFDerivAt (P.height ∘ e) (fderiv ℝ (P.height ∘ e) p) p :=
        ((hh.contDiffAt (e.open_source.mem_nhds hsrc)).differentiableAt (by simp)).hasFDerivAt
      set L := fderiv ℝ (P.height ∘ e) p
      have hLform : ∀ u, L u = u.2 * L (0, 1) := eq_smul_snd hL (by
        filter_upwards [e.open_source.mem_nhds hsrc] with q hq h
        exact (he.isLevelChart.eq_zero_iff q hq).2 (h.trans hp2))
      have hb : ∀ X, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (e p) X =
          L (show ℂ × ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e p) X) :=
        mfderiv_eq_comp_symm (e.map_source hsrc) he.isLevelChart.contMDiffOn_symm
          (by rw [e.left_inv hsrc]; exact hL)
      have hl : 0 < L (0, 1) := by
        have hne : L (0, 1) ≠ 0 := fun h0 => P.isCompactSide.regular _ hy
          (ContinuousLinearMap.ext fun X => (hb X).trans (by rw [hLform, h0, mul_zero]; rfl))
        refine hne.symm.lt_of_le ?_
        have hg : HasDerivAt (fun t : ℝ => P.height (e (p.1, t))) (L (0, 1)) p.2 :=
          (show HasFDerivAt (P.height ∘ e) L (p.1, p.2) from hL).comp_hasDerivAt p.2
            ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        refine ge_of_tendsto (hg.tendsto_slope.mono_left
          (nhdsWithin_mono p.2 fun t (ht : t ∈ Ioi p.2) => ne_of_gt ht)) ?_
        filter_upwards [nhdsWithin_le_nhds (((continuous_const.prodMk continuous_id).tendsto p.2
          ).eventually (e.open_source.mem_nhds (show (p.1, p.2) ∈ e.source from hsrc))),
          self_mem_nhdsWithin] with t ht (ht2 : p.2 < t)
        rw [slope_def_field, show P.height (e (p.1, p.2)) = 0 from hy, sub_zero]
        exact (div_pos ((he.isLevelChart.pos_iff _ ht).2 (hp2 ▸ ht2)) (sub_pos.2 ht2)).le
      refine mfderiv_blend (χ.contMDiff.mdifferentiableAt (by simp))
        (hheight.mdifferentiableAt (by simp)) (hχ _) (hdat hhaU _ (hKU (mem_image_of_mem e hp)))
        (by simp [ha, e.left_inv hsrc, hp2, hy]) (inv_pos.2 hl) fun X => ?_
      rw [hb, mfderiv_eq_comp_symm (f := ha) (L := ContinuousLinearMap.snd ℝ ℂ ℝ)
        (e.map_source hsrc) he.isLevelChart.contMDiffOn_symm ?_ X]
      · generalize (show ℂ × ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e p) X) = Y
        show Y.2 = (L (0, 1))⁻¹ * L Y
        rw [hLform Y]
        field_simp
      · rw [e.left_inv hsrc]
        exact hasFDerivAt_snd.congr_of_eventuallyEq
          ((e.eventually_left_inverse hsrc).mono fun q hq => by simp [ha, hq])
    · refine ⟨1, one_pos, fun X => ?_⟩
      have hev : blend χ ha P.height =ᶠ[𝓝 y] P.height :=
        (hoff y hyt).mono fun z hz => blend_of_zero hz
      exact (DFunLike.congr_fun hev.mfderiv_eq X).trans
        (one_mul (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y X)).symm
  · by_cases hyt : y ∈ tsupport χ
    · obtain ⟨p, hp, rfl⟩ := hts hyt
      have hsrc := hKsrc hp
      have hp0 : 0 ≤ p.2 := by
        by_contra hn
        rcases hy0.lt_or_eq with h | h
        · exact hn ((he.isLevelChart.pos_iff p hsrc).1 h).le
        · exact hn ((he.isLevelChart.eq_zero_iff p hsrc).1 h.symm).ge
      have hLv : p.2 ∈ Lv := (he.sheet_iff p (hKbox p hp) hp0).1 hy1
      have hp2 : 0 < p.2 := (he.levels hLv).1
      have hint : fingerBox ∈ 𝓝 p := by
        refine mem_of_superset (prod_mem_nhds
          ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖p.1‖ < 4 by linarith [(hKfacts p hp).2.1, min_le_right d 1]))
          ((isOpen_lt continuous_abs continuous_const).mem_nhds (hKfacts p hp).2.2.2))
          fun q hq => ⟨le_of_lt hq.1, le_of_lt hq.2⟩
      set f : ℂ × ℝ → ℝ := fun q => (φ (e q)).im
      set g : ℂ × ℝ → ℝ := fun q => w q.2
      have hpΩ : p ∈ Ω := ⟨hsrc, (hKfacts p hp).2.2.1, (hKfacts p hp).2.2.2⟩
      have hzero : ∀ q ∈ fingerBox, q.2 = p.2 → f q = 0 := fun q hq h => by
        simp [f, (he.sheet_iff q hq (h ▸ hp0)).2 (h ▸ hLv)]
      have hf0 : ∀ᶠ q in 𝓝 p, q.2 = p.2 → f q = 0 := eventually_of_mem hint hzero
      have hg0 : ∀ᶠ q in 𝓝 p, q.2 = p.2 → g q = 0 := Eventually.of_forall fun q h => by
        show f (2 * v, q.2) = 0
        exact hzero _ (h2v _ (h ▸ (hKfacts p hp).2.2.2)) h
      have hfd : HasFDerivAt f (fderiv ℝ f p) p :=
        ((hf.contDiffAt (e.open_source.mem_nhds hsrc)).differentiableAt (by simp)).hasFDerivAt
      have hgd : HasFDerivAt g (fderiv ℝ g p) p :=
        ((hwa.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt (by simp)).hasFDerivAt
      have hline : ∀ Z : ℂ, HasDerivAt (fun t : ℝ => ((Z, t) : ℂ × ℝ)) (0, 1) p.2 := fun Z =>
        (hasDerivAt_const p.2 Z).prodMk (hasDerivAt_id p.2)
      have hsf : 0 < s₁ p.2 * fderiv ℝ f p (0, 1) := by
        have h := hclimb p (hKbox p hp) hLv
        rwa [show deriv (fun x => (φ (e (p.1, x))).im) p.2 = fderiv ℝ f p (0, 1) from
          ((show HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) from hfd).comp_hasDerivAt p.2
            (hline p.1)).deriv] at h
      have hsg : 0 < s₁ p.2 * fderiv ℝ g p (0, 1) := by
        have h := hclimb (2 * v, p.2) (h2v _ (hKfacts p hp).2.2.2) hLv
        rwa [show deriv (fun x => (φ (e (2 * v, x))).im) p.2 = fderiv ℝ g p (0, 1) from
          ((show HasFDerivAt g (fderiv ℝ g p) (p.1, p.2) from hgd).comp_hasDerivAt p.2
            (hline p.1)).deriv] at h
      refine ⟨mfderiv_blend (χ.contMDiff.mdifferentiableAt (by simp))
        (hφim.mdifferentiableAt (by simp)) (hχ _) (hdat huaU _ (hKU (mem_image_of_mem e hp)))
        ?_ (l := fderiv ℝ g p (0, 1) / fderiv ℝ f p (0, 1)) ?_ fun X => ?_, ?_⟩
      · show g (e.symm (e p)) = f p
        rw [e.left_inv hsrc, hg0.self_of_nhds rfl, hf0.self_of_nhds rfl]
      · have h := div_pos hsg hsf
        rwa [mul_div_mul_left _ _ fun h0 => by simp [h0] at hsf] at h
      · rw [mfderiv_eq_comp_symm (f := ua) (L := fderiv ℝ g p) (e.map_source hsrc)
            he.isLevelChart.contMDiffOn_symm ?_ X,
          mfderiv_eq_comp_symm (f := fun z => (φ z).im) (L := fderiv ℝ f p) (e.map_source hsrc)
            he.isLevelChart.contMDiffOn_symm (by rw [e.left_inv hsrc]; exact hfd) X]
        · generalize (show ℂ × ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e p) X) = Y
          show fderiv ℝ g p Y = fderiv ℝ g p (0, 1) / fderiv ℝ f p (0, 1) * fderiv ℝ f p Y
          rw [eq_smul_snd hgd hg0 Y, eq_smul_snd hfd hf0 Y]
          field_simp [show fderiv ℝ f p (0, 1) ≠ 0 from fun h0 => by simp [h0] at hsf]
        · rw [e.left_inv hsrc]
          exact hgd.congr_of_eventuallyEq
            ((e.eventually_left_inverse hsrc).mono fun q hq => by simp [ua, g, hq])
      · have h1 := sign_eq_of_vertical e.open_source hsrc hf hf0 hsf
        have h2 := sign_eq_of_vertical hΩ hpΩ hwa hg0 hsg
        have hsymm' : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
          simpa [e.left_inv hsrc] using (e.continuousAt_symm (e.map_source hsrc)).tendsto
        filter_upwards [hsymm'.eventually (h1.and h2), e.eventually_right_inverse
          (e.map_source hsrc)] with z ⟨hz1, hz2⟩ hz
        simp only [f, hz] at hz1
        exact blend_sign (hχ z) (hz2.1.trans hz1.1.symm) (hz2.2.trans hz1.2.symm)
    · have hev : blend χ ua (fun z => (φ z).im) =ᶠ[𝓝 y] fun z => (φ z).im :=
        (hoff y hyt).mono fun z hz => blend_of_zero hz
      refine ⟨⟨1, one_pos, fun X => ?_⟩, hev.mono fun z hz => ?_⟩
      · exact (DFunLike.congr_fun hev.mfderiv_eq X).trans
          (one_mul (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y X)).symm
      simp [hz]
  · by_cases hy' : χ y = 0
    · simp [blend_of_zero hy', hσ]
    obtain ⟨p, hp, rfl⟩ := hts (subset_tsupport _ hy')
    have hsrc := hKsrc hp
    have hp0 : 0 ≤ p.2 := by
      by_contra hn
      rcases hy.1.lt_or_eq with h | h
      · exact hn ((he.isLevelChart.pos_iff p hsrc).1 h).le
      · exact hn ((he.isLevelChart.eq_zero_iff p hsrc).1 h.symm).ge
    have hρ : 1 ≤ ‖p.1‖ := by
      by_contra! hn
      obtain ⟨h1, h2⟩ := he.core_iff p (hKbox p hp) hp0
      exact hn.ne (h2.1 (le_antisymm (hy.2 i) (h1.2 hn.le)))
    obtain ⟨hpos, hzero⟩ := hdiscs p
      ⟨hρ, (hKfacts p hp).2.1.le.trans (add_le_add le_rfl (min_le_left d 1))⟩
      (hKfacts p hp).1 ⟨hp0, (abs_lt.1 (hKfacts p hp).2.2.2).2.le⟩
    obtain ⟨h1, h2⟩ := blend_sign (a := qa) (b := fun z => σ * (F.disc z).im) (hχ (e p))
      (by simpa [qa, e.left_inv hsrc] using hpos)
      (by simpa [qa, e.left_inv hsrc, hσ] using hzero)
    exact ⟨h1, h2.trans (by simp [hσ])⟩
  · by_cases hyt : y ∈ tsupport χ
    · obtain ⟨p, hp, rfl⟩ := hts hyt
      have hsrc := hKsrc hp
      have hp0 : 0 ≤ p.2 := by
        by_contra hn
        rcases hy.1.1.lt_or_eq with h | h
        · exact hn ((he.isLevelChart.pos_iff p hsrc).1 h).le
        · exact hn ((he.isLevelChart.eq_zero_iff p hsrc).1 h.symm).ge
      have hx : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hp0, (abs_lt.1 (hKfacts p hp).2.2.2).2.le⟩
      have hρ : ‖p.1‖ ∈ Icc (1 : ℝ) (1 + d) :=
        ⟨((he.disc_iff p (hKbox p hp) hp0).1 hy).1,
          (hKfacts p hp).2.1.le.trans (add_le_add le_rfl (min_le_left d 1))⟩
      have him0 : (F.disc (e p)).im = 0 := by simp [show F.disc (e p) = 1 from hy.2]
      have harg := (hdiscs p hρ (hKfacts p hp).1 hx).2.2 him0
      have hρ0 : 0 < ‖p.1‖ := by linarith [hρ.1]
      have hpe : p = (((‖p.1‖ : ℝ) : ℂ) * v, p.2) := by
        refine Prod.ext ?_ rfl
        have h := Complex.norm_mul_exp_arg_mul_I (p.1 / v)
        rw [harg, norm_div, hvn, div_one] at h
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
        show p.1 = _
        rw [h, div_mul_cancel₀ _ hv0]
      obtain ⟨κ, hκ, hκd⟩ := hdiscd ‖p.1‖ p.2 hρ hx
      have hqd := hasFDerivAt_rayAngle hv0 hρ0 p.2
      rw [← hpe] at hκd hqd
      obtain ⟨a, ha, hda⟩ := mfderiv_blend (χ.contMDiff.mdifferentiableAt (by simp))
        (hqb.mdifferentiableAt (by simp)) (hχ _) (hdat hqaU _ (hKU (mem_image_of_mem e hp)))
        (by simp [qa, e.left_inv hsrc, harg, him0]) (inv_pos.2 (mul_pos hρ0 hκ)) (fun X => by
          rw [hσd, mfderiv_eq_comp_symm (f := qa) (e.map_source hsrc)
              he.isLevelChart.contMDiffOn_symm (by
                rw [e.left_inv hsrc]
                exact hqd.congr_of_eventuallyEq ((e.eventually_left_inverse hsrc).mono
                  fun q hq => by simp [qa, hq])) X,
            mfderiv_eq_comp_symm (f := fun z => (F.disc z).im) (e.map_source hsrc)
              he.isLevelChart.contMDiffOn_symm (by rw [e.left_inv hsrc]; exact hκd) X]
          generalize (show ℂ × ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e p) X) = Y
          simp
          field_simp [hσ, show κ ≠ 0 from fun h0 => by simp [h0] at hκ, hρ0.ne'])
      exact ⟨a, ha, fun X => by rw [hda, hσd]⟩
    · refine ⟨1, one_pos, fun X => ?_⟩
      have hev : blend χ qa (fun z => σ * (F.disc z).im) =ᶠ[𝓝 y] fun z => σ * (F.disc z).im :=
        (hoff y hyt).mono fun z hz => blend_of_zero hz
      exact (DFunLike.congr_fun hev.mfderiv_eq X).trans ((hσd y X).trans
        (one_mul (σ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (F.disc z).im) y X))).symm)

end Canon.Sutured

end
