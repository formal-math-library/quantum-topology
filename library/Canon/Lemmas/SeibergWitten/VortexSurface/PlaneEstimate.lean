/-
The linear estimate near a flat vortex in dimension four.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate

/-!
# The linear estimate over a plane

The linear part of the Seiberg-Witten equations near a vortex that is constant along a plane is
bounded below, with one constant for all scales. The mode of the vortex is a variable of its own. In
the squares of the equations the mixed terms are derivatives along the plane, and the terms with the
mode vanish: what remains are the squares of the derivatives along the plane and the estimate of the
linearised vortex equation in each fibre.

## Main results

* `SeibergWitten.VortexSurface.exists_le_plane`: the estimate.
* `SeibergWitten.VortexSurface.integral_linearised_le`: a bound for the linearised vortex equation
  in the fibres, without conditions on the fields.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A real linear map of the plane is bounded by its values at `1` and `I`. -/
private theorem norm_sq_le_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℂ →L[ℝ] V) : ‖L‖ ^ 2 ≤ ‖L 1‖ ^ 2 + ‖L I‖ ^ 2 := by
  have h0 : 0 ≤ ‖L 1‖ ^ 2 + ‖L I‖ ^ 2 := by positivity
  have h1 : ‖L‖ ≤ √(‖L 1‖ ^ 2 + ‖L I‖ ^ 2) := by
    refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    have h2 : L v = v.re • L 1 + v.im • L I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [re_add_im]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt h0, ← normSq_eq_norm_sq, normSq_apply, h2]
    have h3 := norm_add_le (v.re • L 1) (v.im • L I)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h3
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (|v.re| * ‖L I‖ - |v.im| * ‖L 1‖), sq_abs v.re, sq_abs v.im]
  exact (pow_le_pow_left₀ (norm_nonneg L) h1 2).trans_eq (Real.sq_sqrt h0)

/-- The squares of the two linear expressions. -/
private theorem norm_sq_plane {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a a' e e' b d : V) (ρ : ℝ) :
    ‖a + I • a' + (ρ : ℂ) • b‖ ^ 2 + ‖e - I • e' + (ρ : ℂ) • d‖ ^ 2 =
      ‖a‖ ^ 2 + ‖a'‖ ^ 2 + (‖e‖ ^ 2 + ‖e'‖ ^ 2) + ρ ^ 2 * (‖b‖ ^ 2 + ‖d‖ ^ 2) +
        (I * (inner ℂ a a' - inner ℂ a' a) - I * (inner ℂ e e' - inner ℂ e' e) +
          2 * ρ * ((inner ℂ a b + inner ℂ d e) - I * (inner ℂ a' b + inner ℂ d e'))).re := by
  have h (u v : V) : (inner ℂ u v).im = -(inner ℂ v u).im := inner_im_symm (𝕜 := ℂ) u v
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    inner_re_symm (e - I • e')]
  simp only [norm_smul, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_I,
    norm_I, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, RCLike.re_to_complex]
  simp [h a' a, h e' e]
  ring

/-- Integration by parts for the inner product. -/
private theorem integral_inner_fderiv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F G : ℂ × ℂ → V} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport F)
    (v : ℂ × ℂ) :
    (∫ p, inner ℂ (F p) (fderiv ℝ G p v)) + ∫ p, inner ℂ (fderiv ℝ F p v) (G p) = 0 := by
  have h0 : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hF' := (hF.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hG' := (hG.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have h1 : HasCompactSupport fun p => (inner ℂ (F p) (G p) : ℂ) :=
    hc.mono fun p hp h => hp (by simp [h])
  rw [← integral_add, ← AngularForm.integral_fderiv_apply_eq_zero (μ := volume)
    ((hF.inner ℂ hG).of_le (by simp)) h1 v]
  · exact integral_congr_ae (ae_of_all _ fun p => (fderiv_inner_apply ℂ
      (hF.differentiable (by simp) p) (hG.differentiable (by simp) p) v).symm)
  · exact (hF.continuous.inner hG').integrable_of_hasCompactSupport
      (hc.mono fun p hp h => hp (by simp [h]))
  · exact (hF'.inner hG.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).mono fun p hp h => hp (by simp [h]))

/-- The square of a continuous function with compact support is integrable. -/
private theorem integrable_norm_sq {V : Type*} [NormedAddCommGroup V] {g : ℂ → V}
    (hg : Continuous g) (hc : HasCompactSupport g) : Integrable fun z => ‖g z‖ ^ 2 :=
  (hg.norm.pow 2).integrable_of_hasCompactSupport (hc.mono fun z hz h => hz (by simp [h]))

/-- The estimate in one plane, with the derivatives in the base `f` and `g`. -/
private theorem exists_le_slice {κ : ℝ} {q α : ℂ → ℂ} (h : IsVortex κ q α) (hκ : 0 < κ)
    (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi) :
    ∃ c, 0 < c ∧ ∀ (ρ : ℝ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (f g F : ℂ → ℝ),
      ContDiff ℝ ∞ x → ContDiff ℝ ∞ y → HasCompactSupport x → HasCompactSupport y →
      (∀ z, 0 ≤ f z ∧ 0 ≤ g z ∧ f z + g z ≤ F z) → Integrable F →
      ∫ z, inner ℂ (translationMode κ q α z) (x z) = 0 →
      c * ∫ z, (f z + g z + ρ ^ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2 + ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2 +
        ‖del q (fun w => x w 1) z‖ ^ 2 + ‖dbar q (fun w => x w 1) z‖ ^ 2 +
        ‖fderiv ℝ (fun w => y w 0) z‖ ^ 2 + ‖del q (fun w => y w 1) z‖ ^ 2 +
        ‖dbar q (fun w => y w 1) z‖ ^ 2)) ≤
      (∫ z, F z) + ρ ^ 2 * ((∫ z, ‖adjointLinearised κ q α y z‖ ^ 2) +
        ∫ z, ‖linearised κ q α x z‖ ^ 2) := by
  obtain ⟨c, hc, h1⟩ := exists_le_line h hκ
  obtain ⟨m, hm⟩ := h.exists_basis_zeroModes hκ hd
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  refine ⟨min 1 c, by positivity, fun ρ x y f g F hx hy hxc hyc hfg hF hmx => ?_⟩
  set S : ℂ → ℝ := fun z => ‖x z‖ ^ 2 + ‖y z‖ ^ 2 + ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2 +
    ‖del q (fun w => x w 1) z‖ ^ 2 + ‖dbar q (fun w => x w 1) z‖ ^ 2 +
    ‖fderiv ℝ (fun w => y w 0) z‖ ^ 2 + ‖del q (fun w => y w 1) z‖ ^ 2 +
    ‖dbar q (fun w => y w 1) z‖ ^ 2
  have hi {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hc : HasCompactSupport x) :
      Integrable (fun z => ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2) ∧
        Integrable (fun z => ‖del q (fun w => x w 1) z‖ ^ 2) ∧
        Integrable fun z => ‖dbar q (fun w => x w 1) z‖ ^ 2 := by
    have h2 := contDiff_dbar hq (contDiff_apply hx 1)
    have h3 := hasCompactSupport_apply hc
    exact ⟨integrable_norm_sq ((contDiff_apply hx 0).continuous_fderiv (by simp))
      ((h3 0).fderiv (𝕜 := ℝ)), integrable_norm_sq h2.2.continuous
        (.intro (h3 1) fun z hz => (dbar_of_notMem_tsupport hz).2.2),
      integrable_norm_sq h2.1.continuous
        (.intro (h3 1) fun z hz => (dbar_of_notMem_tsupport hz).2.1)⟩
  have hSi : Integrable S := by
    obtain ⟨h2, h3, h4⟩ := hi hx hxc
    obtain ⟨h5, h6, h7⟩ := hi hy hyc
    exact (((((((integrable_norm_sq hx.continuous hxc).add (integrable_norm_sq hy.continuous
      hyc)).add h2).add h3).add h4).add h5).add h6).add h7
  have h2 : c * ∫ z, S z ≤ (∫ z, ‖adjointLinearised κ q α y z‖ ^ 2) +
      ∫ z, ‖linearised κ q α x z‖ ^ 2 := by
    obtain ⟨R, -, hR⟩ := hxc.exists_pos_le_norm
    obtain ⟨R', -, hR'⟩ := hyc.exists_pos_le_norm
    rw [← integral_add
      (integrable_norm_sq (contDiff_adjointLinearised hq hα hy).continuous
        (hasCompactSupport_adjointLinearised hyc))
      (integrable_norm_sq (contDiff_linearised hq hα hx).continuous (.intro hxc fun z hz =>
        (linearised_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hz)).1))]
    have h2 : ∀ e ∈ zeroModes κ q α, ∫ z, inner ℂ (e z) (x z) = 0 := fun e he => by
      obtain ⟨a, rfl⟩ : ∃ a : ℂ, a • translationMode κ q α = e := ⟨m.equivFun ⟨e, he⟩ 0, by
        simpa [hm] using congrArg Subtype.val (m.sum_equivFun ⟨e, he⟩)⟩
      simp [inner_smul_left, integral_const_mul, hmx]
    simpa using h1 1 1 (max R R') (fun _ => x) (fun _ => y) (fun _ => 0) (fun _ => 0) one_pos
      one_pos (hx.comp contDiff_snd) (hy.comp contDiff_snd)
      ⟨fun _ => zero_mem _, continuous_const, by simpa using continuous_const⟩ (fun _ => rfl)
      (fun _ => rfl)
      (fun _ z hz => ⟨hR z ((le_max_left _ _).trans hz), hR' z ((le_max_right _ _).trans hz)⟩)
      continuous_const (fun _ => le_rfl) fun _ e he => by simp [h2 e he]
  have hF0 : 0 ≤ ∫ z, F z :=
    integral_nonneg fun z => (add_nonneg (hfg z).1 (hfg z).2.1).trans (hfg z).2.2
  have hS0 : 0 ≤ ∫ z, S z := integral_nonneg fun z => by positivity
  have h3 : ∫ z, (f z + g z + ρ ^ 2 * S z) ≤ (∫ z, F z) + ρ ^ 2 * ∫ z, S z := by
    rw [← integral_const_mul, ← integral_add hF (hSi.const_mul _)]
    exact integral_mono_of_nonneg (ae_of_all _ fun z => add_nonneg
      (add_nonneg (hfg z).1 (hfg z).2.1) (by positivity)) (hF.add (hSi.const_mul _))
      (ae_of_all _ fun z => add_le_add_left (hfg z).2.2 _)
  calc min 1 c * ∫ z, (f z + g z + ρ ^ 2 * S z)
    _ ≤ min 1 c * ((∫ z, F z) + ρ ^ 2 * ∫ z, S z) := by gcongr
    _ = min 1 c * (∫ z, F z) + ρ ^ 2 * (min 1 c * ∫ z, S z) := by ring
    _ ≤ 1 * (∫ z, F z) + ρ ^ 2 * (c * ∫ z, S z) := by
      gcongr
      exacts [min_le_left _ _, min_le_right _ _]
    _ ≤ _ := by rw [one_mul]; gcongr

variable {κ : ℝ} {q α : ℂ → ℂ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The derivative in the base along a line. -/
private theorem hasDerivAt_base {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℂ × ℂ → V} (hF : ContDiff ℝ ∞ F) (b z v : ℂ) :
    HasDerivAt (fun s : ℝ => F (b + s • v, z)) (fderiv ℝ F (b, z) (v, 0)) 0 := by
  simpa [HasLineDerivAt] using
    (hF.differentiable (by simp) (b, z)).hasFDerivAt.hasLineDerivAt (v, (0 : ℂ))

/-- A family over the plane restricts to families over lines. -/
private theorem contDiff_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℂ × ℂ → V} (hF : ContDiff ℝ ∞ F) (b v : ℂ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => F (b + p.1 • v, p.2) :=
  hF.comp (by fun_prop)

/-- The members of a family with compact support have compact support. -/
private theorem hasCompactSupport_slice {V : Type*} [Zero V] {F : ℂ × ℂ → V}
    (hF : HasCompactSupport F) (b : ℂ) : HasCompactSupport fun z => F (b, z) :=
  hF.comp_isClosedEmbedding (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight b)
    (isClosedMap_prodMk_left b))

/-- The linear expressions have compact support. -/
private theorem hasCompactSupport_linearised
    (hx : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) :
    HasCompactSupport (fun p : ℂ × ℂ => linearised κ q α (x p.1) p.2) ∧
      HasCompactSupport fun p : ℂ × ℂ => adjointLinearised κ q α (x p.1) p.2 := by
  have h1 (p : ℂ × ℂ) (hp : p ∉ tsupport fun p : ℂ × ℂ => x p.1 p.2) :=
    linearised_of_eventuallyEq_zero (κ := κ) (q := q) (α := α)
      ((continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.1 hp) : ∀ᶠ z in 𝓝 p.2, x p.1 z = 0)
  exact ⟨.intro hx fun p hp => (h1 p hp).1, .intro hx fun p hp => (h1 p hp).2⟩

/-- The formal adjoint commutes with the derivatives in the base. -/
private theorem fderiv_adjointLinearised (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2) (b z v : ℂ) :
    fderiv ℝ (fun p : ℂ × ℂ => adjointLinearised κ q α (y p.1) p.2) (b, z) (v, 0) =
      adjointLinearised κ q α (fun w => fderiv ℝ (fun p : ℂ × ℂ => y p.1 p.2) (b, w) (v, 0)) z := by
  have h1 := hasDerivAt_base (contDiff_adjointLinearised_family (κ := κ) hq hα hy) b z v
  have h2 := hasDerivAt_adjointLinearised (κ := κ) (q := q) (α := α)
    (y := fun s w => y (b + s • v) w) (contDiff_line hy b v) 0 z
  rw [h1.unique h2]
  congr 1
  funext w
  exact (hasDerivAt_base hy b w v).deriv

/-- The mixed terms are derivatives. -/
private theorem integral_inner_add (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) (v : ℂ) :
    (∫ p : ℂ × ℂ, inner ℂ (fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) p (v, 0))
        (adjointLinearised κ q α (y p.1) p.2)) +
      ∫ p : ℂ × ℂ, inner ℂ (linearised κ q α (x p.1) p.2)
        (fderiv ℝ (fun p : ℂ × ℂ => y p.1 p.2) p (v, 0)) = 0 := by
  have hB := contDiff_adjointLinearised_family (κ := κ) hq hα hy
  have hD := contDiff_linearised_family (κ := κ) hq hα hx
  have hY := (hy.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := (v, (0 : ℂ))))
  refine Eq.trans ?_ ((add_comm _ _).trans (integral_inner_fderiv hx hB hxc (v, 0)))
  congr 1
  rw [Measure.volume_eq_prod, integral_prod, integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only [fderiv_adjointLinearised hq hα hy]
    exact integral_inner_linearised hq hα (contDiff_slice hx b)
      (hY.comp (contDiff_prodMk_right b)) (.inl (hasCompactSupport_slice hxc b))
  · exact (hx.continuous.inner ((hB.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (hxc.mono fun p hp h => hp (by simp [h]))
  · exact (hD.continuous.inner hY.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_linearised (κ := κ) (q := q) (α := α) hxc).1.mono fun p hp h =>
        hp (by simp [h]))

/-- The derivatives in two directions have a real inner product. -/
private theorem integral_inner_fderiv_comm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {F : ℂ × ℂ → V} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (u v : ℂ × ℂ) : ∫ p, inner ℂ (fderiv ℝ F p u) (fderiv ℝ F p v) =
      ∫ p, inner ℂ (fderiv ℝ F p v) (fderiv ℝ F p u) := by
  have h1 (v : ℂ × ℂ) : ContDiff ℝ ∞ fun p => fderiv ℝ F p v :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h2 (u v p : ℂ × ℂ) : fderiv ℝ (fun p => fderiv ℝ F p v) p u =
      fderiv ℝ (fderiv ℝ F) p u v :=
    congrArg (fun L : ℂ × ℂ →L[ℝ] V => L u) ((ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp p
      ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt).fderiv
  have h3 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have h4 := integral_inner_fderiv hF (h1 v) hc u
  have h5 := integral_inner_fderiv hF (h1 u) hc v
  simp only [h2, fun p => hF.contDiffAt.isSymmSndFDerivAt h3 (x := p) u v] at h4 h5
  exact add_left_cancel (h4.trans h5.symm)

/-- The integral of the squares of the two linear expressions. -/
private theorem integral_norm_sq_plane {a a' e e' b d : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)}
    (ha : MemLp a 2) (ha' : MemLp a' 2) (he : MemLp e 2) (he' : MemLp e' 2) (hb : MemLp b 2)
    (hd : MemLp d 2) (haa : ∫ p, inner ℂ (a p) (a' p) = ∫ p, inner ℂ (a' p) (a p))
    (hee : ∫ p, inner ℂ (e p) (e' p) = ∫ p, inner ℂ (e' p) (e p))
    (hab : (∫ p, inner ℂ (a p) (b p)) + ∫ p, inner ℂ (d p) (e p) = 0)
    (hab' : (∫ p, inner ℂ (a' p) (b p)) + ∫ p, inner ℂ (d p) (e' p) = 0) (ρ : ℝ) :
    ∫ p, (‖a p + I • a' p + (ρ : ℂ) • b p‖ ^ 2 + ‖e p - I • e' p + (ρ : ℂ) • d p‖ ^ 2) =
      (∫ p, ‖a p‖ ^ 2) + (∫ p, ‖a' p‖ ^ 2) + ((∫ p, ‖e p‖ ^ 2) + ∫ p, ‖e' p‖ ^ 2) +
        ρ ^ 2 * ((∫ p, ‖b p‖ ^ 2) + ∫ p, ‖d p‖ ^ 2) := by
  have h1 : MemLp (a + I • a' + (ρ : ℂ) • b) 2 := (ha.add (ha'.const_smul I)).add (hb.const_smul _)
  have h2 : MemLp (e - I • e' + (ρ : ℂ) • d) 2 := (he.sub (he'.const_smul I)).add (hd.const_smul _)
  have h3 := norm_sq_plane (ha.toLp a) (ha'.toLp a') (he.toLp e) (he'.toLp e') (hb.toLp b)
    (hd.toLp d) ρ
  rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
    ← MemLp.toLp_const_smul, ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_sub,
    ← MemLp.toLp_add] at h3
  simp only [norm_toLp_sq, inner_toLp, haa, hee, hab, hab'] at h3
  refine (integral_add ((memLp_two_iff_integrable_sq_norm h1.1).1 h1)
    ((memLp_two_iff_integrable_sq_norm h2.1).1 h2)).trans (h3.trans ?_)
  simp

/-- The integral of the squares in one plane, with a multiple of an orthogonal field. -/
private theorem integral_norm_sq_add_smul {u v m : ℂ → EuclideanSpace ℂ (Fin 2)} (hu : MemLp u 2)
    (hv : MemLp v 2) (hm : MemLp m 2) (hmu : ∫ z, inner ℂ (m z) (u z) = 0) (a : ℂ) :
    ∫ z, (‖u z + a • m z‖ ^ 2 + ‖v z‖ ^ 2) =
      (∫ z, ‖u z‖ ^ 2) + (∫ z, ‖v z‖ ^ 2) + ‖a‖ ^ 2 * ∫ z, ‖m z‖ ^ 2 := by
  have h := integral_norm_sq_line (a := 0) (e := 0) MemLp.zero hu hv MemLp.zero (hm.const_smul a)
    (by simp) (by simp [inner_smul_left, integral_const_mul, hmu]) 1
  simpa [norm_smul, mul_pow, integral_const_mul] using h

/-- The integrals of a square over the planes. -/
private theorem integrable_integral_norm_sq {F : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)}
    (hF : Continuous F) (hc : HasCompactSupport F) :
    Integrable (fun b => ∫ z, ‖F (b, z)‖ ^ 2) ∧ ∫ b, ∫ z, ‖F (b, z)‖ ^ 2 = ∫ p, ‖F p‖ ^ 2 := by
  have h : Integrable (fun p => ‖F p‖ ^ 2) ((volume : Measure ℂ).prod volume) :=
    (hF.norm.pow 2).integrable_of_hasCompactSupport (hc.mono fun p hp h => hp (by simp [h]))
  exact ⟨h.integral_prod_left, (integral_prod _ h).symm⟩

/-- The integral of a sum. -/
private theorem integral_sum_eq {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ℂ → ℝ} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) (h₅ : Integrable f₅)
    (h₆ : Integrable f₆) (h₇ : Integrable f₇) (r μ : ℝ) :
    Integrable (fun s => μ * f₁ s + (f₂ s + f₃ s + (f₄ s + f₅ s) + r * (f₆ s + f₇ s))) ∧
      ∫ s, (μ * f₁ s + (f₂ s + f₃ s + (f₄ s + f₅ s) + r * (f₆ s + f₇ s))) =
        μ * (∫ s, f₁ s) + ((∫ s, f₂ s) + (∫ s, f₃ s) + ((∫ s, f₄ s) + ∫ s, f₅ s) +
          r * ((∫ s, f₆ s) + ∫ s, f₇ s)) := by
  have h₈ := (h₂.add h₃).add (h₄.add h₅)
  have h₉ := (h₆.add h₇).const_mul r
  exact ⟨(h₁.const_mul μ).add (h₈.add h₉), (integral_add (h₁.const_mul μ) (h₈.add h₉)).trans
    (congrArg₂ (· + ·) (integral_const_mul _ _) ((integral_add h₈ h₉).trans
      (congrArg₂ (· + ·) ((integral_add (h₂.add h₃) (h₄.add h₅)).trans
        (congrArg₂ (· + ·) (integral_add h₂ h₃) (integral_add h₄ h₅)))
        ((integral_const_mul _ _).trans (congrArg (r * ·) (integral_add h₆ h₇))))))⟩

/-- The integral of the squares of the two linear expressions, with multiples of a mode. -/
private theorem integral_integral_norm_sq {a a' e e' b d : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)}
    {m : ℂ → EuclideanSpace ℂ (Fin 2)} {w : ℂ → ℂ} (ha : Continuous a ∧ HasCompactSupport a)
    (ha' : Continuous a' ∧ HasCompactSupport a') (he : Continuous e ∧ HasCompactSupport e)
    (he' : Continuous e' ∧ HasCompactSupport e') (hb : Continuous b ∧ HasCompactSupport b)
    (hd : Continuous d ∧ HasCompactSupport d) (hm : MemLp m 2)
    (hw : Continuous w ∧ HasCompactSupport w)
    (haa : ∫ p, inner ℂ (a p) (a' p) = ∫ p, inner ℂ (a' p) (a p))
    (hee : ∫ p, inner ℂ (e p) (e' p) = ∫ p, inner ℂ (e' p) (e p))
    (hab : (∫ p, inner ℂ (a p) (b p)) + ∫ p, inner ℂ (d p) (e p) = 0)
    (hab' : (∫ p, inner ℂ (a' p) (b p)) + ∫ p, inner ℂ (d p) (e' p) = 0)
    (hma : ∀ s, ∫ z, inner ℂ (m z) (a (s, z)) = 0) (hma' : ∀ s, ∫ z, inner ℂ (m z) (a' (s, z)) = 0)
    (hmb : ∀ s, ∫ z, inner ℂ (m z) (b (s, z)) = 0) (ρ : ℝ) :
    ∫ s, ∫ z, (‖a (s, z) + I • a' (s, z) + (ρ : ℂ) • b (s, z) + w s • m z‖ ^ 2 +
        ‖e (s, z) - I • e' (s, z) + (ρ : ℂ) • d (s, z)‖ ^ 2) =
      (∫ z, ‖m z‖ ^ 2) * (∫ s, ‖w s‖ ^ 2) + ((∫ p, ‖a p‖ ^ 2) + (∫ p, ‖a' p‖ ^ 2) +
        ((∫ p, ‖e p‖ ^ 2) + ∫ p, ‖e' p‖ ^ 2) +
          ρ ^ 2 * ((∫ p, ‖b p‖ ^ 2) + ∫ p, ‖d p‖ ^ 2)) := by
  have hL {F : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)} (hF : Continuous F ∧ HasCompactSupport F) :
    MemLp F 2 := hF.1.memLp_of_hasCompactSupport hF.2
  have hL' {F : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)} (hF : Continuous F ∧ HasCompactSupport F)
      (s : ℂ) : MemLp (fun z => F (s, z)) 2 :=
    (hF.1.comp (.prodMk_right s)).memLp_of_hasCompactSupport (hasCompactSupport_slice hF.2 s)
  have hU : Continuous (fun p => a p + I • a' p + (ρ : ℂ) • b p) ∧
      HasCompactSupport fun p => a p + I • a' p + (ρ : ℂ) • b p :=
    ⟨(ha.1.add (ha'.1.const_smul I)).add (hb.1.const_smul (ρ : ℂ)),
      (ha.2.add (ha'.2.smul_left (f := fun _ => I))).add (hb.2.smul_left (f := fun _ => (ρ : ℂ)))⟩
  have hW : Continuous (fun p => e p - I • e' p + (ρ : ℂ) • d p) ∧
      HasCompactSupport fun p => e p - I • e' p + (ρ : ℂ) • d p :=
    ⟨(he.1.sub (he'.1.const_smul I)).add (hd.1.const_smul (ρ : ℂ)),
      (he.2.sub (he'.2.smul_left (f := fun _ => I))).add (hd.2.smul_left (f := fun _ => (ρ : ℂ)))⟩
  have hmU (s : ℂ) : ∫ z, inner ℂ (m z) (a (s, z) + I • a' (s, z) + (ρ : ℂ) • b (s, z)) = 0 := by
    have h1 := hL' ha s
    have h2 := (hL' ha' s).const_smul I
    have h3 := (hL' hb s).const_smul (ρ : ℂ)
    refine (inner_toLp hm ((h1.add h2).add h3)).symm.trans ?_
    rw [MemLp.toLp_add (h1.add h2) h3, MemLp.toLp_add h1 h2, MemLp.toLp_const_smul _ (hL' ha' s),
      MemLp.toLp_const_smul _ (hL' hb s), inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_toLp, inner_toLp, inner_toLp, hma, hma', hmb]
    simp
  have h1 (s : ℂ) := integral_norm_sq_add_smul (hL' hU s) (hL' hW s) hm (hmU s) (w s)
  have h2 := integral_norm_sq_plane (hL ha) (hL ha') (hL he) (hL he') (hL hb) (hL hd) haa hee hab
    hab' ρ
  have hU' := integrable_integral_norm_sq hU.1 hU.2
  have hW' := integrable_integral_norm_sq hW.1 hW.2
  have hw' : Integrable fun s => ‖w s‖ ^ 2 :=
    (hw.1.norm.pow 2).integrable_of_hasCompactSupport (hw.2.mono fun p hp h => hp (by simp [h]))
  rw [← h2, integral_add ((memLp_two_iff_integrable_sq_norm (hL hU).1).1 (hL hU))
    ((memLp_two_iff_integrable_sq_norm (hL hW).1).1 (hL hW)), ← hU'.2, ← hW'.2]
  simp only [h1]
  refine ((integral_add (hU'.1.add hW'.1) (hw'.mul_const _)).trans (congrArg₂ (· + ·)
    (integral_add hU'.1 hW'.1) (integral_mul_const _ _))).trans ?_
  ring

/-- The derivative in the base. -/
private theorem fderiv_base {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℂ → ℂ → V}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (b z v : ℂ) :
    fderiv ℝ (fun b => x b z) b v = fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z) (v, 0) := by
  have h := HasFDerivAt.comp (g := fun p : ℂ × ℂ => x p.1 p.2) (f := fun b => (b, z)) b
    (hx.differentiable (by simp) (b, z)).hasFDerivAt (hasFDerivAt_prodMk_left b z)
  exact congrArg (fun L : ℂ →L[ℝ] V => L v) h.fderiv

/-- A field that is orthogonal to a function in each plane has orthogonal derivatives. -/
private theorem integral_inner_fderiv_eq_zero {m : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hm : ContDiff ℝ ∞ m) (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (h0 : ∀ b, ∫ z, inner ℂ (m z) (x b z) = 0) (b v : ℂ) :
    ∫ z, inner ℂ (m z) (fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z) (v, 0)) = 0 := by
  obtain ⟨R, -, hR⟩ := hxc.exists_pos_le_norm
  have h1 := hasDerivAt_integral (R := R) ((hm.comp contDiff_snd).inner ℂ (contDiff_line hx b v))
    (fun t z hz => by
      have h2 : x (b + t • v) z = 0 := hR (b + t • v, z) (hz.trans (le_max_right _ _))
      exact (congrArg (inner ℂ (m z)) h2).trans (inner_zero_right _)) 0
  have h2 (z : ℂ) : deriv (fun s : ℝ => inner ℂ (m z) (x (b + s • v) z)) 0 =
      inner ℂ (m z) (fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z) (v, 0)) := by
    simpa using ((hasDerivAt_const 0 (m z)).inner ℂ (hasDerivAt_base hx b z v)).deriv
  simp only [Function.comp_apply, h0, h2] at h1
  exact h1.unique (hasDerivAt_const 0 0)

/-- The derivatives in the base of a smooth family with compact support. -/
private theorem continuous_fderiv_base (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) (v : ℂ) :
    Continuous (fun p => fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) p (v, 0)) ∧
      HasCompactSupport fun p => fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) p (v, 0) :=
  ⟨(hx.continuous_fderiv (by simp)).clm_apply continuous_const, hxc.fderiv_apply ℝ _⟩

/-- The integral of the squares of the equations. -/
private theorem integral_integral_plane (h : IsVortex κ q α) (hκ : 0 < κ) (ρ : ℝ) {w : ℂ → ℂ}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) (hw : Continuous w)
    (hwc : HasCompactSupport w) (hmx : ∀ b, ∫ z, inner ℂ (translationMode κ q α z) (x b z) = 0) :
    ∃ (Q : ℂ → ℝ) (F : ℂ → ℂ → ℝ), Integrable Q ∧ (∀ b, Integrable (F b)) ∧
      (∀ b z, F b z = ‖fderiv ℝ (fun b => x b z) b 1‖ ^ 2 + ‖fderiv ℝ (fun b => x b z) b I‖ ^ 2 +
        (‖fderiv ℝ (fun b => y b z) b 1‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b I‖ ^ 2)) ∧
      (∀ b, Q b = (∫ z, ‖translationMode κ q α z‖ ^ 2) * ‖w b‖ ^ 2 + ((∫ z, F b z) +
        ρ ^ 2 * ((∫ z, ‖adjointLinearised κ q α (y b) z‖ ^ 2) +
          ∫ z, ‖linearised κ q α (x b) z‖ ^ 2))) ∧
      ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b 1 + I • fderiv ℝ (fun b => x b z) b I +
            (ρ : ℂ) • adjointLinearised κ q α (y b) z + w b • translationMode κ q α z‖ ^ 2 +
          ‖fderiv ℝ (fun b => y b z) b 1 - I • fderiv ℝ (fun b => y b z) b I +
            (ρ : ℂ) • linearised κ q α (x b) z‖ ^ 2) = ∫ b, Q b := by
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  have hm := h.contDiff_translationMode
  have hB : Continuous (fun p : ℂ × ℂ => adjointLinearised κ q α (y p.1) p.2) ∧
      HasCompactSupport fun p : ℂ × ℂ => adjointLinearised κ q α (y p.1) p.2 :=
    ⟨(contDiff_adjointLinearised_family hq hα hy).continuous, (hasCompactSupport_linearised hyc).2⟩
  have hD : Continuous (fun p : ℂ × ℂ => linearised κ q α (x p.1) p.2) ∧
      HasCompactSupport fun p : ℂ × ℂ => linearised κ q α (x p.1) p.2 :=
    ⟨(contDiff_linearised_family hq hα hx).continuous, (hasCompactSupport_linearised hxc).1⟩
  have hA := continuous_fderiv_base hx hxc
  have hE := continuous_fderiv_base hy hyc
  have h2 := integral_integral_norm_sq (hA 1) (hA I) (hE 1) (hE I) hB hD
    (h.memLp_translationMode hκ) ⟨hw, hwc⟩ (integral_inner_fderiv_comm hx hxc _ _)
    (integral_inner_fderiv_comm hy hyc _ _)
    (integral_inner_add hq hα hx hy hxc 1) (integral_inner_add hq hα hx hy hxc I)
    (fun b => integral_inner_fderiv_eq_zero hm hx hxc hmx b 1)
    (fun b => integral_inner_fderiv_eq_zero hm hx hxc hmx b I) (fun b =>
      (integral_inner_linearised hq hα hm (contDiff_slice hy b)
        (.inr (hasCompactSupport_slice hyc b))).symm.trans
        (by simp [h.linearised_translationMode hκ.le])) ρ
  have hN {F : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)} (hF : Continuous F ∧ HasCompactSupport F) :=
    integrable_integral_norm_sq hF.1 hF.2
  have hS {F : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)} (hF : Continuous F ∧ HasCompactSupport F)
      (b : ℂ) : Integrable fun z => ‖F (b, z)‖ ^ 2 :=
    integrable_norm_sq (hF.1.comp (.prodMk_right b)) (hasCompactSupport_slice hF.2 b)
  have h3 := integral_sum_eq (integrable_norm_sq hw hwc) (hN (hA 1)).1 (hN (hA I)).1
    (hN (hE 1)).1 (hN (hE I)).1 (hN hB).1 (hN hD).1 (ρ ^ 2)
    (∫ z, ‖translationMode κ q α z‖ ^ 2)
  refine ⟨_, _, h3.1, fun b => ((hS (hA 1) b).add (hS (hA I) b)).add
    ((hS (hE 1) b).add (hS (hE I) b)), fun b z => ?_, fun b => ?_, ?_⟩
  · rw [fderiv_base hx, fderiv_base hx, fderiv_base hy, fderiv_base hy]
    rfl
  · refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
    exact ((integral_add ((hS (hA 1) b).add (hS (hA I) b)) ((hS (hE 1) b).add
      (hS (hE I) b))).trans (congrArg₂ (· + ·) (integral_add (hS (hA 1) b) (hS (hA I) b))
        (integral_add (hS (hE 1) b) (hS (hE I) b)))).symm
  · simp only [fderiv_base hx, fderiv_base hy]
    rw [h3.2, (hN (hA 1)).2, (hN (hA I)).2, (hN (hE 1)).2, (hN (hE I)).2, (hN hB).2, (hN hD).2]
    exact h2

/-- **The linear estimate near a flat vortex in dimension four**, with one constant for all scales
`ρ` and the constant one for the modes. -/
theorem exists_le_plane {κ : ℝ} {q α : ℂ → ℂ} (h : IsVortex κ q α) (hκ : 0 < κ)
    (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi) :
    ∃ c, 0 < c ∧ ∀ (ρ : ℝ) (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (w : ℂ → ℂ),
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) → Continuous w → HasCompactSupport w →
      (∀ b, ∫ z, inner ℂ (translationMode κ q α z) (x b z) = 0) →
      ∫ b, (‖w b‖ ^ 2 * (∫ z, ‖translationMode κ q α z‖ ^ 2) +
          c * ∫ z, (‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 +
            ρ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2 +
            ‖fderiv ℝ (fun w => x b w 0) z‖ ^ 2 + ‖del q (fun w => x b w 1) z‖ ^ 2 +
            ‖dbar q (fun w => x b w 1) z‖ ^ 2 + ‖fderiv ℝ (fun w => y b w 0) z‖ ^ 2 +
            ‖del q (fun w => y b w 1) z‖ ^ 2 + ‖dbar q (fun w => y b w 1) z‖ ^ 2))) ≤
        ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b 1 + I • fderiv ℝ (fun b => x b z) b I +
            (ρ : ℂ) • adjointLinearised κ q α (y b) z + w b • translationMode κ q α z‖ ^ 2 +
          ‖fderiv ℝ (fun b => y b z) b 1 - I • fderiv ℝ (fun b => y b z) b I +
            (ρ : ℂ) • linearised κ q α (x b) z‖ ^ 2) := by
  obtain ⟨c, hc, h1⟩ := exists_le_slice h hκ hd
  refine ⟨c, hc, fun ρ x y w hx hy hxc hyc hw hwc hmx => ?_⟩
  obtain ⟨Q, F, hQ, hF, hFb, hQb, h2⟩ := integral_integral_plane h hκ ρ hx hy hxc hyc hw hwc hmx
  refine le_of_le_of_eq ?_ h2.symm
  refine integral_mono_of_nonneg (ae_of_all _ fun b => by positivity) hQ (ae_of_all _ fun b => ?_)
  have h3 := h1 ρ (x b) (y b) (fun z => ‖fderiv ℝ (fun b => x b z) b‖ ^ 2)
    (fun z => ‖fderiv ℝ (fun b => y b z) b‖ ^ 2) (F b) (contDiff_slice hx b) (contDiff_slice hy b)
    (hasCompactSupport_slice hxc b) (hasCompactSupport_slice hyc b) (fun z => ⟨by positivity,
      by positivity, hFb b z ▸ add_le_add (norm_sq_le_add _) (norm_sq_le_add _)⟩) (hF b) (hmx b)
  rw [hQb, mul_comm]
  exact add_le_add_right h3 _

/-- **The linearised vortex equation in the fibres** is bounded by the equations over the plane. -/
theorem integral_linearised_le (h : IsVortex κ q α) (ρ : ℝ)
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) :
    Integrable (fun b => (∫ z, ‖adjointLinearised κ q α (y b) z‖ ^ 2) +
        ∫ z, ‖linearised κ q α (x b) z‖ ^ 2) ∧
      ρ ^ 2 * ∫ b, ((∫ z, ‖adjointLinearised κ q α (y b) z‖ ^ 2) +
          ∫ z, ‖linearised κ q α (x b) z‖ ^ 2) ≤
        ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b 1 + I • fderiv ℝ (fun b => x b z) b I +
            (ρ : ℂ) • adjointLinearised κ q α (y b) z‖ ^ 2 +
          ‖fderiv ℝ (fun b => y b z) b 1 - I • fderiv ℝ (fun b => y b z) b I +
            (ρ : ℂ) • linearised κ q α (x b) z‖ ^ 2) := by
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  have hB : Continuous (fun p : ℂ × ℂ => adjointLinearised κ q α (y p.1) p.2) ∧
      HasCompactSupport fun p : ℂ × ℂ => adjointLinearised κ q α (y p.1) p.2 :=
    ⟨(contDiff_adjointLinearised_family hq hα hy).continuous, (hasCompactSupport_linearised hyc).2⟩
  have hD : Continuous (fun p : ℂ × ℂ => linearised κ q α (x p.1) p.2) ∧
      HasCompactSupport fun p : ℂ × ℂ => linearised κ q α (x p.1) p.2 :=
    ⟨(contDiff_linearised_family hq hα hx).continuous, (hasCompactSupport_linearised hxc).1⟩
  have hA := continuous_fderiv_base hx hxc
  have hE := continuous_fderiv_base hy hyc
  have hL {F : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)} (hF : Continuous F ∧ HasCompactSupport F) :
    MemLp F 2 := hF.1.memLp_of_hasCompactSupport hF.2
  have h1 := integral_norm_sq_plane (hL (hA 1)) (hL (hA I)) (hL (hE 1)) (hL (hE I)) (hL hB) (hL hD)
    (integral_inner_fderiv_comm hx hxc _ _) (integral_inner_fderiv_comm hy hyc _ _)
    (integral_inner_add hq hα hx hy hxc 1) (integral_inner_add hq hα hx hy hxc I) ρ
  have h3 := integrable_integral_norm_sq hB.1 hB.2
  have h4 := integrable_integral_norm_sq hD.1 hD.2
  refine ⟨h3.1.add h4.1, ?_⟩
  rw [integral_add h3.1 h4.1, h3.2, h4.2]
  have h2 : ∀ F : ℂ × ℂ → EuclideanSpace ℂ (Fin 2), 0 ≤ ∫ p, ‖F p‖ ^ 2 :=
    fun F => integral_nonneg fun p => by positivity
  refine (le_add_of_nonneg_left (add_nonneg (add_nonneg (h2 _) (h2 _)) (add_nonneg (h2 _)
    (h2 _)))).trans_eq (h1.symm.trans ?_)
  rw [Measure.volume_eq_prod, integral_prod]
  · simp only [fderiv_base hx, fderiv_base hy]
  · have h3 {F : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)} (hF : Continuous F ∧ HasCompactSupport F) :
        Integrable (fun p => ‖F p‖ ^ 2) ((volume : Measure ℂ).prod volume) :=
      (hF.1.norm.pow 2).integrable_of_hasCompactSupport (hF.2.mono fun p hp h => hp (by simp [h]))
    exact (h3 ⟨((hA 1).1.add ((hA I).1.const_smul I)).add (hB.1.const_smul (ρ : ℂ)),
      ((hA 1).2.add ((hA I).2.smul_left (f := fun _ => I))).add
        (hB.2.smul_left (f := fun _ => (ρ : ℂ)))⟩).add
      (h3 ⟨((hE 1).1.sub ((hE I).1.const_smul I)).add (hD.1.const_smul (ρ : ℂ)),
        ((hE 1).2.sub ((hE I).2.smul_left (f := fun _ => I))).add
          (hD.2.smul_left (f := fun _ => (ρ : ℂ)))⟩)

end SeibergWitten.VortexSurface
