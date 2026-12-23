/-
The norm with exponent four over flat regions of paths that are bounded by a sum of two functions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatFour
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseTerms

/-!
# Bounds along two planes

On the product of two planes take functions whose derivatives along the first plane have other
bounds than those along the second one. Over a flat region the norm with exponent four of a path
that is at most the sum of two such functions is bounded by the product of the two bounds.

## Main definition

* `SeibergWitten.ZeroLine.IsPlaneBounded`: functions with bounds along the two planes.

## Main result

* `SeibergWitten.ZeroLine.exists_pathFour_sq_le_mul`: the norm with exponent four.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.ZeroLine

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth function with compact support on the product of two planes. Its norm in mean square,
with the derivatives along the first plane, is at most `P`, and that of the derivatives along the
second plane is at most `Q`. -/
structure IsPlaneBounded (P Q : ℝ) (F : ℂ × ℂ → V) : Prop where
  contDiff : ContDiff ℝ ∞ F
  hasCompactSupport : HasCompactSupport F
  nonneg_first : 0 ≤ P
  nonneg_second : 0 ≤ Q
  integral_first_le : ∫ p, (‖F p‖ ^ 2 + ‖(fderiv ℝ F p).comp (.inl ℝ ℂ ℂ)‖ ^ 2) ≤ P ^ 2
  integral_second_le : ∫ p, ‖(fderiv ℝ F p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 ≤ Q ^ 2

theorem IsPlaneBounded.mono {P Q P' Q' : ℝ} {F : ℂ × ℂ → V} (h : IsPlaneBounded P Q F)
    (hP : P ≤ P') (hQ : Q ≤ Q') : IsPlaneBounded P' Q' F :=
  ⟨h.contDiff, h.hasCompactSupport, h.nonneg_first.trans hP, h.nonneg_second.trans hQ,
    h.integral_first_le.trans (pow_le_pow_left₀ h.nonneg_first hP 2),
    h.integral_second_le.trans (pow_le_pow_left₀ h.nonneg_second hQ 2)⟩

/-- The derivatives along the two planes. -/
theorem fderiv_curry {x : ℂ → ℂ → V} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (b z : ℂ) :
    fderiv ℝ (fun b => x b z) b =
        (fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z)).comp (.inl ℝ ℂ ℂ) ∧
      fderiv ℝ (x b) z = (fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z)).comp (.inr ℝ ℂ ℂ) := by
  have h := (hx.differentiable (by simp) (b, z)).hasFDerivAt
  exact ⟨(HasFDerivAt.comp (f := fun b => (b, z)) b h (hasFDerivAt_prodMk_left b z)).fderiv,
    (HasFDerivAt.comp (f := fun z => (b, z)) z h (hasFDerivAt_prodMk_right b z)).fderiv⟩

theorem integrable_norm_fderiv_comp_sq {F : ℂ × ℂ → V} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (M : ℂ →L[ℝ] ℂ × ℂ) :
    Integrable fun p => ‖(fderiv ℝ F p).comp M‖ ^ 2 :=
  integrable_norm_sq ((hF.continuous_fderiv (by simp)).clm_comp continuous_const)
    ((hc.fderiv ℝ).mono fun _ hp h0 => hp
      ((congrArg (·.comp M) h0).trans (ContinuousLinearMap.zero_comp M)))

end Plane

/-- Integrals over the two planes of functions that are at most sums. -/
private theorem sqrt_integral_le {f u v : ℂ × ℂ → ℝ} {P : ℝ} (hP : 0 ≤ P) (hf : Integrable f)
    (hf0 : ∀ p, 0 ≤ f p) (hu : Integrable u) (hv : Integrable v) (h : ∀ p, f p ≤ 4 * (u p + v p))
    (h1 : ∫ p, u p ≤ P ^ 2) (h2 : ∫ p, v p ≤ P ^ 2) : √(∫ b, ∫ z, f (b, z)) ≤ 3 * P := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (integral_prod f hf).symm.trans_le ?_⟩
  refine (integral_mono_of_nonneg (.of_forall hf0) ((hu.fun_add hv).const_mul 4)
    (.of_forall h)).trans ?_
  rw [integral_const_mul, integral_add hu hv]
  nlinarith [sq_nonneg P]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The norm of a linear map to pairs. -/
private theorem norm_pair_sq_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : U →L[ℝ] WithLp 2 (V × V)) : ‖L‖ ^ 2 ≤
      ‖(WithLp.fstL 2 ℝ V V).comp L‖ ^ 2 + ‖(WithLp.sndL 2 ℝ V V).comp L‖ ^ 2 := by
  refine (Real.le_sqrt (norm_nonneg L) (by positivity)).1
    (L.opNorm_le_bound (Real.sqrt_nonneg _) fun v => le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2, add_mul, ← mul_pow,
    ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (((WithLp.fstL 2 ℝ V V).comp L).le_opNorm v) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (((WithLp.sndL 2 ℝ V V).comp L).le_opNorm v) 2)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

variable (V) [FiniteDimensional ℝ V] in
/-- **The norm with exponent four** over a flat region of a path that is at most the sum of two
functions. -/
theorem exists_pathFour_sq_le_mul : ∃ B : ℝ, 0 ≤ B ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y},
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ → ∀ {v m : Fin 3 → ℝ}
      {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}, IsFlatRegion e v m D f → InjOn f D →
      ∀ {F : ℝ → Y → SpinorPair} {x y : ℂ × ℂ → V} {P Q : ℝ},
        Continuous (fun p : ℝ × Y => F p.1 p.2) → (∀ t, ∀ y ∉ f '' D, F t y = 0) →
        IsPlaneBounded P Q x → IsPlaneBounded P Q y →
        (∀ b z : ℂ, (b.im, z) ∈ D → ‖F b.re (f (b.im, z))‖ ≤ ‖x (b, z)‖ + ‖y (b, z)‖) →
        pathFour e F ^ 2 ≤ B * (P * Q) := by
  obtain ⟨C, hC⟩ := IsFlatRegion.exists_pathFour_sq_le (Y := Y) (WithLp 2 (V × V))
  refine ⟨18 * |C|, by positivity, fun {e} he {v m D f} hf hi {F x y P Q} hF hF0 hx hy h => ?_⟩
  let X (p : ℂ × ℂ) : WithLp 2 (V × V) := (2 : ℝ) • WithLp.toLp 2 (x p, y p)
  have hX : ContDiff ℝ ∞ X := ((WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.contDiff.comp
    (hx.contDiff.prodMk hy.contDiff)).const_smul _
  have hXc : HasCompactSupport X := .intro
    (IsCompact.union hx.hasCompactSupport hy.hasCompactSupport) fun p hp => by
      simp [X, image_eq_zero_of_notMem_tsupport fun h => hp (.inl h),
        image_eq_zero_of_notMem_tsupport fun h => hp (.inr h)]
  have h1 (p : ℂ × ℂ) : ‖X p‖ ^ 2 = 4 * (‖x p‖ ^ 2 + ‖y p‖ ^ 2) := by
    rw [norm_smul, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    norm_num
  have h2 (p : ℂ × ℂ) (M : ℂ →L[ℝ] ℂ × ℂ) : ‖(fderiv ℝ X p).comp M‖ ^ 2 ≤
      4 * (‖(fderiv ℝ x p).comp M‖ ^ 2 + ‖(fderiv ℝ y p).comp M‖ ^ 2) := by
    have h3 : HasFDerivAt X _ p := ((WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.hasFDerivAt.comp
      p ((hx.contDiff.differentiable (by simp) p).hasFDerivAt.prodMk
        (hy.contDiff.differentiable (by simp) p).hasFDerivAt)).const_smul (2 : ℝ)
    refine (norm_pair_sq_le _).trans_eq ?_
    rw [h3.fderiv, mul_add, ← show ‖(2 : ℝ)‖ ^ 2 = 4 by norm_num, ← mul_pow, ← mul_pow, ← norm_smul,
      ← norm_smul]
    rfl
  have h3 := hC he hf hi F (fun b z => X (b, z)) hF hX hXc hF0 fun b z hz => (h b z hz).trans ?_
  · simp only [fun b z => (fderiv_curry (x := fun b z => X (b, z)) hX b z).1,
      fun b z => (fderiv_curry (x := fun b z => X (b, z)) hX b z).2] at h3
    have i1 {x : ℂ × ℂ → V} (hx : IsPlaneBounded P Q x) :
        Integrable fun p => ‖x p‖ ^ 2 + ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖ ^ 2 :=
      (integrable_norm_sq hx.contDiff.continuous hx.hasCompactSupport).fun_add
        (integrable_norm_fderiv_comp_sq hx.contDiff hx.hasCompactSupport _)
    have i2 {x : ℂ × ℂ → V} (hx : IsPlaneBounded P Q x) :=
      integrable_norm_fderiv_comp_sq hx.contDiff hx.hasCompactSupport (.inr ℝ ℂ ℂ)
    have h4 := sqrt_integral_le hx.nonneg_first (integrable_norm_fderiv_comp_sq hX hXc
      (.inl ℝ ℂ ℂ)) (fun p => sq_nonneg _) (i1 hx) (i1 hy) (fun p => (h2 p _).trans
        (by linarith [sq_nonneg ‖x p‖, sq_nonneg ‖y p‖])) hx.integral_first_le hy.integral_first_le
    have h5 := sqrt_integral_le hx.nonneg_first (integrable_norm_sq hX.continuous hXc)
      (fun p => sq_nonneg _) (i1 hx) (i1 hy) (fun p => (h1 p).trans_le
        (by linarith [sq_nonneg ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖,
          sq_nonneg ‖(fderiv ℝ y p).comp (.inl ℝ ℂ ℂ)‖])) hx.integral_first_le hy.integral_first_le
    have h6 := sqrt_integral_le hx.nonneg_second (integrable_norm_fderiv_comp_sq hX hXc
      (.inr ℝ ℂ ℂ)) (fun p => sq_nonneg _) (i2 hx) (i2 hy) (fun p => h2 p _)
        hx.integral_second_le hy.integral_second_le
    have hP := hx.nonneg_first
    refine h3.trans ((mul_le_mul (mul_le_mul (le_abs_self C) (add_le_add h4 h5) (by positivity)
      (abs_nonneg C)) h6 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))
  · refine (add_le_add (WithLp.norm_fst_le _ (WithLp.toLp 2 (x (b, z), y (b, z))))
      (WithLp.norm_snd_le _ (WithLp.toLp 2 (x (b, z), y (b, z))))).trans_eq ?_
    rw [norm_smul, Real.norm_two, two_mul]

end SeibergWitten.ZeroLine
