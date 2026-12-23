/-
The mixed terms of the linear estimate near a line of zeros.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.SeibergWitten.ZeroLine.HessianDeriv
import Canon.Lemmas.SeibergWitten.ZeroLine.HessianFamily

/-!
# The mixed terms near a line of zeros

Let the constant of the solutions along a line of zeros change along a space of parameters. The
products of the derivatives of a pair along this space with its linearised equations are then
derivatives of functions with compact support, up to the derivative of the constant. This part is
small for a constant that changes slowly.

## Main definitions

* `SeibergWitten.ZeroLine.baseDeriv`: the derivatives along the space of parameters.
* `SeibergWitten.ZeroLine.twist`: the multiplication of a pair.

## Main result

* `SeibergWitten.ZeroLine.exists_abs_integral_mixed_le`: the mixed terms are small.
-/

open Complex MeasureTheory SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The derivative of a family of functions in the base. -/
def baseDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : B → ℂ → V) (v b : B)
    (z : ℂ) : V :=
  fderiv ℝ (fun b => x b z) b v

/-- The pair of `σ u` and `σ̄ v`. -/
def twist (σ : ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  WithLp.toLp 2 (σ • u, conj σ • v)

private theorem isAddHaarMeasure_volume [FiniteDimensional ℝ B] [MeasureSpace B] [BorelSpace B]
    [(volume : Measure B).IsAddHaarMeasure] : (volume : Measure (B × ℂ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure B).prod volume).IsAddHaarMeasure

/-- The square of a continuous function with compact support is integrable. -/
theorem integrable_norm_sq {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup V]
    {f : X → V} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun p => ‖f p‖ ^ 2) μ :=
  (hf.norm.pow 2).integrable_of_hasCompactSupport (hfc.mono fun p hp hp' => hp (by simp [hp']))

section Base

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : B → ℂ → V}
  (hx : ContDiff ℝ ∞ fun p : B × ℂ => x p.1 p.2)
include hx

theorem baseDeriv_eq (v b : B) (z : ℂ) :
    baseDeriv x v b z = fderiv ℝ (fun p : B × ℂ => x p.1 p.2) (b, z) (v, 0) := by
  have h : HasFDerivAt (fun b => x b z) _ b := HasFDerivAt.comp (f := fun b => (b, z)) b
    (hx.differentiable (by simp) (b, z)).hasFDerivAt (hasFDerivAt_prodMk_left b z)
  rw [baseDeriv, h.fderiv]
  simp

theorem contDiff_baseDeriv (v : B) :
    ContDiff ℝ ∞ fun p : B × ℂ => baseDeriv x v p.1 p.2 := by
  simp only [fun p : B × ℂ => baseDeriv_eq hx v p.1 p.2]
  exact (hx.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_baseDeriv
    (hxc : HasCompactSupport fun p : B × ℂ => x p.1 p.2) (v : B) :
    HasCompactSupport fun p : B × ℂ => baseDeriv x v p.1 p.2 := by
  simp only [fun p : B × ℂ => baseDeriv_eq hx v p.1 p.2]
  exact hxc.fderiv_apply ℝ (v, 0)

end Base

variable {κ : ℝ} {m : ℂ} {g : ℂ → ℝ} {G : ℝ → ℂ → ℝ} {c : B → ℝ}
  {x y : B → ℂ → EuclideanSpace ℂ (Fin 2)}

omit [NormedSpace ℝ B] in
private theorem mem_tsupport {b : B} {z : ℂ} (h : z ∈ tsupport (x b)) :
    (b, z) ∈ tsupport fun p : B × ℂ => x p.1 p.2 :=
  map_mem_closure (Continuous.prodMk_right b) h fun _ hw => hw

omit [NormedSpace ℝ B] in
theorem hasCompactSupport_slice (hxc : HasCompactSupport fun p : B × ℂ => x p.1 p.2)
    (b : B) : HasCompactSupport (x b) :=
  .of_support_subset_isCompact (hxc.isCompact.image continuous_snd) fun z hz =>
    ⟨(b, z), mem_tsupport (subset_tsupport _ hz), rfl⟩

omit [NormedSpace ℝ B] in
theorem hasCompactSupport_hessian_family (g : B → ℂ → ℝ)
    (hxc : HasCompactSupport fun p : B × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : B × ℂ => y p.1 p.2) :
    HasCompactSupport fun p : B × ℂ => hessian κ m (g p.1) (x p.1) (y p.1) p.2 :=
  .of_support_subset_isCompact (IsCompact.union hxc hyc) fun _ hp => by_contra fun h =>
    hp (hessian_eq_zero (fun hx => h (.inl (mem_tsupport hx))) fun hy => h (.inr (mem_tsupport hy)))

section Twist

variable {u v : B × ℂ → EuclideanSpace ℂ (Fin 2)} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
include hu hv

private theorem contDiff_twist (σ : ℂ) : ContDiff ℝ ∞ fun p => twist σ (u p) (v p) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2))).symm.contDiff.comp
      ((hu.const_smul σ).prodMk (hv.const_smul (conj σ)))

private theorem fderiv_twist (σ : ℂ) (p w : B × ℂ) :
    fderiv ℝ (fun p => twist σ (u p) (v p)) p w = twist σ (fderiv ℝ u p w) (fderiv ℝ v p w) := by
  have h1 : HasFDerivAt (fun p => (σ • u p, conj σ • v p)) _ p :=
    ((hu.differentiable (by simp) p).hasFDerivAt.const_smul σ).prodMk
      ((hv.differentiable (by simp) p).hasFDerivAt.const_smul (conj σ))
  have h2 : HasFDerivAt (fun p => twist σ (u p) (v p)) _ p :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))).symm.hasFDerivAt.comp p h1
  rw [h2.fderiv]
  rfl

private theorem integrable_inner_twist [FiniteDimensional ℝ B] [MeasureSpace B] [BorelSpace B]
    [(volume : Measure B).IsAddHaarMeasure]
    {S : B × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    (hS : ContDiff ℝ ∞ S) (hSc : HasCompactSupport S) (σ : ℂ) :
    Integrable fun p => (inner ℂ (twist σ (u p) (v p)) (S p)).re :=
  (((contDiff_twist hu hv σ).continuous.inner hS.continuous).integrable_of_hasCompactSupport
    (hSc.mono fun _ hp hp' => hp ((congrArg (inner ℂ _) hp').trans (inner_zero_right _)))).re

end Twist

section Mixed

variable (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2) (hc : ContDiff ℝ ∞ c)
  (hx : ContDiff ℝ ∞ fun p : B × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : B × ℂ => y p.1 p.2)
include hG hc hx hy

theorem contDiff_hessian_base :
    ContDiff ℝ ∞ fun p : B × ℂ => hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2 :=
  contDiff_hessian_family (g := fun b => G (c b))
    (hG.comp ((hc.comp contDiff_fst).prodMk contDiff_snd)) hx hy

/-- The derivative in the base of the product of a pair with the linearised equations. -/
private theorem fderiv_inner_twist (v : B) (σ : ℂ) (p : B × ℂ) :
    (fderiv ℝ (fun p : B × ℂ => inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
        (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2)) p (v, 0)).re =
      fderiv ℝ c p.1 v * (inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
        (deriv (fun s => hessian κ m (G s) (x p.1) (y p.1) p.2) (c p.1))).re +
      (inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
        (hessian κ m (G (c p.1)) (baseDeriv x v p.1) (baseDeriv y v p.1) p.2)).re +
      (inner ℂ (twist σ (baseDeriv x v p.1 p.2) (baseDeriv y v p.1 p.2))
        (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2)).re := by
  have hS := contDiff_hessian_base (κ := κ) (m := m) hG hc hx hy
  have h1 := (baseDeriv_eq (x := fun b => hessian κ m (G (c b)) (x b) (y b)) hS v p.1
    p.2).symm.trans (fderiv_hessian_comp hx hy hG hc p.1 v p.2)
  rw [fderiv_inner_apply ℂ ((contDiff_twist hx hy σ).differentiable (by simp) p)
    (hS.differentiable (by simp) p), fderiv_twist hx hy, ← baseDeriv_eq hx v p.1 p.2,
    ← baseDeriv_eq hy v p.1 p.2, h1, inner_add_right, add_re, add_re, inner_smul_right_eq_smul,
    real_smul, re_ofReal_mul]
  rfl

variable (hxc : HasCompactSupport fun p : B × ℂ => x p.1 p.2)
  (hyc : HasCompactSupport fun p : B × ℂ => y p.1 p.2)
include hxc hyc

omit hG hc in
private theorem integral_inner_twist_slice (hG : ContDiff ℝ ∞ g) (v : B) (σ : ℂ) (b : B) :
    ∫ z, (inner ℂ (twist σ (x b z) (y b z))
        (hessian κ m g (baseDeriv x v b) (baseDeriv y v b) z)).re =
      ∫ z, (inner ℂ (twist σ (baseDeriv x v b z) (baseDeriv y v b z))
        (hessian κ m g (x b) (y b) z)).re :=
  integral_inner_hessian hG (contDiff_slice (x := baseDeriv x v) (contDiff_baseDeriv hx v) b)
    (contDiff_slice (x := baseDeriv y v) (contDiff_baseDeriv hy v) b)
    (hasCompactSupport_slice (x := baseDeriv x v) (hasCompactSupport_baseDeriv hx hxc v) b)
    (hasCompactSupport_slice (x := baseDeriv y v) (hasCompactSupport_baseDeriv hy hyc v) b)
    (contDiff_slice hx b) (contDiff_slice hy b) (hasCompactSupport_slice hxc b)
    (hasCompactSupport_slice hyc b) σ

variable [FiniteDimensional ℝ B] [MeasureSpace B] [BorelSpace B]
  [(volume : Measure B).IsAddHaarMeasure]

/-- The mixed terms are integrable. -/
theorem integrable_mixed (v : B) (σ : ℂ) : Integrable fun p : B × ℂ =>
    (inner ℂ (twist σ (baseDeriv x v p.1 p.2) (baseDeriv y v p.1 p.2))
      (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2)).re :=
  integrable_inner_twist (contDiff_baseDeriv hx v) (contDiff_baseDeriv hy v)
    (contDiff_hessian_base hG hc hx hy)
    (hasCompactSupport_hessian_family (fun b => G (c b)) hxc hyc) σ

/-- **The mixed terms** of the derivatives in the base and of the linearised equations. -/
theorem two_mul_integral_inner_twist (v : B) (σ : ℂ) :
    Integrable (fun p : B × ℂ => fderiv ℝ c p.1 v * (inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
        (deriv (fun s => hessian κ m (G s) (x p.1) (y p.1) p.2) (c p.1))).re) ∧
      2 * ∫ p : B × ℂ, (inner ℂ (twist σ (baseDeriv x v p.1 p.2) (baseDeriv y v p.1 p.2))
          (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2)).re =
        -∫ p : B × ℂ, fderiv ℝ c p.1 v * (inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
          (deriv (fun s => hessian κ m (G s) (x p.1) (y p.1) p.2) (c p.1))).re := by
  have := isAddHaarMeasure_volume (B := B)
  have hS := contDiff_hessian_base (κ := κ) (m := m) hG hc hx hy
  have hSc := hasCompactSupport_hessian_family (κ := κ) (m := m) (fun b => G (c b)) hxc hyc
  have hdx := contDiff_baseDeriv hx v
  have hdy := contDiff_baseDeriv hy v
  have hdxc := hasCompactSupport_baseDeriv hx hxc v
  have hdyc := hasCompactSupport_baseDeriv hy hyc v
  have h1 := integrable_mixed (κ := κ) (m := m) hG hc hx hy hxc hyc v σ
  have h2 := integrable_inner_twist hx hy (contDiff_hessian_base (κ := κ) (m := m) hG hc hdx hdy)
    (hasCompactSupport_hessian_family (fun b => G (c b)) hdxc hdyc) σ
  have hF : ContDiff ℝ 1 fun p : B × ℂ => inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
      (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2) :=
    ((contDiff_twist hx hy σ).inner ℂ hS).of_le (by simp)
  have hFc : HasCompactSupport fun p : B × ℂ => inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
      (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2) :=
    hSc.mono fun p hp hp' => hp ((congrArg (inner ℂ _) hp').trans (inner_zero_right _))
  have h3 := ((hF.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_of_hasCompactSupport (μ := volume) (hFc.fderiv_apply ℝ (v, 0))
  have h4 := integral_re h3
  rw [AngularForm.integral_fderiv_apply_eq_zero (μ := volume) hF hFc (v, 0), map_zero] at h4
  have h5 : ∫ p : B × ℂ, (inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
      (hessian κ m (G (c p.1)) (baseDeriv x v p.1) (baseDeriv y v p.1) p.2)).re =
      ∫ p : B × ℂ, (inner ℂ (twist σ (baseDeriv x v p.1 p.2) (baseDeriv y v p.1 p.2))
        (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2)).re := by
    refine (integral_prod _ h2).trans (Eq.trans ?_ (integral_prod _ h1).symm)
    refine congrArg (integral volume) (funext fun b => ?_)
    exact integral_inner_twist_slice (g := G (c b)) hx hy hxc hyc (contDiff_slice hG (c b)) v σ b
  have h6 (p : B × ℂ) := eq_sub_of_add_eq ((add_assoc _ _ _).symm.trans
    (fderiv_inner_twist (κ := κ) (m := m) hG hc hx hy v σ p).symm)
  have h7 := integral_sub' h3.re (h2.add h1)
  rw [integral_add' h2 h1, h5] at h7
  simp only [h6]
  refine ⟨h3.re.sub (h2.add h1), eq_neg_of_add_eq_zero_left ((congrArg _ h7).trans ?_)⟩
  rw [h4]
  ring

end Mixed

/-- The linearised equations change slowly, for a pair and its multiples. -/
private theorem exists_abs_integral_inner_twist_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧
    ∀ {m : ℂ} {G : ℝ → ℂ → ℝ}, m ≠ 0 → (∀ c, IsPotential κ c m (G c)) →
      ∀ (s : ℝ) {x y : ℂ → EuclideanSpace ℂ (Fin 2)}, ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
        HasCompactSupport x → HasCompactSupport y → ∀ σ : ℂ, ‖σ‖ = 1 →
          ‖m‖ * |∫ z, (inner ℂ (twist σ (x z) (y z))
            (deriv (fun s => hessian κ m (G s) x y z) s)).re| ≤
              C * ∫ z, ‖hessian κ m (G s) x y z‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_abs_integral_deriv_le hκ
  refine ⟨C, hC, fun {m G} hm hG s x y hx hy hxc hyc σ hσ => ?_⟩
  have hs {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hxc : HasCompactSupport x) (σ : ℂ) :
      HasCompactSupport fun z => σ • x z := hxc.comp_left (smul_zero σ)
  have h1 := h hm hG s x y (fun z => σ • x z) (fun z => conj σ • y z) hx hy hxc hyc
    (hx.const_smul σ) (hy.const_smul (conj σ)) (hs hxc σ) (hs hyc (conj σ))
  have h2 (z : ℂ) : ‖hessian κ m (G s) (fun z => σ • x z) (fun z => conj σ • y z) z‖ ^ 2 =
      ‖hessian κ m (G s) x y z‖ ^ 2 := by
    rw [hessian_smul _ (hx.differentiable (by simp) z) (hy.differentiable (by simp) z),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, hσ]
  simp only [h2] at h1
  rw [Real.mul_self_sqrt (integral_nonneg fun z => sq_nonneg _)] at h1
  refine (congrArg (fun t => ‖m‖ * |t|) (congrArg (integral volume) (funext fun z => ?_))).trans_le
    h1
  have h3 := (contDiff_hessian_family (κ := κ) (m := m) (x := fun _ : ℝ => x) (y := fun _ => y)
    (contDiff_of_isPotential hκ hm hG) (hx.comp contDiff_snd) (hy.comp contDiff_snd)).comp
      (contDiff_id.prodMk (contDiff_const (c := z)))
  have h4 : HasDerivAt (fun s => hessian κ m (G s) x y z) _ s :=
    (h3.differentiable (by simp) s).hasDerivAt
  have h5 : HasDerivAt (fun s => (hessian κ m (G s) x y z).fst) _ s :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))).hasFDerivAt.comp_hasDerivAt s h4
  have h6 : HasDerivAt (fun s => (hessian κ m (G s) x y z).snd) _ s :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))).hasFDerivAt.comp_hasDerivAt s h4
  rw [h4.deriv, h5.deriv, h6.deriv]
  rfl

variable [FiniteDimensional ℝ B] [MeasureSpace B] [BorelSpace B]
  [(volume : Measure B).IsAddHaarMeasure]

/-- **The mixed terms are small** for a constant that changes slowly. -/
theorem exists_abs_integral_mixed_le (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ∀ {m : ℂ} {G : ℝ → ℂ → ℝ}
    {c : B → ℝ} {v : B}, m ≠ 0 → (∀ c, IsPotential κ c m (G c)) → ContDiff ℝ ∞ c →
      (∀ b, |fderiv ℝ c b v| ≤ ε * ‖m‖) → ∀ x y : B → ℂ → EuclideanSpace ℂ (Fin 2),
        ContDiff ℝ ∞ (fun p : B × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : B × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : B × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : B × ℂ => y p.1 p.2) → ∀ σ : ℂ, ‖σ‖ = 1 →
          |∫ p : B × ℂ, (inner ℂ (twist σ (baseDeriv x v p.1 p.2) (baseDeriv y v p.1 p.2))
            (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2)).re| ≤
              1 / 8 * ∫ p : B × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_abs_integral_inner_twist_le hκ
  refine ⟨1 / (4 * C), by positivity, fun {m G c v} hm hG hc hcm x y hx hy hxc hyc σ hσ => ?_⟩
  have := isAddHaarMeasure_volume (B := B)
  have hGs := contDiff_of_isPotential hκ hm hG
  obtain ⟨h1, h2⟩ := two_mul_integral_inner_twist (κ := κ) (m := m) hGs hc hx hy hxc hyc v σ
  have hS := contDiff_hessian_base (κ := κ) (m := m) hGs hc hx hy
  have hN : Integrable fun p : B × ℂ => ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 :=
    integrable_norm_sq hS.continuous (hasCompactSupport_hessian_family (fun b => G (c b)) hxc hyc)
  have h3 : |∫ p : B × ℂ, fderiv ℝ c p.1 v * (inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
      (deriv (fun s => hessian κ m (G s) (x p.1) (y p.1) p.2) (c p.1))).re| ≤
        1 / 4 * ∫ p : B × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 := by
    have h4 := integral_prod _ h1
    have h5 := integral_prod _ hN
    rw [show ∫ p : B × ℂ, fderiv ℝ c p.1 v * (inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
      (deriv (fun s => hessian κ m (G s) (x p.1) (y p.1) p.2) (c p.1))).re = _ from h4,
      show ∫ p : B × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 = _ from h5,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hN.integral_prod_left.const_mul _) (.of_forall fun b => ?_)
    have h6 := h hm hG (c b) (contDiff_slice hx b) (contDiff_slice hy b)
      (hasCompactSupport_slice hxc b) (hasCompactSupport_slice hyc b) σ hσ
    dsimp only
    rw [integral_const_mul, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right (hcm b) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    field_simp
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

end SeibergWitten.ZeroLine
