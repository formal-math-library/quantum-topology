/-
The secondary form of the Pontryagin integrand on a vector space.
-/
import Canon.Lemmas.Manifold.Pontryagin.Alternation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The Pontryagin integrand on a vector space is a divergence

A one-form `A` on an open set of a vector space has values in a normed algebra with a trace `T`.
Its curvature is `dA + A ∧ A`.  The alternating sum `T (F ∧ F)` on four vectors `b` is a sum of
directional derivatives of the Chern–Simons terms `T (A dA + 2/3 A A A)`, and so the integral of
its difference for two one-forms that agree outside a compact subset of the open set is zero.

* `Manifold.pontryaginDensity_eq_altSum_fderiv`: the Pontryagin integrand as a divergence.
* `Manifold.integral_pontryaginDensity_sub_eq_zero`: the integral of the difference vanishes,
  with any locally constant weight.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter Equiv

noncomputable section

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The curvature `dA + A ∧ A` at `z` of the one-form `A`, derivatives being taken within `S`. -/
def localCurvature (A : V → V →L[ℝ] R) (S : Set V) (z a b : V) : R :=
  fderivWithin ℝ A S z a b - fderivWithin ℝ A S z b a + (A z a * A z b - A z b * A z a)

/-- The alternating sum of `T (F F)` on the four vectors `b`. -/
def pontryaginDensity (T : R →L[ℝ] ℝ) (A : V → V →L[ℝ] R) (S : Set V) (b : Fin 4 → V) (z : V) :
    ℝ :=
  altSum fun σ => T (localCurvature A S z (b (σ 0)) (b (σ 1)) *
    localCurvature A S z (b (σ 2)) (b (σ 3)))

/-- The curvature depends only on the germ of the one-form within the set. -/
theorem localCurvature_congr {A A' : V → V →L[ℝ] R} {S : Set V} {z : V}
    (h : A' =ᶠ[𝓝[S] z] A) (hz : z ∈ S) (a b : V) :
    localCurvature A' S z a b = localCurvature A S z a b := by
  rw [localCurvature, localCurvature, h.fderivWithin_eq_of_mem hz, h.eq_of_nhdsWithin hz]

/-- The Chern–Simons term of the permutation `σ`. -/
def chernSimonsTerm (T : R →L[ℝ] ℝ) (A : V → V →L[ℝ] R) (b : Fin 4 → V)
    (σ : Equiv.Perm (Fin 4)) (z : V) : ℝ :=
  4 * (T (A z (b (σ 1)) * fderiv ℝ A z (b (σ 2)) (b (σ 3))) +
    2 / 3 * T (A z (b (σ 1)) * A z (b (σ 2)) * A z (b (σ 3))))

theorem altSum_curvature_product (T : R →L[ℝ] ℝ) (hT : ∀ x y, T (x * y) = T (y * x))
    (D : Fin 4 → Fin 4 → R) (a : Fin 4 → R) :
    altSum (fun σ => T ((D (σ 0) (σ 1) - D (σ 1) (σ 0) +
        (a (σ 0) * a (σ 1) - a (σ 1) * a (σ 0))) *
      (D (σ 2) (σ 3) - D (σ 3) (σ 2) + (a (σ 2) * a (σ 3) - a (σ 3) * a (σ 2))))) =
      4 * altSum (fun σ => T (D (σ 0) (σ 1) * D (σ 2) (σ 3))) +
        8 * altSum (fun σ => T (D (σ 0) (σ 1) * (a (σ 2) * a (σ 3)))) := by
  let G : Fin 4 → Fin 4 → R := fun i j => D i j + a i * a j
  have hs01 : Perm.sign (swap (0 : Fin 4) 1) = -1 := Perm.sign_swap (by decide)
  have hs23 : Perm.sign (swap (2 : Fin 4) 3) = -1 := Perm.sign_swap (by decide)
  set f := fun σ : Equiv.Perm (Fin 4) => T (G (σ 0) (σ 1) * G (σ 2) (σ 3)) with hf
  have h2 : altSum (fun σ => T (G (σ 1) (σ 0) * G (σ 2) (σ 3))) = -altSum f :=
    altSum_eq_neg_of_odd hs01 fun σ => by simp [hf, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have h3 : altSum (fun σ => T (G (σ 0) (σ 1) * G (σ 3) (σ 2))) = -altSum f :=
    altSum_eq_neg_of_odd hs23 fun σ => by simp [hf, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have h4 : altSum (fun σ => T (G (σ 1) (σ 0) * G (σ 3) (σ 2))) = altSum f :=
    altSum_eq_of_even (τ := swap (0 : Fin 4) 1 * swap (2 : Fin 4) 3)
      (by rw [Perm.sign_mul, hs01, hs23]; rfl)
      fun σ => by simp [hf, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hfour : altSum (fun σ => T ((D (σ 0) (σ 1) - D (σ 1) (σ 0) +
        (a (σ 0) * a (σ 1) - a (σ 1) * a (σ 0))) *
      (D (σ 2) (σ 3) - D (σ 3) (σ 2) + (a (σ 2) * a (σ 3) - a (σ 3) * a (σ 2))))) =
      4 * altSum f := by
    have he : ∀ σ : Equiv.Perm (Fin 4), T ((D (σ 0) (σ 1) - D (σ 1) (σ 0) +
        (a (σ 0) * a (σ 1) - a (σ 1) * a (σ 0))) *
      (D (σ 2) (σ 3) - D (σ 3) (σ 2) + (a (σ 2) * a (σ 3) - a (σ 3) * a (σ 2)))) =
        (f σ - T (G (σ 1) (σ 0) * G (σ 2) (σ 3))) -
          (T (G (σ 0) (σ 1) * G (σ 3) (σ 2)) - T (G (σ 1) (σ 0) * G (σ 3) (σ 2))) := by
      intro σ
      simp only [hf, G, ← map_sub]
      congr 1
      noncomm_ring
    rw [funext he, altSum_sub, altSum_sub, altSum_sub, h2, h3, h4]
    ring
  rw [hfour]
  have hcyc : Perm.sign (finRotate 4) = -1 := by decide
  have h2323 : Perm.sign (swap (0 : Fin 4) 2 * swap (1 : Fin 4) 3) = 1 := by
    rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; rfl
  have haaD : altSum (fun σ => T (a (σ 0) * a (σ 1) * D (σ 2) (σ 3))) =
      altSum (fun σ => T (D (σ 0) (σ 1) * (a (σ 2) * a (σ 3)))) :=
    altSum_eq_of_even h2323 fun σ => by
      rw [hT]
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne]
  have haaaa : altSum (fun σ => T (a (σ 0) * a (σ 1) * (a (σ 2) * a (σ 3)))) = 0 :=
    altSum_eq_zero_of_odd hcyc fun σ => by
      simp only [Perm.mul_apply, finRotate_apply]
      norm_num
      rw [show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl,
        show (1 : Fin 4) + 1 = 2 from rfl, mul_assoc, mul_assoc, hT (a (σ 0))]
      simp only [mul_assoc]
  have he : ∀ σ : Equiv.Perm (Fin 4), f σ =
      (T (D (σ 0) (σ 1) * D (σ 2) (σ 3)) + T (D (σ 0) (σ 1) * (a (σ 2) * a (σ 3)))) +
      (T (a (σ 0) * a (σ 1) * D (σ 2) (σ 3)) + T (a (σ 0) * a (σ 1) * (a (σ 2) * a (σ 3)))) := by
    intro σ
    simp only [hf, G, ← map_add]
    congr 1
    noncomm_ring
  rw [funext he, altSum_add, altSum_add, altSum_add, haaD, haaaa]
  ring

variable {A : V → V →L[ℝ] R}

theorem hasFDerivAt_apply_const {z : V} (hA : DifferentiableAt ℝ A z) (v : V) :
    HasFDerivAt (fun y => A y v) ((fderiv ℝ A z).flip v) z :=
  (ContinuousLinearMap.apply ℝ R v).hasFDerivAt.comp z hA.hasFDerivAt

/-- The directional derivative of a Chern–Simons term. -/
theorem fderiv_chernSimonsTerm_apply (T : R →L[ℝ] ℝ) (b : Fin 4 → V) (σ : Equiv.Perm (Fin 4))
    {z : V} (hA : ContDiffAt ℝ 2 A z) (u : V) :
    fderiv ℝ (chernSimonsTerm T A b σ) z u =
      4 * ((T (A z (b (σ 1)) * fderiv ℝ (fderiv ℝ A) z u (b (σ 2)) (b (σ 3))) +
          T (fderiv ℝ A z u (b (σ 1)) * fderiv ℝ A z (b (σ 2)) (b (σ 3)))) +
        2 / 3 * (T (A z (b (σ 1)) * A z (b (σ 2)) * fderiv ℝ A z u (b (σ 3))) +
          T (A z (b (σ 1)) * fderiv ℝ A z u (b (σ 2)) * A z (b (σ 3))) +
          T (fderiv ℝ A z u (b (σ 1)) * A z (b (σ 2)) * A z (b (σ 3))))) := by
  have h1 : DifferentiableAt ℝ A z := hA.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ A) z :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  set b₁ := b (σ 1)
  set b₂ := b (σ 2)
  set b₃ := b (σ 3)
  have hD := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const b₂ z)).clm_apply
    (hasFDerivAt_const b₃ z)
  have hP := T.hasFDerivAt.comp z ((hasFDerivAt_apply_const h1 b₁).mul' hD)
  have hQ := T.hasFDerivAt.comp z
    (((hasFDerivAt_apply_const h1 b₁).mul' (hasFDerivAt_apply_const h1 b₂)).mul'
      (hasFDerivAt_apply_const h1 b₃))
  have h : HasFDerivAt (chernSimonsTerm T A b σ) _ z :=
    (hP.add (hQ.const_mul (2 / 3))).const_mul 4
  rw [h.fderiv]
  simp [smul_eq_mul, mul_assoc, ContinuousLinearMap.flip_apply]
  ring

/-- **The Pontryagin integrand is a divergence** of the Chern–Simons terms. -/
theorem pontryaginDensity_eq_altSum_fderiv (T : R →L[ℝ] ℝ) (hT : ∀ x y, T (x * y) = T (y * x))
    (b : Fin 4 → V) {z : V} (hA : ContDiffAt ℝ 2 A z) :
    pontryaginDensity T A univ b z =
      altSum fun σ => fderiv ℝ (chernSimonsTerm T A b σ) z (b (σ 0)) := by
  let a : Fin 4 → R := fun i => A z (b i)
  let D : Fin 4 → Fin 4 → R := fun i j => fderiv ℝ A z (b i) (b j)
  have hleft := altSum_curvature_product T hT D a
  simp only [pontryaginDensity, localCurvature, fderivWithin_univ]
  rw [hleft]
  simp only [fderiv_chernSimonsTerm_apply T b _ hA]
  rw [altSum_const_mul, altSum_add, altSum_add, altSum_const_mul, altSum_add, altSum_add]
  have hs02 : Perm.sign (swap (0 : Fin 4) 2) = -1 := Perm.sign_swap (by decide)
  have hsymm : IsSymmSndFDerivAt ℝ A z := hA.isSymmSndFDerivAt (by simp)
  have h0 : altSum (fun σ => T (A z (b (σ 1)) *
      fderiv ℝ (fderiv ℝ A) z (b (σ 0)) (b (σ 2)) (b (σ 3)))) = 0 :=
    altSum_eq_zero_of_odd hs02 fun σ => by
      simp only [Perm.mul_apply, swap_apply_left, swap_apply_right,
        swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide) (show (1 : Fin 4) ≠ 2 by decide),
        swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide) (show (3 : Fin 4) ≠ 2 by decide)]
      rw [hsymm.eq]
  set g := fun σ : Equiv.Perm (Fin 4) => T (D (σ 0) (σ 1) * (a (σ 2) * a (σ 3)))
  have hc : Perm.sign (swap (1 : Fin 4) 2 * swap (2 : Fin 4) 3) = 1 := by
    rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; rfl
  have hc' : Perm.sign (swap (1 : Fin 4) 3 * swap (2 : Fin 4) 3) = 1 := by
    rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; rfl
  have e1 : altSum (fun σ => T (A z (b (σ 1)) * A z (b (σ 2)) *
      fderiv ℝ A z (b (σ 0)) (b (σ 3)))) = altSum g :=
    altSum_eq_of_even hc' fun σ => by
      rw [hT]
      simp [g, a, D, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have e2 : altSum (fun σ => T (A z (b (σ 1)) * fderiv ℝ A z (b (σ 0)) (b (σ 2)) *
      A z (b (σ 3)))) = altSum g :=
    altSum_eq_of_even hc fun σ => by
      rw [mul_assoc, hT, mul_assoc]
      simp [g, a, D, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have e3 : altSum (fun σ => T (fderiv ℝ A z (b (σ 0)) (b (σ 1)) * A z (b (σ 2)) *
      A z (b (σ 3)))) = altSum g := congrArg altSum (funext fun σ => by simp [g, a, D, mul_assoc])
  rw [h0, e1, e2, e3]
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The integral of a directional derivative of a compactly supported function is zero. -/
theorem integral_fderiv_apply_eq_zero {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (μ : Measure V) [μ.IsAddHaarMeasure] (u : V) : ∫ z, fderiv ℝ f z u ∂μ = 0 := by
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
    (f := fun _ : V => (1 : ℝ)) (g := f) (v := u) (by simp)
    (by simpa using ((hf.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ u))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) fun x _ => hf.differentiable one_ne_zero x
  simpa using key

/-- **The Pontryagin integral does not change under a compactly supported change of the
one-form.** -/
theorem integral_pontryaginDensity_sub_eq_zero (T : R →L[ℝ] ℝ)
    (hT : ∀ x y, T (x * y) = T (y * x)) (b : Fin 4 → V) (μ : Measure V) [μ.IsAddHaarMeasure]
    {U K : Set V} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {A A' : V → V →L[ℝ] R}
    (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' U) (heq : ∀ z ∈ U, z ∉ K → A' z = A z)
    {w : V → ℝ} (hw : ∀ z ∈ U, ∀ᶠ y in 𝓝 z, w y = w z) :
    ∫ z in U, w z * (pontryaginDensity T A' univ b z - pontryaginDensity T A univ b z) ∂μ = 0 := by
  let d : Equiv.Perm (Fin 4) → V → ℝ := fun σ z =>
    chernSimonsTerm T A' b σ z - chernSimonsTerm T A b σ z
  let h : Equiv.Perm (Fin 4) → V → ℝ := fun σ => U.indicator fun z => w z * d σ z
  have hcd : ∀ B : V → V →L[ℝ] R, ContDiffOn ℝ ∞ B U → ∀ σ, ∀ z ∈ U,
      ContDiffAt ℝ 1 (chernSimonsTerm T B b σ) z := by
    intro B hB σ z hz
    have h1 : ContDiffAt ℝ 1 B z := (hB.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ B) z :=
      (hB.contDiffAt (hU.mem_nhds hz)).fderiv_right (WithTop.coe_le_coe.2 le_top : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞)
    have e : ∀ v, ContDiffAt ℝ 1 (fun y => B y v) z := fun v => h1.clm_apply contDiffAt_const
    have e' : ContDiffAt ℝ 1 (fun y => fderiv ℝ B y (b (σ 2)) (b (σ 3))) z :=
      (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    exact contDiffAt_const.mul ((T.contDiff.contDiffAt.comp z ((e _).mul e')).add
      (contDiffAt_const.mul (T.contDiff.contDiffAt.comp z (((e _).mul (e _)).mul (e _)))))
  have hh0 : ∀ σ, ∀ z ∉ K, h σ z = 0 := by
    intro σ z hz
    by_cases hzU : z ∈ U
    · have hev : A' =ᶠ[𝓝 z] A := by
        filter_upwards [hU.mem_nhds hzU, hK.isClosed.isOpen_compl.mem_nhds hz] with y hy hy'
        exact heq y hy hy'
      simp [h, d, hzU, chernSimonsTerm, hev.fderiv_eq, hev.eq_of_nhds]
    · exact indicator_of_notMem hzU _
  have hloc : ∀ σ, ∀ z ∈ U, h σ =ᶠ[𝓝 z] fun y => w z * d σ y := by
    intro σ z hz
    filter_upwards [hw z hz, hU.mem_nhds hz] with y hy hyU
    simp only [h, indicator_of_mem hyU, hy]
  have hh : ∀ σ, ContDiff ℝ 1 (h σ) := fun σ => contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · exact (contDiffAt_const.mul ((hcd A' hA' σ z hz).sub (hcd A hA σ z hz))).congr_of_eventuallyEq
        (hloc σ z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hk => hz (hKU hk)) (hh0 σ))
  have hs : ∀ σ, HasCompactSupport (h σ) := fun σ => HasCompactSupport.intro hK (hh0 σ)
  have hout : ∀ σ, ∀ z ∉ U, fderiv ℝ (h σ) z = 0 := fun σ z hz => by
    have hev : h σ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hk => hz (hKU hk)) (hh0 σ)
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hval : ∀ z ∈ U, w z * (pontryaginDensity T A' univ b z - pontryaginDensity T A univ b z) =
      altSum fun σ => fderiv ℝ (h σ) z (b (σ 0)) := by
    intro z hz
    rw [pontryaginDensity_eq_altSum_fderiv T hT b
        ((hA'.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)),
      pontryaginDensity_eq_altSum_fderiv T hT b
        ((hA.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)), ← altSum_sub, ← altSum_const_mul]
    refine congrArg altSum (funext fun σ => ?_)
    have d1 := (hcd A' hA' σ z hz).differentiableAt one_ne_zero
    have d2 := (hcd A hA σ z hz).differentiableAt one_ne_zero
    rw [(hloc σ z hz).fderiv_eq, ((d1.hasFDerivAt.fun_sub d2.hasFDerivAt).const_mul (w z)).fderiv]
    rfl
  rw [setIntegral_congr_fun hU.measurableSet hval,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [altSum, hout _ z hz]]
  simp only [altSum]
  rw [integral_finsetSum _ fun σ _ => ((((hh σ).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_of_hasCompactSupport ((hs σ).fderiv_apply ℝ (b (σ 0)))).const_mul _]
  exact Finset.sum_eq_zero fun σ _ => by
    rw [integral_const_mul, integral_fderiv_apply_eq_zero (hh σ) (hs σ), mul_zero]

end Manifold

end
