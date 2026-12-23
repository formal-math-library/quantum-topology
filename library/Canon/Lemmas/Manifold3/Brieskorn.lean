/-
The smooth structure and the orientation of Brieskorn links.
-/
import Canon.Manifold3.Brieskorn
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Brieskorn links are oriented smooth manifolds

For positive exponents the two equations `‖z‖² = 1` and `∑ zᵢ^pᵢ = 0` are independent at all of
their common zeros, so the link is a compact smooth 3-manifold; the form
`v ↦ (ω ∧ ω) (w, v₀, v₁, v₂) / 2`, with `w` the outward vector, vanishes nowhere on it and gives
its orientation.

## Main results

* `Manifold3.isSubmersiveLevelSet_brieskornLink`: the two equations are independent.
* `Manifold3.exists_isBrieskornManifold`: every triple of positive exponents has a Brieskorn
  manifold, carried by the link itself.
-/

open scoped Manifold ContDiff
open Module Complex

noncomputable section

namespace Manifold3

/-- Real multiples pass through the Hermitian product of `ℂ³` in the second variable. -/
theorem im_inner_real_smul_right (c : ℝ) (x y : EuclideanSpace ℂ (Fin 3)) :
    (inner ℂ x (c • y)).im = c * (inner ℂ x y).im := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  simp

/-- Real multiples pass through the Hermitian product of `ℂ³` in the first variable. -/
theorem im_inner_real_smul_left (c : ℝ) (x y : EuclideanSpace ℂ (Fin 3)) :
    (inner ℂ (c • x) y).im = c * (inner ℂ x y).im := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
  simp

/-- The imaginary part of the Hermitian product is alternating. -/
theorem im_inner_swap (x y : EuclideanSpace ℂ (Fin 3)) :
    (inner ℂ x y).im = -(inner ℂ y x).im := by
  have h := congrArg Complex.im (inner_conj_symm x y)
  simp only [conj_im] at h
  linarith

/-- The square of the Kähler form of `ℂ³` as a real alternating 4-form. -/
def kahlerForm : EuclideanSpace ℂ (Fin 3) [⋀^Fin 4]→ₗ[ℝ] ℝ where
  toFun := kahlerSquare
  map_update_add' m i x y := by
    fin_cases i <;>
      simp [kahlerSquare, Fin.ext_iff, inner_add_left, inner_add_right] <;>
      ring
  map_update_smul' m i c x := by
    fin_cases i <;>
      simp [kahlerSquare, Fin.ext_iff, im_inner_real_smul_left,
        im_inner_real_smul_right] <;> ring
  map_eq_zero_of_eq' v i j h hne := by
    have h0 : ∀ x : EuclideanSpace ℂ (Fin 3), (inner ℂ x x).im = 0 := fun x => by
      simpa using inner_self_im (𝕜 := ℂ) x
    fin_cases i <;> fin_cases j <;> simp_all [kahlerSquare] <;>
      first
        | ring1
        | (simp only [im_inner_swap (v 1) (v 0), im_inner_swap (v 2) (v 0),
            im_inner_swap (v 2) (v 1), im_inner_swap (v 3) (v 1), im_inner_swap (v 3) (v 2)]
           ring1)

/-- The complex derivative of `z ↦ ∑ zᵢ^pᵢ` at `z`. -/
def equationDeriv (p : Fin 3 → ℕ) (z : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
  ∑ i, ((p i : ℂ) * z i ^ (p i - 1)) • PiLp.proj 2 (fun _ : Fin 3 => ℂ) i

/-- The value of the derivative of the equation on a vector. -/
theorem equationDeriv_apply (p : Fin 3 → ℕ) (z v : EuclideanSpace ℂ (Fin 3)) :
    equationDeriv p z v = ∑ i, (p i : ℂ) * z i ^ (p i - 1) * v i := by
  simp [equationDeriv]

/-- The pair of functions whose common zeros form the link. -/
def linkMap (p : Fin 3 → ℕ) (z : EuclideanSpace ℂ (Fin 3)) : ℝ × ℂ :=
  (‖z‖ ^ 2 - 1, ∑ i, z i ^ p i)

/-- The derivative of the pair of functions. -/
theorem hasFDerivAt_linkMap (p : Fin 3 → ℕ) (z : EuclideanSpace ℂ (Fin 3)) :
    HasFDerivAt (linkMap p)
      (((2 : ℕ) • (innerSL ℝ z)).prod ((equationDeriv p z).restrictScalars ℝ)) z := by
  refine HasFDerivAt.prodMk ?_ ?_
  · exact ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).sub_const 1
  · have h : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin 3) => ∑ i, y i ^ p i)
        (equationDeriv p z) z := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have h1 := (PiLp.hasFDerivAt_apply (p := 2) (f := z) i (𝕜 := ℂ)).pow (p i)
      simpa [nsmul_eq_mul] using h1
    exact h.restrictScalars ℝ

/-- The pair of functions is smooth. -/
theorem contDiff_linkMap (p : Fin 3 → ℕ) : ContDiff ℝ ∞ (linkMap p) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : EuclideanSpace ℂ (Fin 3) => z i := fun i =>
    ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars
      ℝ).contDiff
  exact ((contDiff_norm_sq ℝ).sub contDiff_const).prodMk
    (ContDiff.sum fun i _ => (h i).pow (p i))

/-- A point of the link is a common zero of the two functions. -/
theorem mem_brieskornLink_iff {p : Fin 3 → ℕ} {z : EuclideanSpace ℂ (Fin 3)} :
    z ∈ brieskornLink p ↔ linkMap p z = 0 := by
  simp [brieskornLink, linkMap, Prod.ext_iff, sub_eq_zero,
    sq_eq_one_iff]
  intro _ h
  linarith [norm_nonneg z]

/-- On the surface the outward vector is tangent. -/
theorem equationDeriv_brieskornOutward {p : Fin 3 → ℕ} (hp : ∀ i, 1 ≤ p i)
    (z : EuclideanSpace ℂ (Fin 3)) :
    equationDeriv p z (brieskornOutward p z) = ∑ i, z i ^ p i := by
  rw [equationDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : (p i : ℂ) ≠ 0 := by exact_mod_cast (show p i ≠ 0 by have := hp i; omega)
  conv_rhs => rw [show p i = p i - 1 + 1 by have := hp i; omega, pow_succ]
  simp only [brieskornOutward]
  field_simp

/-- The Hermitian product of a nonzero point with its outward vector is a positive real number. -/
theorem inner_brieskornOutward {p : Fin 3 → ℕ} (hp : ∀ i, 1 ≤ p i)
    {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ inner ℂ z (brieskornOutward p z) = (r : ℂ) := by
  refine ⟨∑ i, normSq (z i) / (p i : ℝ), ?_, ?_⟩
  · have hne : ∃ i, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (by ext i; exact h i)
    obtain ⟨i, hi⟩ := hne
    refine Finset.sum_pos' (fun j _ => div_nonneg (normSq_nonneg _) (Nat.cast_nonneg _))
      ⟨i, Finset.mem_univ i, div_pos (normSq_pos.2 hi) ?_⟩
    exact_mod_cast hp i
  · simp only [PiLp.inner_apply, brieskornOutward, RCLike.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normSq_eq_conj_mul_self]
    ring

/-- The derivative of the equation vanishes at no point of the link. -/
theorem exists_coeff_ne_zero {p : Fin 3 → ℕ} (hp : ∀ i, 1 ≤ p i)
    {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) : ∃ i, (p i : ℂ) * z i ^ (p i - 1) ≠ 0 := by
  by_contra h
  push Not at h
  refine hz ?_
  ext i
  have hi := h i
  have h0 : (p i : ℂ) ≠ 0 := by exact_mod_cast (show p i ≠ 0 by have := hp i; omega)
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hi).resolve_left h0)

/-- For positive exponents the link is the zero set of a submersion. -/
theorem isSubmersiveLevelSet_brieskornLink {p : Fin 3 → ℕ} (hp : ∀ i, 1 ≤ p i) :
    Manifold.IsSubmersiveLevelSet (brieskornLink p) (linkMap p) := by
  refine ⟨fun _ => mem_brieskornLink_iff, contDiff_linkMap p, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h
    have := hz.1
    simp [h] at this
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hp hz0
  obtain ⟨r, hr, hinner⟩ := inner_brieskornOutward hp hz0
  rw [(hasFDerivAt_linkMap p z).fderiv]
  rintro ⟨a, c⟩
  set u : EuclideanSpace ℂ (Fin 3) :=
    EuclideanSpace.single i (c / ((p i : ℂ) * z i ^ (p i - 1))) with hu
  have hwu : equationDeriv p z u = c := by
    rw [equationDeriv_apply, hu]
    simp [Finset.sum_ite_eq', mul_div_cancel₀ _ hi]
  have hw : equationDeriv p z (brieskornOutward p z) = 0 := by
    rw [equationDeriv_brieskornOutward hp z]
    exact hz.2
  have hre : inner ℝ z (brieskornOutward p z) = r := by
    change (inner ℂ z (brieskornOutward p z)).re = r
    rw [hinner, ofReal_re]
  refine ⟨u + ((a - 2 * inner ℝ z u) / (2 * r)) • brieskornOutward p z, ?_⟩
  ext : 1
  · simp [inner_add_right, inner_smul_right, hre]
    field_simp
    ring
  · simp [hw, hwu]

/-- The real dimensions of `ℂ³` and of `ℝ × ℂ` differ by `3`. -/
theorem finrank_euclideanSpace_complex :
    finrank ℝ (EuclideanSpace ℂ (Fin 3)) = 3 + finrank ℝ (ℝ × ℂ) := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin, finrank_prod, finrank_self,
    Complex.finrank_real_complex]

/-- On a complex plane the form is positive on `(u, iu, v, iv)`. -/
theorem kahlerSquare_complex_frame (u v : EuclideanSpace ℂ (Fin 3)) :
    kahlerSquare ![u, Complex.I • u, v, Complex.I • v] =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖inner ℂ u v‖ ^ 2 := by
  simp [kahlerSquare, inner_smul_left, inner_smul_right, Complex.sq_norm, normSq_apply,
    mul_im, mul_re, inner_self_eq_norm_sq_to_K, ← ofReal_pow]
  ring

/-- The conjugate cross product of two vectors of `ℂ³`: it is annihilated by the first as a
functional and is Hermitian orthogonal to the second. -/
def planeVector (a z : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![a 1 * (starRingEnd ℂ) (z 2) - a 2 * (starRingEnd ℂ) (z 1),
    a 2 * (starRingEnd ℂ) (z 0) - a 0 * (starRingEnd ℂ) (z 2),
    a 0 * (starRingEnd ℂ) (z 1) - a 1 * (starRingEnd ℂ) (z 0)]

/-- At a point of the link, the contact plane contains a vector `v` and the vector `iv`, and
with the outward vector `w` the form is positive on `(w, iw, v, iv)`. -/
theorem exists_positive_frame {p : Fin 3 → ℕ} (hp : ∀ i, 1 ≤ p i)
    {z : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ brieskornLink p) :
    ∃ t : Fin 3 → EuclideanSpace ℂ (Fin 3),
      (∀ j, fderiv ℝ (linkMap p) z (t j) = 0) ∧
        0 < kahlerSquare (Fin.cons (brieskornOutward p z) t) := by
  have hz0 : z ≠ 0 := by
    intro h
    have := hz.1
    simp [h] at this
  obtain ⟨r, hr, hinner⟩ := inner_brieskornOutward hp hz0
  set w := brieskornOutward p z with hwdef
  have hw : equationDeriv p z w = 0 := by
    rw [hwdef, equationDeriv_brieskornOutward hp z]
    exact hz.2
  set a : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun i => (p i : ℂ) * z i ^ (p i - 1) with ha
  have hLa : ∀ v, equationDeriv p z v = a 0 * v 0 + a 1 * v 1 + a 2 * v 2 := fun v => by
    rw [equationDeriv_apply, Fin.sum_univ_three]
  set b := planeVector a z with hb
  have hLb : equationDeriv p z b = 0 := by
    rw [hLa, hb]
    simp [planeVector]
    ring
  have hzb : inner ℂ z b = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, hb, planeVector]
    ring
  have hb0 : b ≠ 0 := by
    intro h
    have e0 : a 1 * (starRingEnd ℂ) (z 2) - a 2 * (starRingEnd ℂ) (z 1) = 0 := by
      simpa [hb, planeVector] using congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) h
    have e1 : a 2 * (starRingEnd ℂ) (z 0) - a 0 * (starRingEnd ℂ) (z 2) = 0 := by
      simpa [hb, planeVector] using congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) h
    have e2 : a 0 * (starRingEnd ℂ) (z 1) - a 1 * (starRingEnd ℂ) (z 0) = 0 := by
      simpa [hb, planeVector] using congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 2) h
    have hz1 : (starRingEnd ℂ) (z 0) * w 0 + (starRingEnd ℂ) (z 1) * w 1 +
        (starRingEnd ℂ) (z 2) * w 2 = (r : ℂ) := by
      rw [← hinner]
      simp [PiLp.inner_apply, Fin.sum_univ_three]
      ring
    have hw' := hw
    rw [hLa] at hw'
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    obtain ⟨i, hi⟩ := exists_coeff_ne_zero hp hz0
    have hi' : a i ≠ 0 := hi
    have k0 : (r : ℂ) * a 0 = 0 := by
      linear_combination -(a 0) * hz1 + w 1 * e2 - w 2 * e1 + (starRingEnd ℂ) (z 0) * hw'
    have k1 : (r : ℂ) * a 1 = 0 := by
      linear_combination -(a 1) * hz1 + w 2 * e0 - w 0 * e2 + (starRingEnd ℂ) (z 1) * hw'
    have k2 : (r : ℂ) * a 2 = 0 := by
      linear_combination -(a 2) * hz1 + w 0 * e1 - w 1 * e0 + (starRingEnd ℂ) (z 2) * hw'
    fin_cases i
    · exact hi' ((mul_eq_zero.1 k0).resolve_left hr0)
    · exact hi' ((mul_eq_zero.1 k1).resolve_left hr0)
    · exact hi' ((mul_eq_zero.1 k2).resolve_left hr0)
  have htan : ∀ v, equationDeriv p z v = 0 → (inner ℂ z v).re = 0 →
      fderiv ℝ (linkMap p) z v = 0 := by
    intro v h1 h2
    rw [(hasFDerivAt_linkMap p z).fderiv]
    ext : 1
    · have h2' : inner ℝ z v = 0 := h2
      simp [h2']
    · simp [h1]
  refine ⟨![Complex.I • w, b, Complex.I • b], fun j => ?_, ?_⟩
  · fin_cases j
    · exact htan _ (by simp [hw]) (by simp [inner_smul_right, hinner])
    · exact htan _ hLb (by simp [hzb])
    · exact htan _ (by simp [hLb]) (by simp [inner_smul_right, hzb])
  · change 0 < kahlerSquare ![w, Complex.I • w, b, Complex.I • b]
    rw [kahlerSquare_complex_frame]
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, inner_zero_right] at hinner
      exact hr.ne' (by exact_mod_cast hinner.symm)
    have hne : ‖inner ℂ w b‖ ≠ ‖w‖ * ‖b‖ := by
      intro h
      obtain ⟨c, hc, hbc⟩ := (norm_inner_eq_norm_iff hw0 hb0).1 h
      rw [hbc, inner_smul_right, hinner] at hzb
      exact mul_ne_zero hc (by exact_mod_cast hr.ne') hzb
    have hlt := lt_of_le_of_ne (norm_inner_le_norm w b) hne
    nlinarith [norm_nonneg (inner ℂ w b)]

/-- For positive exponents the link, with the charts of a submersive level set and the orientation
of the form above, is a Brieskorn manifold; so one exists. -/
theorem exists_isBrieskornManifold {p : Fin 3 → ℕ} (hp : ∀ i, 1 ≤ p i) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (brieskornLink p))
      (_ : IsManifold (𝓡 3) ∞ (brieskornLink p))
      (o : Manifold.Orientation (𝓡 3) (brieskornLink p)),
      IsBrieskornManifold p (brieskornLink p) o := by
  have h := isSubmersiveLevelSet_brieskornLink hp
  let _ := h.chartedSpace (n := 3) finrank_euclideanSpace_complex
  have hM : IsManifold (𝓡 3) ∞ (brieskornLink p) := h.isManifold finrank_euclideanSpace_complex
  have hM1 : IsManifold (𝓡 3) 1 (brieskornLink p) := IsManifold.of_le (n := ∞) (by simp)
  set ι : brieskornLink p → EuclideanSpace ℂ (Fin 3) := Subtype.val with hι
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ ι :=
    h.contMDiff_val finrank_euclideanSpace_complex
  have hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ι x) :=
    h.injective_mfderiv_val finrank_euclideanSpace_complex
  let L : ∀ x : brieskornLink p,
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) := fun x =>
    mvfderiv (𝓡 3) ι x
  let σ : Fin 3 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm
  let Ω : ∀ x : brieskornLink p, TangentSpace (𝓡 3) x
      [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))]→ₗ[ℝ] ℝ := fun x =>
    ((kahlerForm.curryLeft (brieskornOutward p (x : EuclideanSpace ℂ (Fin 3)))).compLinearMap
      (L x).toLinearMap).domDomCongr σ
  have hker : ∀ (x : brieskornLink p) v, fderiv ℝ (linkMap p) x (L x v) = 0 := by
    intro x v
    have hconst : (linkMap p ∘ ι) = fun _ => (0 : ℝ × ℂ) :=
      funext fun y => mem_brieskornLink_iff.1 y.2
    have hG : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℝ, ℝ × ℂ) (linkMap p) (ι x) :=
      (hasFDerivAt_linkMap p _).differentiableAt.mdifferentiableAt
    have h1 := mfderiv_comp x hG ((hsm x).mdifferentiableAt (by simp))
    rw [hconst, mfderiv_const, mfderiv_eq_fderiv] at h1
    exact (congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℝ × ℂ => T v) h1).symm
  have hΩ : ∀ x, Ω x ≠ 0 := by
    intro x h0
    obtain ⟨t, ht, hpos⟩ := exists_positive_frame hp x.2
    have hrange : (L x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3)).range =
        (fderiv ℝ (linkMap p) x :
          EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] ℝ × ℂ).ker := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact hker x v
      · have hi : Function.Injective
            (L x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3)) := hinj x
        rw [LinearMap.finrank_range_of_inj hi, finrank_euclideanSpace_fin]
        have hk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (linkMap p) x :
          EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] ℝ × ℂ)
        rw [LinearMap.range_eq_top.2 (h.surjective_fderiv x x.2), finrank_top,
          finrank_euclideanSpace_complex] at hk
        omega
    have hpre : ∀ j, ∃ v, L x v = t j := fun j => by
      have hm : t j ∈ (L x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3)).range :=
        hrange ▸ ht j
      exact hm
    choose v hv using hpre
    have h1 : Ω x (v ∘ σ.symm) = 0 := by rw [h0]; rfl
    refine hpos.ne' ?_
    have h2 : kahlerSquare (Fin.cons (brieskornOutward p (x : EuclideanSpace ℂ (Fin 3)))
        fun j => L x ((v ∘ σ.symm) (σ j))) = 0 := h1
    simpa [hv] using h2
  have hcont : ∀ (x₀ : brieskornLink p)
      (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)),
      ContinuousAt (fun x => Ω x fun i => tangentCoordChange (𝓡 3) x₀ x x (v i)) x₀ := by
    intro x₀ v
    have hL := Manifold.continuousAt_mvfderiv_comp_tangentCoordChange
      ((hsm x₀).of_le (m := 1) (by simp))
    have hfam : ContinuousAt (fun x : brieskornLink p =>
        (Fin.cons (brieskornOutward p (x : EuclideanSpace ℂ (Fin 3)))
          (fun j => L x (tangentCoordChange (𝓡 3) x₀ x x (v (σ j)))) :
          Fin 4 → EuclideanSpace ℂ (Fin 3))) x₀ := by
      rw [continuousAt_pi]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        refine Continuous.continuousAt ?_
        unfold brieskornOutward
        fun_prop
      · simp only [Fin.cons_succ]
        exact hL.clm_apply continuousAt_const
    have hD : Continuous fun u : Fin 4 → EuclideanSpace ℂ (Fin 3) => kahlerSquare u := by
      unfold kahlerSquare
      fun_prop
    exact hD.continuousAt.comp hfam
  let o : Manifold.Orientation (𝓡 3) (brieskornLink p) :=
    { toFun := fun x => rayOfNeZero ℝ (Ω x) (hΩ x)
      locally_const := Manifold.eventually_map_tangentCoordChange_rayOfNeZero Ω hΩ hcont }
  refine ⟨inferInstance, hM, o, hp, ι, ?_, Subtype.range_coe, fun x b hb => ?_⟩
  · exact ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hsm hinj,
      Topology.IsEmbedding.subtypeVal⟩
  · have h1 := (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b b.det (Ω x) b.det_ne_zero (hΩ x)).1 hb
    rw [b.det_self, one_mul] at h1
    exact h1

end Manifold3
