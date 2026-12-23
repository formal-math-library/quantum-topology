/-
Generators of the cone of a standard form.
-/
import Canon.Lemmas.VonNeumann.StandardForm.ConeDistance

/-!
# Generators of the cone of a standard form

If the vectors `v` of a part `P` of the cone span a dense subspace, then the cone is the closed
convex hull of the vectors `x J x J v`.

## Main definitions

* `VonNeumannAlgebra.StandardForm.coneGenerators`: the vectors `x J x J v`.

## Main results

* `VonNeumannAlgebra.StandardForm.closure_convexHull_coneGenerators`: they generate the cone.
-/

universe u

open TomitaTakesaki
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

namespace StandardForm

variable (S : StandardForm M)

/-- The vectors `x J x J v` for `v` in `P`. -/
def coneGenerators (P : Set S.space) : Set S.space :=
  {w | ∃ v ∈ P, ∃ x, S.rep x (S.J (S.rep x (S.J v))) = w}

/-- Orthogonal vectors of the cone are separated by a self-adjoint element. -/
theorem exists_rep_eq {a b : S.space} (ha : a ∈ S.cone) (hb : b ∈ S.cone) (hab : ⟪a, b⟫_ℂ = 0) :
    ∃ e, star e = e ∧ S.rep e a = 0 ∧ S.rep e b = b := by
  set V := Bicommutant.orbitClosure S.algebra.commutant.toStarSubalgebra b
  have hP : V.starProjection ∈ S.algebra.commutant.commutant := mem_commutant_iff.2 fun g hg =>
    Bicommutant.starProjection_orbitClosure_mem_centralizer _ b g hg
  rw [commutant_commutant] at hP
  obtain ⟨e, he⟩ := IsNormalMap.mem_range.1 hP
  refine ⟨e, S.rep_injective (by rw [map_star, he, (isSelfAdjoint_starProjection V).star_eq]), ?_,
    ?_⟩
  · rw [he, Submodule.starProjection_apply_eq_zero_iff]
    refine (Submodule.orthogonal_closure _).ge ((Submodule.mem_orthogonal _ a).2 ?_)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, rfl⟩ := S.mem_algebra_commutant.1 hc
    show ⟪(S.right y).unop b, a⟫_ℂ = 0
    rw [S.right_apply, S.J_of_mem_cone b hb, ← S.J_of_mem_cone a ha, inner_map_map_antiunitary]
    exact S.inner_rep_eq_zero ha hb hab _
  · rw [he]
    exact Submodule.starProjection_eq_self_iff.2 (Bicommutant.self_mem_orbitClosure _ b)

variable {S} {P : Set S.space}

/-- A generator lies in the cone. -/
theorem coneGenerators_subset (hP : P ⊆ S.cone) : S.coneGenerators P ⊆ S.cone := by
  rintro _ ⟨v, hv, x, rfl⟩
  have h := S.mul_right_mem_cone x v (hP hv)
  rwa [S.right_apply, star_star] at h

/-- A vector that the conjugation fixes lies in the cone if its products with the generators are
not negative. -/
theorem mem_cone_of_coneGenerators (hP : P ⊆ S.cone)
    (hd : Dense (Submodule.span ℂ P : Set S.space)) {v : S.space} (hv : S.J v = v)
    (h : ∀ w ∈ S.coneGenerators P, 0 ≤ (⟪v, w⟫_ℂ).re) : v ∈ S.cone := by
  obtain ⟨a, ha, b, hb, rfl, hab⟩ := S.exists_sub_eq hv
  obtain ⟨e, hs, hea, heb⟩ := S.exists_rep_eq ha hb hab
  have hsa : ∀ u w, ⟪u, S.rep e w⟫_ℂ = ⟪S.rep e u, w⟫_ℂ := fun u w => by
    conv_lhs => rw [← hs, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  suffices hb0 : b = 0 by rwa [hb0, sub_zero]
  have key : ∀ x ∈ P, ⟪b, x⟫_ℂ = 0 := fun x hx => by
    have h₁ := h _ ⟨x, hx, e, rfl⟩
    have h₂ : ⟪a - b, S.rep e (S.J (S.rep e (S.J x)))⟫_ℂ = -⟪x, b⟫_ℂ := by
      rw [hsa, map_sub, hea, heb, zero_sub, inner_neg_left, S.J_of_mem_cone x (hP hx)]
      conv_lhs => rw [← S.J_of_mem_cone b hb]
      rw [inner_map_map_antiunitary, ← hsa, heb]
    have h₃ := Complex.nonneg_iff.1 (S.inner_nonneg (hP hx) hb)
    rw [h₂, Complex.neg_re] at h₁
    have h₄ : ⟪x, b⟫_ℂ = 0 := Complex.ext (le_antisymm (neg_nonneg.1 h₁) h₃.1) h₃.2.symm
    rw [← inner_conj_symm, h₄, map_zero]
  refine hd.eq_zero_of_inner_left ℂ fun u hu => Submodule.span_induction
    (p := fun u _ => ⟪b, u⟫_ℂ = 0) key (inner_zero_right b)
    (fun u w _ _ hu hw => by rw [inner_add_right, hu, hw, add_zero])
    (fun c u _ hu => by rw [inner_smul_right, hu, mul_zero]) hu

attribute [local instance] InnerProductSpace.complexToReal

/-- **A total part of the cone generates it.** -/
theorem closure_convexHull_coneGenerators (hn : P.Nonempty) (hP : P ⊆ S.cone)
    (hd : Dense (Submodule.span ℂ P : Set S.space)) :
    closure (convexHull ℝ (S.coneGenerators P)) = S.cone := by
  refine (closure_minimal (convexHull_min (coneGenerators_subset hP) (convex_of_selfDual S.cone_eq))
    S.isClosed_cone).antisymm fun v hv => ?_
  have hsmul : ∀ {t : ℝ}, 0 ≤ t → ∀ w ∈ S.coneGenerators P,
      (t : ℂ) • w ∈ closure (convexHull ℝ (S.coneGenerators P)) := by
    rintro t ht _ ⟨x, hx, y, rfl⟩
    refine subset_closure (subset_convexHull ℝ _ ⟨x, hx, (√t : ℂ) • y, ?_⟩)
    simp only [map_smul, smul_apply, map_smulₛₗ, Complex.conj_ofReal, smul_smul]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  have hc := (convex_convexHull ℝ (S.coneGenerators P)).closure
  obtain ⟨x₀, hx₀⟩ := hn
  obtain ⟨q, hq, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_, hsmul le_rfl _ ⟨x₀, hx₀, 0, rfl⟩⟩ isClosed_closure.isComplete hc v
  have key := (norm_eq_iInf_iff_real_inner_le_zero hc hq).1 hmin
  simp only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] at key
  have hqc : q ∈ S.cone := closure_minimal (convexHull_min (coneGenerators_subset hP)
    (convex_of_selfDual S.cone_eq)) S.isClosed_cone hq
  have h₀ : 0 ≤ (⟪v - q, q⟫_ℂ).re := by
    have h := key _ (hsmul le_rfl _ ⟨x₀, hx₀, 0, rfl⟩)
    rw [Complex.ofReal_zero, zero_smul, zero_sub, inner_neg_right] at h
    simpa using h
  have hqv : q - v ∈ S.cone := by
    refine mem_cone_of_coneGenerators hP hd
      (by rw [map_sub, S.J_of_mem_cone q hqc, S.J_of_mem_cone v hv]) fun w hw => ?_
    by_contra hneg
    rw [← neg_sub v q, inner_neg_left, Complex.neg_re, not_le, neg_lt_zero] at hneg
    have h := key _ (hsmul (div_nonneg (add_nonneg h₀ zero_le_one) hneg.le) w hw)
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      div_mul_cancel₀ _ hneg.ne'] at h
    linarith
  have h₁ := (Complex.nonneg_iff.1 (S.inner_nonneg hqv hv)).1
  have h₂ : (⟪q - v, q - v⟫_ℂ).re ≤ 0 := by
    rw [inner_sub_right, Complex.sub_re, ← neg_sub v q, inner_neg_left, Complex.neg_re]
    rw [← neg_sub v q] at h₁
    linarith
  rwa [← sub_eq_zero.1 ((re_inner_self_nonpos (𝕜 := ℂ)).1 h₂)]

end StandardForm

end VonNeumannAlgebra
