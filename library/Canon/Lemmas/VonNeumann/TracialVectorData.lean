import Canon.Lemmas.VonNeumann.TracialGNS

/-!
# Tracial data from a trace vector

A unital `*`-subalgebra `A` of bounded operators on a Hilbert space with a unit vector `Ω` whose
vector functional `a ↦ ⟪Ω, a Ω⟫` is tracial on `A` is an instance of `TracialData`; when `Ω` is
cyclic for `A` the functional is faithful on `A`.

## Main results

* `TracialData.ofVector`: the tracial data of a `*`-subalgebra and a trace vector.
* `TracialData.ofVector_faithful`: faithfulness of the vector functional for a cyclic vector.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder

universe u

namespace TracialData

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The tracial data given by a unital `*`-subalgebra `A` of bounded operators and a unit vector
`Ω` whose vector functional is tracial on `A`: the algebra is `A` and the functional is
`a ↦ ⟪Ω, a Ω⟫`. -/
noncomputable def ofVector (A : StarSubalgebra ℂ (K →L[ℂ] K)) (Ω : K) (hΩ : ‖Ω‖ = 1)
    (htr : ∀ a ∈ A, ∀ b ∈ A, ⟪Ω, (a * b) Ω⟫_ℂ = ⟪Ω, (b * a) Ω⟫_ℂ) : TracialData K where
  alg := A
  tr :=
    { toFun := fun a => ⟪Ω, (a : K →L[ℂ] K) Ω⟫_ℂ
      map_add' := fun a b => by
        show ⟪Ω, ((a : K →L[ℂ] K) + (b : K →L[ℂ] K)) Ω⟫_ℂ = _
        rw [add_apply, inner_add_right]
      map_smul' := fun c a => by
        show ⟪Ω, (c • (a : K →L[ℂ] K)) Ω⟫_ℂ = c • ⟪Ω, (a : K →L[ℂ] K) Ω⟫_ℂ
        rw [smul_apply, inner_smul_right, smul_eq_mul] }
  tr_one := by
    show ⟪Ω, (1 : K →L[ℂ] K) Ω⟫_ℂ = 1
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  tr_mul_comm := fun a b => htr a a.2 b b.2
  tr_star := fun a => by
    show ⟪Ω, (star (a : K →L[ℂ] K)) Ω⟫_ℂ = conj ⟪Ω, (a : K →L[ℂ] K) Ω⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  tr_nonneg := fun a => by
    show 0 ≤ ⟪Ω, (star (a : K →L[ℂ] K) * (a : K →L[ℂ] K)) Ω⟫_ℂ
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    exact pow_nonneg (RCLike.ofReal_nonneg.mpr (norm_nonneg _)) 2
  tr_bound := fun a b => by
    have key : ∀ c : K →L[ℂ] K, (⟪Ω, (star c * c) Ω⟫_ℂ).re = ‖c Ω‖ ^ 2 := by
      intro c
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    show (⟪Ω, (star ((a : K →L[ℂ] K) * (b : K →L[ℂ] K)) *
        ((a : K →L[ℂ] K) * (b : K →L[ℂ] K))) Ω⟫_ℂ).re
      ≤ ‖(a : K →L[ℂ] K)‖ ^ 2 * (⟪Ω, (star (b : K →L[ℂ] K) * (b : K →L[ℂ] K)) Ω⟫_ℂ).re
    rw [key, key, mul_apply_eq_comp, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((a : K →L[ℂ] K).le_opNorm ((b : K →L[ℂ] K) Ω)) 2

variable (A : StarSubalgebra ℂ (K →L[ℂ] K)) (Ω : K) (hΩ : ‖Ω‖ = 1)
  (htr : ∀ a ∈ A, ∀ b ∈ A, ⟪Ω, (a * b) Ω⟫_ℂ = ⟪Ω, (b * a) Ω⟫_ℂ)

/-- **Faithfulness.** When the trace vector `Ω` is cyclic for `A`, the vector functional is
faithful on `A`: an element `a` with `⟪Ω, a⋆ a Ω⟫ = 0` is zero. -/
theorem ofVector_faithful (hcyc : ∀ ξ : K, ξ ∈ closure {η : K | ∃ a ∈ A, η = a Ω})
    (a : (ofVector A Ω hΩ htr).alg) (h : (ofVector A Ω hΩ htr).tr (star a * a) = 0) : a = 0 := by
  have h1 : ⟪Ω, (star (a : K →L[ℂ] K) * (a : K →L[ℂ] K)) Ω⟫_ℂ = 0 := h
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] at h1
  have h2 : (a : K →L[ℂ] K) Ω = 0 := inner_self_eq_zero.mp h1
  have h3 : (a : K →L[ℂ] K) = 0 :=
    VonNeumannAlgebra.eq_zero_of_apply_eq_zero hcyc htr
      (VonNeumannAlgebra.mem_bicommutant_of_mem a.2) h2
  exact Subtype.ext h3

end TracialData
