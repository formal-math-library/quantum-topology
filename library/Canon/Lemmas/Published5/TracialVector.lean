import Canon.Lemmas.VonNeumann.Modular.StandardForm

/-!
# The standard form of a trace

For a cyclic separating vector `Ω` whose functional is a trace the modular conjugation is
`x Ω ↦ x* Ω`, and the right action is multiplication from the right.

## Main results

* `TomitaTakesaki.IsCyclicSeparating.J_apply_of_trace`: the conjugation.
* `TomitaTakesaki.IsCyclicSeparating.right_apply_of_trace`: the right action.
-/

open scoped InnerProductSpace

namespace TomitaTakesaki.IsCyclicSeparating

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ω : H} (hΩ : IsCyclicSeparating M Ω)
  (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪Ω, x (y Ω)⟫_ℂ = ⟪Ω, y (x Ω)⟫_ℂ)

include htr

theorem J_apply_of_isSelfAdjoint {a : H →L[ℂ] H} (ha : a ∈ M) (has : IsSelfAdjoint a) :
    hΩ.subspace.J (a Ω) = a Ω := by
  set K := hΩ.subspace
  have hP : K.P (a Ω) = a Ω := K.P_eq_self_iff.2 (hΩ.apply_mem_subspace ha has)
  have hQ : K.Q (a Ω) = 0 := by
    rw [StandardSubspace.Q_apply, K.P_eq_zero, smul_zero]
    intro w hw
    have hw' : w ∈ closure (selfAdjointOrbit M Ω : Set H) := hw
    have hcl : IsClosed {w : H | (⟪(-Complex.I) • a Ω, w⟫_ℂ).re = 0} :=
      isClosed_eq (Complex.continuous_re.comp (continuous_const.inner continuous_id))
        continuous_const
    refine hcl.closure_subset_iff.2 ?_ hw'
    rintro _ ⟨b, hb, hbs, rfl⟩
    have h1 : (⟪a Ω, b Ω⟫_ℂ).im = 0 := by
      rw [← Complex.conj_eq_iff_im, inner_conj_symm]
      have h2 : ∀ {x y : H →L[ℂ] H}, IsSelfAdjoint x → ⟪x Ω, y Ω⟫_ℂ = ⟪Ω, x (y Ω)⟫_ℂ :=
        fun {x y} hx => by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hx.star_eq]
      rw [h2 has, h2 hbs, htr b hb a ha]
    show (⟪(-Complex.I) • a Ω, b Ω⟫_ℂ).re = 0
    rw [inner_smul_left]
    simp [h1]
  have hR : K.R (a Ω) = a Ω := by rw [StandardSubspace.R_apply, hP, hQ, add_zero]
  have hT : K.T (a Ω) = a Ω := by
    rw [StandardSubspace.T, K.isGapOperator.fc_apply_of_fixed hR (by fun_prop)]
    norm_num
  refine (congrArg (fun w => K.J w) hT.symm).trans ?_
  rw [K.J_T, StandardSubspace.D_apply, hP, hQ, sub_zero]

/-- The modular conjugation of a trace. -/
theorem J_apply_of_trace {a : H →L[ℂ] H} (ha : a ∈ M) : hΩ.subspace.J (a Ω) = star a Ω := by
  have h1 := hΩ.J_apply_of_isSelfAdjoint htr (add_mem ha (star_mem ha))
    (IsSelfAdjoint.add_star_self a)
  have h2 := hΩ.J_apply_of_isSelfAdjoint htr
    (VonNeumannAlgebra.smul_mem M Complex.I (sub_mem ha (star_mem ha))) (by
      rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
        neg_smul, ← smul_neg, neg_sub])
  simp only [add_apply, smul_apply, sub_apply, map_add, map_sub, StandardSubspace.J_smul,
    Complex.star_def, Complex.conj_I] at h1 h2
  have h3 : hΩ.subspace.J (a Ω) - hΩ.subspace.J (star a Ω) = star a Ω - a Ω :=
    smul_right_injective H Complex.I_ne_zero (by
      show Complex.I • _ = Complex.I • _
      rw [← neg_sub (a Ω), smul_neg, ← h2, neg_smul, neg_neg])
  linear_combination (norm := module) (2⁻¹ : ℂ) • h1 + (2⁻¹ : ℂ) • h3

/-- The right action in the standard form of a trace. -/
theorem right_apply_of_trace (y : M.toStarSubalgebra) {a : H →L[ℂ] H} (ha : a ∈ M) :
    (hΩ.standardForm.right y).unop (a Ω) = a ((y : H →L[ℂ] H) Ω) := by
  refine (hΩ.rightAction_apply y (a Ω)).trans ?_
  rw [hΩ.J_apply_of_trace htr ha]
  refine (hΩ.J_apply_of_trace htr (mul_mem (star_mem y.2) (star_mem ha))).trans ?_
  rw [star_mul, star_star, star_star]
  rfl

end TomitaTakesaki.IsCyclicSeparating
