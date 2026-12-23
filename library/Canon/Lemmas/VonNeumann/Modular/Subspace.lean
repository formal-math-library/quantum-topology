import Canon.Lemmas.VonNeumann.Modular.StandardSubspace
import Canon.Lemmas.VonNeumann.Modular.Duality
import Canon.Lemmas.VonNeumann.Basic

/-!
# The real subspace of the self-adjoint part of an algebra

For a cyclic separating vector `Ω` of a von Neumann algebra `M` the closure of `M_sa Ω` is a
standard subspace. The one of the commutant is its complement for the imaginary part of the inner
product, so the bounded modular data of the commutant are `R' = 2 - R`, `T' = T` and `J' = J`.

## Main results

* `TomitaTakesaki.IsCyclicSeparating.subspace`: the standard subspace.
* `TomitaTakesaki.IsCyclicSeparating.mem_commutant_subspace_iff`: the one of the commutant.
* `TomitaTakesaki.IsCyclicSeparating.J_commutant`: both have the same conjugation.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real subspace of the vectors `x Ω` with `x` self-adjoint in `M`. -/
noncomputable def selfAdjointOrbit (M : VonNeumannAlgebra H) (Ω : H) : Submodule ℝ H where
  carrier := {v | ∃ x ∈ M, IsSelfAdjoint x ∧ x Ω = v}
  add_mem' := by
    rintro _ _ ⟨x, hx, hxs, rfl⟩ ⟨y, hy, hys, rfl⟩
    exact ⟨x + y, add_mem hx hy, hxs.add hys, add_apply x y Ω⟩
  zero_mem' := ⟨0, zero_mem M, IsSelfAdjoint.zero _, zero_apply Ω⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, hxs, rfl⟩
    exact ⟨(c : ℂ) • x, VonNeumannAlgebra.smul_mem M _ hx,
      by rw [IsSelfAdjoint, star_smul, hxs.star_eq, Complex.star_def, Complex.conj_ofReal],
      by rw [smul_apply, Complex.coe_smul]⟩

/-- Membership in the orbit of the self-adjoint part. -/
theorem apply_mem_selfAdjointOrbit {M : VonNeumannAlgebra H} {Ω : H} {x : H →L[ℂ] H} (hx : x ∈ M)
    (hs : IsSelfAdjoint x) : x Ω ∈ selfAdjointOrbit M Ω :=
  ⟨x, hx, hs, rfl⟩

/-- A self-adjoint operator moves across an inner product. -/
theorem inner_isSelfAdjoint {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) (u v : H) :
    ⟪a u, v⟫_ℂ = ⟪u, a v⟫_ℂ := by
  conv_lhs => rw [← ha.star_eq, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-- Self-adjoint vectors of the algebra and of the commutant have real inner products. -/
theorem im_inner_eq_zero {M : VonNeumannAlgebra H} (Ω : H) {a b : H →L[ℂ] H} (ha : a ∈ M)
    (has : IsSelfAdjoint a) (hb : b ∈ M.commutant) (hbs : IsSelfAdjoint b) :
    (⟪a Ω, b Ω⟫_ℂ).im = 0 := by
  have h := congrArg (fun T : H →L[ℂ] H => ⟪Ω, T Ω⟫_ℂ) (VonNeumannAlgebra.mem_commutant_iff.1 hb a ha)
  simp only [mul_apply_eq_comp] at h
  rw [← inner_isSelfAdjoint has Ω (b Ω), ← inner_isSelfAdjoint hbs Ω (a Ω),
    ← inner_conj_symm (b Ω) (a Ω)] at h
  exact Complex.conj_eq_iff_im.1 h.symm

namespace IsCyclicSeparating

variable {M : VonNeumannAlgebra H} {Ω : H} (hΩ : IsCyclicSeparating M Ω)
include hΩ

/-- The vectors of the self-adjoint part span a dense subspace. -/
theorem dense_span_selfAdjointOrbit :
    Dense (Submodule.span ℂ (selfAdjointOrbit M Ω : Set H) : Set H) := by
  refine hΩ.dense.mono ?_
  rintro _ ⟨a, ha, rfl⟩
  have h : a = (2⁻¹ : ℂ) • (a + star a) + (2⁻¹ * Complex.I : ℂ) •
      ((-Complex.I) • (a - star a)) := by
    rw [smul_smul]
    have : (2⁻¹ * Complex.I * -Complex.I : ℂ) = 2⁻¹ := by
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    rw [this]; module
  show a Ω ∈ Submodule.span ℂ (selfAdjointOrbit M Ω : Set H)
  rw [h, add_apply]
  simp only [smul_apply]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  · exact apply_mem_selfAdjointOrbit (add_mem ha (star_mem ha)) (IsSelfAdjoint.add_star_self a)
  · refine apply_mem_selfAdjointOrbit (VonNeumannAlgebra.smul_mem M _ (sub_mem ha (star_mem ha))) ?_
    rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, map_neg, Complex.conj_I,
      neg_neg]
    module

/-- The closure of the vectors of the self-adjoint part, as a standard subspace. -/
noncomputable def subspace : StandardSubspace H where
  carrier := (selfAdjointOrbit M Ω).topologicalClosure
  isClosed := Submodule.isClosed_topologicalClosure _
  dense_span := hΩ.dense_span_selfAdjointOrbit.mono
    (Submodule.span_mono (Submodule.le_topologicalClosure _))
  eq_zero_of_smul_I_mem v hv hiv := by
    refine hΩ.commutant.dense_span_selfAdjointOrbit.eq_zero_of_inner_left (𝕜 := ℂ) fun w hw => ?_
    have key : ∀ u ∈ (selfAdjointOrbit M Ω).topologicalClosure, ∀ b ∈ M.commutant,
        IsSelfAdjoint b → (⟪u, b Ω⟫_ℂ).im = 0 := by
      intro u hu b hb hbs
      have hu' : u ∈ closure (selfAdjointOrbit M Ω : Set H) := hu
      have hcl : IsClosed {u : H | (⟪u, b Ω⟫_ℂ).im = 0} :=
        isClosed_eq (Complex.continuous_im.comp (continuous_id.inner continuous_const))
          continuous_const
      refine hcl.closure_subset_iff.2 ?_ hu'
      rintro _ ⟨a, ha, has, rfl⟩
      exact im_inner_eq_zero Ω ha has hb hbs
    refine Submodule.span_induction (p := fun x _ => ⟪v, x⟫_ℂ = 0) ?_ (inner_zero_right v)
      (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨b, hb, hbs, rfl⟩
    refine Complex.ext ?_ (key v hv b hb hbs)
    simpa [inner_smul_left] using key _ hiv b hb hbs

/-- Vectors of the self-adjoint part lie in the subspace. -/
theorem apply_mem_subspace {x : H →L[ℂ] H} (hx : x ∈ M) (hs : IsSelfAdjoint x) :
    x Ω ∈ hΩ.subspace.carrier :=
  Submodule.le_topologicalClosure _ (apply_mem_selfAdjointOrbit hx hs)

/-- The vector itself lies in the subspace. -/
theorem self_mem_subspace : Ω ∈ hΩ.subspace.carrier := by
  simpa using hΩ.apply_mem_subspace (one_mem M) (IsSelfAdjoint.one _)

/-- The second projection kills the vectors of the self-adjoint part of the commutant. -/
theorem Q_commutant_apply {b : H →L[ℂ] H} (hb : b ∈ M.commutant) (hbs : IsSelfAdjoint b) :
    hΩ.subspace.Q (b Ω) = 0 := by
  rw [StandardSubspace.Q_apply, hΩ.subspace.P_eq_zero, smul_zero]
  intro w hw
  have hw' : w ∈ closure (selfAdjointOrbit M Ω : Set H) := hw
  have hcl : IsClosed {w : H | (⟪(-Complex.I) • b Ω, w⟫_ℂ).re = 0} :=
    isClosed_eq (Complex.continuous_re.comp (continuous_const.inner continuous_id))
      continuous_const
  refine hcl.closure_subset_iff.2 ?_ hw'
  rintro _ ⟨a, ha, has, rfl⟩
  have h := im_inner_eq_zero Ω ha has hb hbs
  rw [← inner_conj_symm (a Ω) (b Ω), Complex.conj_im, neg_eq_zero] at h
  simp [inner_smul_left, h]

/-- The subspace of the commutant is the kernel of the second projection. -/
theorem mem_commutant_subspace_iff {v : H} :
    v ∈ hΩ.commutant.subspace.carrier ↔ hΩ.subspace.Q v = 0 := by
  constructor
  · intro hv
    have hv' : v ∈ closure (selfAdjointOrbit M.commutant Ω : Set H) := hv
    refine (isClosed_eq hΩ.subspace.Q.continuous continuous_const).closure_subset_iff.2 ?_ hv'
    rintro _ ⟨b, hb, hbs, rfl⟩
    exact hΩ.Q_commutant_apply hb hbs
  · intro hQ
    refine mem_closure_selfAdjoint hΩ fun a ha => ?_
    have hP : hΩ.subspace.P ((-Complex.I) • v) = 0 := by
      have := congrArg (fun x => (-Complex.I) • x) hQ
      simpa [StandardSubspace.Q_apply, smul_smul] using this
    have hsa : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
    have h := hΩ.subspace.re_inner_sub_P (v := (-Complex.I) • v)
      (hΩ.apply_mem_subspace (mul_mem (star_mem ha) ha) hsa)
    rw [hP, sub_zero, inner_smul_left] at h
    have e : ⟪v, (star a * a) Ω⟫_ℂ = ⟪a v, a Ω⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [e] at h
    rw [← inner_conj_symm (a Ω) (a v), Complex.conj_im, neg_eq_zero]
    simpa using h

/-- The first projection of the commutant is the complement of the second. -/
theorem P_commutant (v : H) : hΩ.commutant.subspace.P v = v - hΩ.subspace.Q v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := hΩ.commutant.subspace.carrier)
    (hΩ.mem_commutant_subspace_iff.2 (by rw [map_sub, StandardSubspace.Q_Q, sub_self]))
    fun w hw => ?_
  rw [sub_sub_cancel]
  show (⟪hΩ.subspace.Q v, w⟫_ℂ).re = 0
  rw [StandardSubspace.re_inner_Q, hΩ.mem_commutant_subspace_iff.1 hw, inner_zero_right,
    Complex.zero_re]

/-- The second projection of the commutant is the complement of the first. -/
theorem Q_commutant (v : H) : hΩ.commutant.subspace.Q v = v - hΩ.subspace.P v := by
  rw [StandardSubspace.Q_apply, hΩ.P_commutant, neg_smul, map_neg, smul_sub, smul_neg, smul_neg,
    StandardSubspace.Q_smul_I, smul_smul, smul_smul, Complex.I_mul_I]
  module

/-- The operator of the commutant is `2 - R`. -/
theorem R_commutant : hΩ.commutant.subspace.R = fc hΩ.subspace.R (fun r => 2 - (r : ℂ)) := by
  ext v
  rw [StandardSubspace.R_apply, hΩ.P_commutant, hΩ.Q_commutant,
    hΩ.subspace.isGapOperator.fc_sub (by fun_prop) (by fun_prop),
    hΩ.subspace.isGapOperator.fc_const, hΩ.subspace.isGapOperator.fc_id]
  have e : ((2 : ℂ) • (1 : H →L[ℂ] H)) v = (2 : ℂ) • v := by simp
  rw [sub_apply, e, StandardSubspace.R_apply]
  module

/-- The conjugate linear operator of the commutant is the same. -/
theorem D_commutant (v : H) : hΩ.commutant.subspace.D v = hΩ.subspace.D v := by
  simp only [StandardSubspace.D_apply, hΩ.P_commutant, hΩ.Q_commutant]; abel

/-- The calculus of the commutant is the reflected calculus. -/
theorem fc_commutant {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2)) :
    fc hΩ.commutant.subspace.R f = fc hΩ.subspace.R (fun r => f (2 - r)) := by
  have := hΩ.subspace.isGapOperator.isStarNormal
  have hG := hΩ.subspace.isGapOperator
  rw [hΩ.R_commutant]
  refine ((cfc_comp' (fun z : ℂ => f z.re) (fun z : ℂ => 2 - (z.re : ℂ)) hΩ.subspace.R
    (hf.comp Complex.continuous_re.continuousOn ?_) (by fun_prop)).symm).trans
    (cfc_congr fun z _ => by simp)
  rintro _ ⟨z, hz, rfl⟩
  have := hG.re_mem_Icc hz
  simp only [Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re, Set.mem_Icc]
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- The square root operator of the commutant is the same. -/
theorem T_commutant : hΩ.commutant.subspace.T = hΩ.subspace.T := by
  rw [StandardSubspace.T, hΩ.fc_commutant (by fun_prop)]
  exact hΩ.subspace.isGapOperator.fc_congr fun r _ => by simp [mul_comm]

/-- The conjugation of the commutant is the same. -/
theorem J_commutant (v : H) : hΩ.commutant.subspace.J v = hΩ.subspace.J v :=
  hΩ.subspace.denseRange_T.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w => by
    rw [StandardSubspace.J_T, ← T_commutant hΩ, StandardSubspace.J_T, hΩ.D_commutant]

end IsCyclicSeparating

end TomitaTakesaki
