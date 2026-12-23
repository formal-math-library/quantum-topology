import Canon.Lemmas.VonNeumann.Modular.NaturalCone
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule

/-!
# Existence of standard forms

A von Neumann algebra with a cyclic and separating vector is in standard form on its own space:
the modular conjugation and the natural cone of the vector give the structure.

## Main results

* `TomitaTakesaki.IsCyclicSeparating.standardForm`: the standard form of a cyclic separating
  vector.
* `VonNeumannAlgebra.nonempty_standardForm_of_cyclic_separating`: existence.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace TomitaTakesaki

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ω : H}

namespace IsCyclicSeparating

variable (hΩ : IsCyclicSeparating M Ω)

/-- The right action `y ↦ J y* J`. -/
noncomputable def rightAction : M.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H)ᵐᵒᵖ where
  toFun y := MulOpposite.op (hΩ.subspace.conjOp (star (y : H →L[ℂ] H)))
  map_one' := by
    apply MulOpposite.unop_injective
    ext v
    simp [StandardSubspace.conjOp_apply, StandardSubspace.J_J]
  map_mul' x y := by
    apply MulOpposite.unop_injective
    ext v
    simp [StandardSubspace.conjOp_apply, StandardSubspace.J_J, star_mul]
  map_zero' := by
    apply MulOpposite.unop_injective
    ext v
    simp [StandardSubspace.conjOp_apply]
  map_add' x y := by
    apply MulOpposite.unop_injective
    ext v
    simp [StandardSubspace.conjOp_apply, star_add, map_add]
  commutes' c := by
    apply MulOpposite.unop_injective
    ext v
    simp [StandardSubspace.conjOp_apply, Algebra.algebraMap_eq_smul_one, StandardSubspace.J_smul,
      StandardSubspace.J_J]
  map_star' y := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_star, MulOpposite.unop_op, StarMemClass.coe_star, star_star]
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_
    simp only [StandardSubspace.conjOp_apply]
    rw [hΩ.subspace.inner_J_left]
    conv_rhs => rw [← hΩ.subspace.J_J u, StandardSubspace.inner_J_J,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The right action at a vector. -/
theorem rightAction_apply (y : M.toStarSubalgebra) (ξ : H) :
    (hΩ.rightAction y).unop ξ = hΩ.subspace.J (star (y : H →L[ℂ] H) (hΩ.subspace.J ξ)) := rfl

/-- The conjugation of a central element is its adjoint. -/
theorem conjOp_center {c : H →L[ℂ] H} (hc : c ∈ M) (hc' : c ∈ M.commutant) :
    hΩ.subspace.conjOp (star c) = c := by
  have key : ∀ k ∈ M, k ∈ M.commutant → IsSelfAdjoint k → hΩ.subspace.conjOp k = k := by
    intro k hk hk' hks
    refine hΩ.commutant.ext ?_ hk' ?_
    · exact hΩ.conjOp_mem_commutant hk
    set K := hΩ.subspace
    have hP : K.P (k Ω) = k Ω := K.P_eq_self_iff.2 (hΩ.apply_mem_subspace hk hks)
    have hQ : K.Q (k Ω) = 0 := hΩ.Q_commutant_apply hk' hks
    have hR : K.R (k Ω) = k Ω := by rw [StandardSubspace.R_apply, hP, hQ, add_zero]
    have hT : K.T (k Ω) = k Ω := by
      rw [StandardSubspace.T, K.isGapOperator.fc_apply_of_fixed hR (by fun_prop)]
      norm_num
    rw [hΩ.conjOp_apply_self]
    refine (congrArg (fun w => K.J w) hT.symm).trans ?_
    rw [K.J_T, StandardSubspace.D_apply, hP, hQ, sub_zero]
  have h1 := key _ (add_mem hc (star_mem hc)) (add_mem hc' (star_mem hc'))
    (IsSelfAdjoint.add_star_self c)
  have h2 := key (Complex.I • (star c - c))
    (VonNeumannAlgebra.smul_mem M _ (sub_mem (star_mem hc) hc))
    (VonNeumannAlgebra.smul_mem _ _ (sub_mem (star_mem hc') hc')) (by
      rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
        neg_smul, ← smul_neg, neg_sub])
  ext v
  have e1 := congrArg (fun T : H →L[ℂ] H => T v) h1
  have e2 := congrArg (fun T : H →L[ℂ] H => T v) h2
  simp only [StandardSubspace.conjOp_apply, add_apply, smul_apply, sub_apply, map_add,
    StandardSubspace.J_smul, Complex.star_def, Complex.conj_I, map_sub, neg_smul] at e1 e2 ⊢
  have e3 : hΩ.subspace.J (c (hΩ.subspace.J v)) - hΩ.subspace.J (star c (hΩ.subspace.J v)) =
      star c v - c v := smul_right_injective H Complex.I_ne_zero (by
    show Complex.I • _ = Complex.I • _
    rw [← e2, ← neg_sub (hΩ.subspace.J (star c (hΩ.subspace.J v))), smul_neg])
  linear_combination (norm := module) (2⁻¹ : ℂ) • e1 - (2⁻¹ : ℂ) • e3

/-- The standard form of a cyclic separating vector. -/
noncomputable def standardForm : VonNeumannAlgebra.StandardForm M where
  space := H
  rep := M.toStarSubalgebra.subtype
  rep_injective := Subtype.val_injective
  rep_normal := ⟨fun _ => le_rfl, fun _ _ => tendsto_comap.mono_left inf_le_left⟩
  mem_range_rep z hz := by
    refine ⟨⟨z, ?_⟩, rfl⟩
    have hr : Set.range M.toStarSubalgebra.subtype = (M : Set (H →L[ℂ] H)) := by
      ext w
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
    rw [hr, VonNeumannAlgebra.centralizer_centralizer] at hz
    exact hz
  J := hΩ.subspace.conjugation
  J_J := hΩ.subspace.J_J
  cone := hΩ.naturalCone
  cone_eq := Set.ext fun _ => hΩ.mem_naturalCone_iff
  right := hΩ.rightAction
  right_apply y ξ := rfl
  right_normal := by
    refine ⟨fun y => ?_, fun x _ => ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      rw [rightAction_apply, StandardSubspace.norm_J]
      refine ((star (y : H →L[ℂ] H)).le_opNorm _).trans (le_of_eq ?_)
      rw [norm_star, StandardSubspace.norm_J]
    · have hcont : ∀ v w : H, Continuous fun A : H →WOT[ℂ] H => ⟪v, A w⟫_ℂ := fun v w =>
        ContinuousLinearMapWOT.continuous_inner_apply continuous_id w v
      refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun ξ η => ?_
      have e : ∀ y : M.toStarSubalgebra, ⟪η, (hΩ.rightAction y).unop ξ⟫_ℂ =
          ⟪hΩ.subspace.J ξ, VonNeumannAlgebra.toWOT y (hΩ.subspace.J η)⟫_ℂ := fun y => by
        rw [rightAction_apply]
        conv_lhs => rw [← hΩ.subspace.J_J η, StandardSubspace.inner_J_J,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        rfl
      show Tendsto (fun y => ⟪η, (hΩ.rightAction y).unop ξ⟫_ℂ) _ (𝓝 ⟪η, (hΩ.rightAction x).unop ξ⟫_ℂ)
      simp only [e]
      exact ((hcont _ _).tendsto _).comp (tendsto_comap.mono_left inf_le_left)
  mem_commutant z := by
    constructor
    · intro hz
      have hzc : z ∈ M.commutant := VonNeumannAlgebra.mem_commutant_iff.2 fun g hg =>
        hz g ⟨⟨g, hg⟩, rfl⟩
      refine ⟨⟨_, star_mem (hΩ.conjOp_mem hzc)⟩, ContinuousLinearMap.ext fun v => ?_⟩
      rw [rightAction_apply]
      simp [StandardSubspace.conjOp_apply, StandardSubspace.J_J]
    · rintro ⟨y, rfl⟩ g ⟨x, rfl⟩
      exact VonNeumannAlgebra.mem_commutant_iff.1 (hΩ.conjOp_mem_commutant (star_mem y.2)) x x.2
  right_of_mem_center c hc := hΩ.conjOp_center c.2 hc
  J_of_mem_cone _ hξ := hΩ.J_of_mem_naturalCone hξ
  mul_right_mem_cone a ξ hξ := by
    have h := hΩ.mul_conjOp_mem_naturalCone a.2 hξ
    show (a : H →L[ℂ] H) ((hΩ.rightAction (star a)).unop ξ) ∈ hΩ.naturalCone
    rw [rightAction_apply, StarMemClass.coe_star, star_star]
    exact h

end IsCyclicSeparating

end TomitaTakesaki

namespace VonNeumannAlgebra

/-- **Existence of standard forms.** A von Neumann algebra with a cyclic separating vector has a
standard form. -/
theorem nonempty_standardForm_of_cyclic_separating {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) {Ω : H}
    (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H))))
    (hs : ∀ x ∈ M, x Ω = 0 → x = 0) : Nonempty (StandardForm M) :=
  ⟨(TomitaTakesaki.IsCyclicSeparating.of_separating hd hs).standardForm⟩

end VonNeumannAlgebra
