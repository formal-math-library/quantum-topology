import Canon.Lemmas.Lie.EnvelopingCyclic
import Canon.Lie.VermaModule
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism

/-!
# Contravariant duality and dual Verma modules

Let `g` be a semisimple Lie algebra with a Cartan subalgebra `h` and an automorphism `ι`. Let
`τ` be the antiautomorphism of `U(g)` with `τ(x) = -ι(x)` for `x` in `g`. For a module `M` of
`U(g)` the dual `M~` is the space of linear forms on `M` spanned by those that vanish on all
weight spaces of `M` but one, with the action `(ξ f)(v) = f(τ(ξ) v)`. The dual Verma module
`I(λ)` is the dual of the Verma module of highest weight `λ`, for an involution `ι` that is `-1`
on `h`.

## Main definitions

* `UniversalEnvelopingAlgebra.twistedDualRep σ M`: the action of `U(g)` on all linear forms.
* `UniversalEnvelopingAlgebra.weightDual H M`: the space of linear forms `⊕_μ (M^μ)*`.
* `LieAlgebra.IsKilling.contravariantDual H σ M`: the module `M~`.
* `LieAlgebra.IsKilling.dualVermaRep H b σ hσ hσH l`: the dual Verma module `I(λ)`, for an
  involution `σ` that is `-1` on `h`.
-/

noncomputable section

open LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (σ : L ≃ₗ⁅K⁆ L)
  (H : LieSubalgebra K L) (M : Type*) [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

/-- The action of `U(g)` on the linear forms on a module `M`, through the antiautomorphism `τ`
of `U(g)` with `τ(x) = -σ(x)` for `x` in `g`: the element `ξ` sends the linear form `f` to the
linear form `v ↦ f(τ(ξ) v)`. -/
def twistedDualRep : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K (Dual K M) where
  toFun ξ := (Algebra.lsmul K K M (twistedPrincipalAnti σ ξ).unop).dualMap
  map_one' := by
    rw [map_one, MulOpposite.unop_one, map_one]
    exact LinearMap.dualMap_id
  map_mul' ξ η := by
    rw [map_mul, MulOpposite.unop_mul, map_mul]
    exact (LinearMap.dualMap_comp_dualMap _ _).symm
  map_zero' := by
    rw [map_zero, MulOpposite.unop_zero, map_zero]
    exact map_zero _
  map_add' ξ η := by
    rw [map_add, MulOpposite.unop_add, map_add]
    exact map_add _ _ _
  commutes' c := by
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op, AlgHom.commutes]
    ext f v
    rw [LinearMap.dualMap_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      LinearMap.smul_apply, map_smul]

/-- The space `⊕_μ (M^μ)*` of linear forms on a module `M` of `U(g)`: the span of the linear
forms `f` for which there is a linear form `μ` on the subalgebra `H` such that `f` vanishes on
every vector on which `H` acts by a linear form different from `μ`. -/
def weightDual : Submodule K (Dual K M) :=
  Submodule.span K {f | ∃ μ : Dual K H, ∀ ν : Dual K H, ν ≠ μ →
    ∀ v : M, (∀ h : H, ι K (h : L) • v = ν h • v) → f v = 0}

end UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

open UniversalEnvelopingAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) (σ : L ≃ₗ⁅K⁆ L) (M : Type*) [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

/-- The linear forms of `⊕_μ (M^μ)*` composed with the action of an element of `g` are again in
`⊕_μ (M^μ)*`: a root vector of the root `α` maps the weight space `M^ν` to `M^(ν + α)`. -/
theorem dualMap_lsmul_ι_mem_weightDual (y : L) {f : Dual K M} (hf : f ∈ weightDual H M) :
    (Algebra.lsmul K K M (ι K y)).dualMap f ∈ weightDual H M := by
  have hy : y ∈ ⨆ χ : Weight K H L, genWeightSpace L χ := by
    rw [iSup_genWeightSpace_eq_top' K H L]
    exact LieSubmodule.mem_top y
  revert f
  refine LieSubmodule.iSup_induction (motive := fun y => ∀ {f : Dual K M}, f ∈ weightDual H M →
    (Algebra.lsmul K K M (ι K y)).dualMap f ∈ weightDual H M) _ hy ?_ ?_ ?_
  · intro χ y hy f hf
    refine Submodule.span_induction (p := fun f _ =>
      (Algebra.lsmul K K M (ι K y)).dualMap f ∈ weightDual H M) ?_ ?_ ?_ ?_ hf
    · rintro f ⟨μ, hμ⟩
      refine Submodule.subset_span ⟨μ - Weight.toLinear K H L χ, fun ν hν v hv => ?_⟩
      rw [LinearMap.dualMap_apply]
      refine hμ (ν + Weight.toLinear K H L χ) (fun h => hν (eq_sub_of_add_eq h)) _ fun h => ?_
      have h1 : ι K (h : L) * ι K y = ι K y * ι K (h : L) + ι K ⁅(h : L), y⁆ := by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
        abel
      have h2 : ⁅(h : L), y⁆ = χ h • y := lie_eq_smul_of_mem_rootSpace hy h
      rw [Algebra.lsmul_coe, ← mul_smul, h1, add_smul, mul_smul, hv h, h2, map_smul, smul_assoc,
        smul_comm (ι K y) (ν h), ← add_smul]
      rfl
    · rw [map_zero]
      exact zero_mem _
    · intro f g _ _ hf hg
      rw [map_add]
      exact add_mem hf hg
    · intro c f _ hf
      rw [map_smul]
      exact Submodule.smul_mem _ c hf
  · intro f _
    rw [map_zero, map_zero, LinearMap.dualMap_apply', LinearMap.comp_zero]
    exact zero_mem _
  · intro y z hy hz f hf
    rw [map_add, map_add, LinearMap.dualMap_apply', LinearMap.comp_add]
    exact add_mem (hy hf) (hz hf)

/-- The space `⊕_μ (M^μ)*` is stable under the action of `U(g)` on the linear forms on `M`. -/
theorem twistedDualRep_mem_weightDual (ξ : UniversalEnvelopingAlgebra K L) {f : Dual K M}
    (hf : f ∈ weightDual H M) : twistedDualRep σ M ξ f ∈ weightDual H M := by
  refine algHom_mem_of_forall_ι (twistedDualRep σ M)
    { carrier := {A : Module.End K (Dual K M) | ∀ f ∈ weightDual H M, A f ∈ weightDual H M}
      mul_mem' := fun {A B} hA hB f hf => hA _ (hB _ hf)
      add_mem' := fun {A B} hA hB f hf => add_mem (hA _ hf) (hB _ hf)
      algebraMap_mem' := fun c f hf => by
        rw [Module.algebraMap_end_apply]
        exact Submodule.smul_mem _ c hf } (fun x f hf => ?_) ξ f hf
  have h1 : twistedDualRep σ M (ι K x) f = -(Algebra.lsmul K K M (ι K (σ x))).dualMap f := by
    change (Algebra.lsmul K K M (twistedPrincipalAnti σ (ι K x)).unop).dualMap f = _
    rw [twistedPrincipalAnti, lift_ι_apply]
    change (Algebra.lsmul K K M (-ι K (σ x))).dualMap f = _
    rw [map_neg, LinearMap.dualMap_apply', LinearMap.dualMap_apply', LinearMap.comp_neg]
  rw [h1]
  exact neg_mem (dualMap_lsmul_ι_mem_weightDual H M (σ x) hf)

/-- The dual `M~` of a module `M` of `U(g)`, for a semisimple Lie algebra `g` with a splitting
Cartan subalgebra `h` and an automorphism `σ` of `g`: the space `⊕_μ (M^μ)*` of the linear forms
on `M` spanned by those that vanish on all weight spaces of `M` for `h` but one, on which an
element `ξ` of `U(g)` sends the linear form `f` to `v ↦ f(τ(ξ) v)`. Here `τ` is the
antiautomorphism of `U(g)` with `τ(x) = -σ(x)` for `x` in `g`. The module is given by the
homomorphism of algebras from `U(g)` to the endomorphisms of the space. It is defined for every
module `M`; in the source `M` is the direct sum of its weight spaces, which are finite
dimensional, and then the space is the direct sum of the duals of the weight spaces. -/
def contravariantDual :
    UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K (weightDual H M) where
  toFun ξ := (twistedDualRep σ M ξ).restrict fun _ hf => twistedDualRep_mem_weightDual H σ M ξ hf
  map_one' := LinearMap.ext fun f => Subtype.ext <| by
    rw [LinearMap.coe_restrict_apply, map_one]
    rfl
  map_mul' ξ η := LinearMap.ext fun f => Subtype.ext <| by
    rw [LinearMap.coe_restrict_apply, map_mul]
    rfl
  map_zero' := LinearMap.ext fun f => Subtype.ext <| by
    rw [LinearMap.coe_restrict_apply, map_zero]
    rfl
  map_add' ξ η := LinearMap.ext fun f => Subtype.ext <| by
    rw [LinearMap.coe_restrict_apply, map_add]
    rfl
  commutes' c := LinearMap.ext fun f => Subtype.ext <| by
    rw [LinearMap.coe_restrict_apply, AlgHom.commutes]
    rfl

/-- The dual Verma module `I(λ) = M(λ)~` of a semisimple Lie algebra `g` with a splitting Cartan
subalgebra `h`, a system of positive roots, an involution `σ` of `g` that is `-1` on `h`, and a
linear form `λ` on `h`. Here `M(λ) = U(g) ⊗_{U(b)} K_λ` is the Verma module of highest weight
`λ`, on which the sum `n` of the positive root spaces acts by zero on `K_λ`, and `M(λ)~` is the
space `⊕_μ (M(λ)^μ)*` of the linear forms on `M(λ)` spanned by those that vanish on all weight
spaces of `M(λ)` but one, on which an element `ξ` of `U(g)` sends the linear form `f` to
`v ↦ f(τ(ξ) v)`, for the antiautomorphism `τ` of `U(g)` with `τ(x) = -σ(x)` for `x` in `g`; it
is the identity on `h`. The module is given by the homomorphism of algebras from `U(g)` to the
endomorphisms of the space. Weights are not shifted by `ρ`: the Verma module of highest weight
`λ` is `LieAlgebra.IsKilling.ShiftedVermaModule` at `λ + ρ`. The system of positive roots is
given by a base `b` of the root system, as the roots that are positive for `b`. Semisimple
means that the Killing form is nondegenerate (`LieAlgebra.IsKilling`), and the Cartan
subalgebra is assumed splitting (`LieModule.IsTriangularizable`), as every Cartan subalgebra is
over `ℂ`.

See more: milicic-localization-book p.100
See more: milicic-localization-book p.100
Convention: `σ` is the source's `ι`, an automorphism of `g` with its two laws as hypotheses: `σ (σ x) = x` for every `x` of `g`, and `σ h = -h` for every `h` of the Cartan subalgebra. Weights carry no shift by `ρ`, and the Cartan subalgebra is assumed splitting. -/
def dualVermaRep (_hσ : ∀ x : L, σ (σ x) = x) (_hσH : ∀ h : H, σ (h : L) = -(h : L))
    (l : Dual K H) :
    UniversalEnvelopingAlgebra K L →ₐ[K]
      Module.End K (weightDual H (ShiftedVermaModule H b (l + halfSumPos H b))) :=
  contravariantDual H σ (ShiftedVermaModule H b (l + halfSumPos H b))

end LieAlgebra.IsKilling

end
