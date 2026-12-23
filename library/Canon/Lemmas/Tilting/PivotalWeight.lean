/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Tilting.Category

/-!
# The pivotal structure of the restricted quantum group on weight vectors

The element `K_{2ρ}` acts on a vector of weight `λ` as the scalar `ζ ^ (2ρ, λ)`.  So on modules
which are the sums of their weight spaces, `QuantumGroup.RestrictedUq.pivotalCategory` is the one
pivotal structure whose isomorphism from `V` to `V**` is the canonical identification of vector
spaces multiplied by `ζ ^ (2ρ, λ)` on the vectors of weight `λ`.

## Main results

* `QuantumGroup.RestrictedUq.eq_pivotalCategory_iff`: this description of the pivotal structure.
-/

universe u

namespace QuantumGroup.RestrictedUq

open CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)
  (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
  [P.IsMonoidal] [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)]

/-- **The isomorphism of a module with its double dual.**  Let the representations in `P` be the
sums of their weight spaces.  A pivotal structure on them is the one that `K_{2ρ}` gives exactly
when its isomorphism from `T` to `T**` sends each vector `v` of weight `x` to `ζ ^ (2ρ, x)` times
the evaluation at `v`. -/
theorem eq_pivotalCategory_iff (hP : ∀ M, P M → IsTypeOne M.ρ)
    (Q : PivotalCategoryB P.FullSubcategory) :
    Q = pivotalCategory C ζ P ↔
      ∀ (T : P.FullSubcategory) (x : I → ℤ), ∀ v ∈ weightSpace T.obj.ρ x,
        ((Q.pivotalIso T).hom.hom.1 v : Module.Dual k (Module.Dual k T.obj.V)) =
          ((ζ ^ C.weight x C.twoRho : kˣ) : k) • Module.Dual.eval k T.obj.V v := by
  have h0 : ∀ (T : P.FullSubcategory) (x : I → ℤ), ∀ v ∈ weightSpace T.obj.ρ x,
      (((pivotalCategory C ζ P).pivotalIso T).hom.hom.1 v :
        Module.Dual k (Module.Dual k T.obj.V)) =
          ((ζ ^ C.weight x C.twoRho : kˣ) : k) • Module.Dual.eval k T.obj.V v := by
    intro T x v hv
    refine LinearMap.ext fun φ : Module.Dual k T.obj.V => ?_
    show φ (T.obj.ρ (K (RootDatum.rootLattice C) k ζ C.twoRho) v) = _
    rw [K_apply_of_mem_weightSpace hv, map_smul]
    rfl
  refine ⟨fun h => h ▸ h0, fun h => ?_⟩
  have key : Q.pivotalIso = (pivotalCategory C ζ P).pivotalIso := by
    funext T
    refine Iso.ext (ObjectProperty.hom_ext _ (Subtype.ext ?_))
    have hle : ⨆ x : I → ℤ, weightSpace T.obj.ρ x ≤ LinearMap.eqLocus
        ((Q.pivotalIso T).hom.hom.1) (((pivotalCategory C ζ P).pivotalIso T).hom.hom.1) :=
      iSup_le fun x v hv => (h T x v hv).trans (h0 T x v hv).symm
    rw [hP _ T.property] at hle
    exact LinearMap.ext fun v => hle Submodule.mem_top
  cases Q
  cases key
  rfl

end QuantumGroup.RestrictedUq
