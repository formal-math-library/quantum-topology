/-
Dimensions of the representations of a finite group: quantum traces, and the sum of the squares
of the dimensions of the simple representations.
-/
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.SquaredNormValues
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Dimensions of the representations of a finite group

Let `G` be a group and `k` a field, with Mathlib's symmetric monoidal category `FDRep k G` of
finite-dimensional representations.

* `TensorCat.fdRep_ribbonScalarDim_refl`: the dimension of a representation with respect to the
  trivial twist is its dimension as a vector space.
* `TensorCat.fdRep_endScalar_quantumTrace_mul`: over an algebraically closed field, for a simple
  representation `X` and every isomorphism `ψ : X ≅ Xᘁᘁ`, the product of the quantum traces of
  `ψ` and of the dual of `ψ⁻¹` is `(dim X)^2`.
* `TensorCat.fdRepRegularHomEquiv`, `TensorCat.fdRep_finrank_regular_hom`: evaluation at the
  unit of the group algebra identifies the morphisms from the regular representation of a
  finite group to a representation `V` with `V`, so they form a space of the dimension of `V`.
* `TensorCat.fdRep_sum_sq_finrank`, `TensorCat.fdRep_finsum_sq_finrank`: for a finite group
  whose order is invertible in an algebraically closed field, the squares of the dimensions of
  the simple representations, one from each isomorphism class, add up to the order of the
  group.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Module

universe u

section Dim

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The forgetful functor from representations to vector spaces carries the trivial twist to
the trivial twist. -/
theorem fdRep_preservesTwist_forget :
    PreservesTwist (Action.forget (FGModuleCat.{u} k) G) (Iso.refl (𝟭 (FDRep k G)))
      (Iso.refl (𝟭 (FGModuleCat.{u} k))) := fun _ => rfl

/-- The dimension of a finite-dimensional representation of a group with respect to the
trivial twist of the symmetric category of representations is its dimension as a vector
space. -/
theorem fdRep_ribbonScalarDim_refl (X : FDRep k G) :
    ribbonScalarDim k (Iso.refl (𝟭 (FDRep k G))) X = (finrank k X : k) := by
  rw [← ribbonScalarDim_map k (Action.forget (FGModuleCat.{u} k) G)
    (fdRep_preservesTwist_forget k G) X]
  exact fgModuleCat_endScalar_ribbonDim_refl k _

/-- Over an algebraically closed field, for a simple finite-dimensional representation `X` of
a group and every isomorphism `ψ : X ≅ Xᘁᘁ`, the product of the quantum traces of `ψ` and of
the dual of `ψ⁻¹` is the square of the dimension of `X`. -/
theorem fdRep_endScalar_quantumTrace_mul [IsAlgClosed k] (X : FDRep k G) [Simple X]
    (ψ : X ≅ ((Xᘁ : FDRep k G)ᘁ : FDRep k G)) :
    endScalar k (quantumTraceB ψ.hom) * endScalar k (quantumTraceB (ψ.invᘁ)) =
      (finrank k X : k) ^ 2 := by
  have hX : Function.Bijective (algebraMap k (End X)) := bijective_algebraMap_end_of_simple k X
  rw [IsRibbon.endScalar_quantumTrace_mul_eq k isRibbon_refl_of_symmetric
    (fdRep_unit_end_bijective k G) hX ψ]
  exact congrArg (· ^ 2) (fdRep_ribbonScalarDim_refl k G X)

end Dim

section Regular

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

/-- A morphism from the regular representation is determined by the image of the unit of the
group algebra: it is the orbit morphism of that vector. -/
theorem fdRepOrbitHom_apply_one (V : FDRep k G)
    (f : FDRep.of (Representation.leftRegular k G) ⟶ V) :
    fdRepOrbitHom V (fdRepLin f (MonoidAlgebra.single (1 : G) (1 : k))) = f := by
  apply fdRepLin_injective
  have hcomm : ∀ (g : G) (x : MonoidAlgebra k G),
      fdRepLin f (Representation.leftRegular k G g x) = V.ρ g (fdRepLin f x) := by
    intro g x
    have h := f.comm g
    exact congrArg (fun φ => φ.hom.hom x) h
  show fdRepOrbitLin V _ = fdRepLin f
  apply MonoidAlgebra.lhom_ext'
  intro g
  refine LinearMap.ext_ring ?_
  show fdRepOrbitLin V _ (MonoidAlgebra.single g 1) = fdRepLin f (MonoidAlgebra.single g 1)
  rw [fdRepOrbitLin_single, one_smul, ← hcomm, Representation.ofMulAction_single, smul_eq_mul,
    mul_one]

/-- Evaluation at the unit of the group algebra, a linear isomorphism from the space of
morphisms from the regular representation of a finite group to a representation `V` onto `V`;
its inverse sends a vector to its orbit morphism. -/
noncomputable def fdRepRegularHomEquiv (V : FDRep k G) :
    (FDRep.of (Representation.leftRegular k G) ⟶ V) ≃ₗ[k] V where
  toFun f := fdRepLin f (MonoidAlgebra.single (1 : G) (1 : k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := fdRepOrbitHom V x
  left_inv f := fdRepOrbitHom_apply_one V f
  right_inv x := fdRepLin_orbitHom V x

/-- The morphisms from the regular representation of a finite group to a representation `V`
form a space of the dimension of `V`. -/
theorem fdRep_finrank_regular_hom (V : FDRep k G) :
    finrank k (FDRep.of (Representation.leftRegular k G) ⟶ V) = finrank k V :=
  (fdRepRegularHomEquiv V).finrank_eq

/-- The dimension of the regular representation of a finite group is the order of the
group. -/
theorem fdRep_finrank_regular :
    finrank k (FDRep.of (Representation.leftRegular k G)) = Nat.card G := by
  show finrank k (MonoidAlgebra k G) = Nat.card G
  rw [(MonoidAlgebra.coeffLinearEquiv (M := G) k).finrank_eq]
  have := Fintype.ofFinite G
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

variable (k G) [IsAlgClosed k] [NeZero (Nat.card G : k)]

/-- For a finite group whose order is invertible in an algebraically closed field, the squares
of the dimensions of the simple representations, one from each isomorphism class, add up to
the order of the group: the regular representation contains each simple representation as
many times as its dimension. -/
theorem fdRep_sum_sq_finrank [Fintype (SimpleClass (FDRep k G))] :
    ∑ a : SimpleClass (FDRep k G), finrank k a.out ^ 2 = Nat.card G := by
  have hF : IsFusion k (FDRep k G) := fdRep_isFusion k G
  have hsplit : ∀ X : FDRep k G, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := by
    intro X hX f
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, hc.symm⟩
  have key := finrank_hom_eq_sum_simpleClass k hsplit
    (FDRep.of (Representation.leftRegular k G)) (FDRep.of (Representation.leftRegular k G))
  rw [fdRep_finrank_regular_hom, fdRep_finrank_regular] at key
  rw [key]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fdRep_finrank_regular_hom,
    finrank_hom_symm_of_split k hsplit a.out (FDRep.of (Representation.leftRegular k G)),
    fdRep_finrank_regular_hom, sq]

/-- The same count in the ground field, as a sum over all classes of simple representations:
the squares of their dimensions add up to the order of the group. -/
theorem fdRep_finsum_sq_finrank :
    ∑ᶠ a : SimpleClass (FDRep k G), (finrank k a.out : k) ^ 2 = (Nat.card G : k) := by
  have hF : IsFusion k (FDRep k G) := fdRep_isFusion k G
  have hfin : Finite (SimpleClass (FDRep k G)) := SimpleClass.finite_of_isFiniteAbelian k _
  have := Fintype.ofFinite (SimpleClass (FDRep k G))
  rw [finsum_eq_sum_of_fintype, ← fdRep_sum_sq_finrank k G, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => (Nat.cast_pow _ _).symm

end Regular

end TensorCat
