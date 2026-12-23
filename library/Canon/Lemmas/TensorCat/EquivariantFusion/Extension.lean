/-
The equivariantization of a fusion category and the extension by the group.
-/
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.Bimod.UnitEnd
import Canon.Lemmas.TensorCat.EquivariantFusion.Fusion
import Canon.Lemmas.TensorCat.EquivariantFusion.TrivialComponent
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# The equivariantization of a fusion category and the extension by the group

Let `T` be an action of a finite group `G` on a fusion category `C` over a field `k` in which
the order of `G` is invertible, by `k`-linear functors. The algebra of functions on `G` is a
connected separable algebra of the equivariantization, hence a special Frobenius algebra; its
bimodules form a fusion category, which is graded by `G` with component of degree `1` tensor
equivalent to `C`.

* `TensorCat.Equivariant.exists_grading_bimodCat_of_card_ne_zero`,
  `TensorCat.Equivariant.exists_grading_bimodCat`: the equivariantization has a connected
  special Frobenius algebra whose bimodules form a fusion category with a grading by `G` whose
  component of degree `1` is tensor equivalent to `C`.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Equivariant

variable (k : Type w') [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (T : GroupAction G C)
  [∀ g, (T.F g).Additive] [∀ g, (T.F g).Linear k]

/-- The equivariantization of a fusion category over `k` by an action of a finite group whose
order is invertible in `k` has a connected special Frobenius algebra, the algebra of functions
on the group, whose bimodules form a fusion category graded by the group, with component of
degree `1` tensor equivalent to the category. -/
theorem exists_grading_bimodCat_of_card_ne_zero (hG : (Nat.card G : k) ≠ 0) :
    ∃ (_ : MonoidalPreadditive (Equivariant T)) (_ : MonoidalLinear k (Equivariant T))
      (_ : HasCoequalizers (Equivariant T))
      (_ : ∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (A : Mon (Equivariant T)),
      IsSpecialFrobenius A.X ∧ Module.finrank k (𝟙_ (Equivariant T) ⟶ A.X) = 1 ∧
        IsFusion k (BimodCatB A) ∧ ∃ γ : Grading G (BimodCatB A),
          IsTensorEquivalent k C (γ.component 1).FullSubcategory := by
  classical
  have := Fintype.ofFinite G
  have hfus : IsFusion k (Equivariant T) := isFusion_of_card_ne_zero k T hG
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian k C
    infer_instance
  have hco : HasCoequalizers (Equivariant T) := IsMultitensor.hasCoequalizers k (Equivariant T)
  have hL := IsMultitensor.preservesColimits_tensorLeft k (C := Equivariant T)
  have hR := IsMultitensor.preservesColimits_tensorRight k (C := Equivariant T)
  have hconn : Module.finrank k (𝟙_ (Equivariant T) ⟶ (funAlg T).X) = 1 :=
    finrank_unit_hom_funAlg T k IsFusion.unit_end
  have hfrob : IsSpecialFrobenius (funAlg T).X :=
    isSpecialFrobenius_of_isSeparableAlgebra k (funAlg T) (isSeparableAlgebra_funAlg T) hconn
  have hbim : IsFusion k (BimodCatB (funAlg T)) :=
    BimodCatB.isFusion k (funAlg T) hfrob (BimodCatB.bijective_algebraMap_end_unit k (funAlg T) hconn)
  have hker : HasKernels (BimodCatB (funAlg T)) := IsLocallyFinite.hasKernels k _
  exact ⟨inferInstance, inferInstance, hco, hL, hR, funAlg T, hfrob, hconn, hbim,
    bimodGrading T (exists_bicone_simple k),
    isTensorEquivalent_component_one T k (exists_bicone_simple k)⟩

/-- The equivariantization of a fusion category over a field of characteristic zero by an
action of a finite group has a connected special Frobenius algebra whose bimodules form a
fusion category graded by the group, with component of degree `1` tensor equivalent to the
category. -/
theorem exists_grading_bimodCat [CharZero k] :
    ∃ (_ : MonoidalPreadditive (Equivariant T)) (_ : MonoidalLinear k (Equivariant T))
      (_ : HasCoequalizers (Equivariant T))
      (_ : ∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (A : Mon (Equivariant T)),
      IsSpecialFrobenius A.X ∧ Module.finrank k (𝟙_ (Equivariant T) ⟶ A.X) = 1 ∧
        IsFusion k (BimodCatB A) ∧ ∃ γ : Grading G (BimodCatB A),
          IsTensorEquivalent k C (γ.component 1).FullSubcategory :=
  exists_grading_bimodCat_of_card_ne_zero k T (Nat.cast_ne_zero.2 Nat.card_pos.ne')

end Equivariant

end TensorCat
