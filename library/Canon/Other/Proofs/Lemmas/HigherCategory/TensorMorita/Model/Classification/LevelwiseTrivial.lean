import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeComparison

/-!
# Levelwise weak equivalences which are discrete fibrations

A discrete fibration of discretely fibrant Segal spaces which is a levelwise weak equivalence
gives a trivial fibration of vertices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {X Y : SimplicialSpace.{u}} {F : X ⟶ Y}

/-- A discrete fibration of discretely fibrant Segal spaces which is a levelwise weak equivalence
gives a trivial fibration of vertices. -/
theorem rlp_levelVerticesMap_of_levelwise (hF : IsDiscreteFibration F) (hX : X.IsDiscretelyFibrant)
    (hY : Y.IsDiscretelyFibrant) (sX : X.IsSegalSpace) (sY : Y.IsSegalSpace)
    (hw : IsLevelwiseWeakEquivalence F) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (levelVerticesMap F) := by
  have := sX.isKan
  have := sY.isKan
  have e₀ : ∀ a, discretePostcomp F (SSet.stdSimplex.{u}.obj a) ≫ (evalStd a Y).hom =
      (evalStd a X).hom ≫ F.app (op a) := fun a ↦ SSet.hom_ext fun _ ↦ rfl
  have hst : ∀ a, IsWeakEquivalence (discretePostcomp F (SSet.stdSimplex.{u}.obj a)) := fun a ↦ by
    refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (evalStd a Y).hom)).1 ?_
    rw [e₀]
    exact (IsWeakEquivalence.of_isIso _).comp (hw _)
  have hK := fun K : SSet.{u} ↦ hY.kanComplex_mapSpace K
  refine rlp_levelVerticesMap hF hX hY sX sY ?_ ?_
  · have := hF.fibration_discretePostcomp (SSet.stdSimplex.{u}.obj ⦋0⦌)
    have hr := (hst ⦋0⦌).rlp_of_fibration
    have : (MorphismProperty.monomorphisms SSet.{u}).rlp (F.app (op ⦋0⦌)) :=
      ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
        (Arrow.isoMk (evalStd ⦋0⦌ X) (evalStd ⦋0⦌ Y) (e₀ ⦋0⦌).symm)).1 hr
    intro y
    have := this (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (inferInstanceAs (Mono _))
    have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
        (F.app (op ⦋0⦌)) (SSet.yonedaEquiv.symm y) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    exact ⟨SSet.yonedaEquiv sq.lift, (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))⟩
  · let c := (∂Δ[1] : SSet.Subcomplex.{u} Δ[1]).ι
    have := hF c inferInstance
    have := kanComplex_relativeTarget (F := F) hX hY c
    refine IsWeakEquivalence.rlp_of_fibration ?_
    have := hF.fibration_discretePostcomp ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})
    have hb : IsWeakEquivalence
        (discretePostcomp F ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})) := by
      have := isIso_boundaryEval X
      have := isIso_boundaryEval Y
      refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (boundaryEval Y))).1 ?_
      have e : discretePostcomp F _ ≫ boundaryEval Y =
          boundaryEval X ≫ (F.app (op ⦋0⦌) ⊗ₘ F.app (op ⦋0⦌)) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
          simp only [boundaryEval, Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.tensorHom_fst,
            CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst_assoc,
            CartesianMonoidalCategory.lift_snd_assoc] <;>
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (discretePostcomp_precomp F _))).trans ((Category.assoc _ _ _).trans
              (congrArg (_ ≫ ·) (e₀ _)))
      rw [e]
      exact (IsWeakEquivalence.of_isIso _).comp ((hw _).tensorHom (hw _))
    have h₁ : IsWeakEquivalence
        (pullback.fst (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F _)) :=
      .of_rlp (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
        hb.rlp_of_fibration)
    refine (IsWeakEquivalence.comp_iff_left h₁).1 ?_
    rw [relativeRestriction, pullback.lift_fst]
    exact hst ⦋1⦌

end Canon.SimplicialSpace
