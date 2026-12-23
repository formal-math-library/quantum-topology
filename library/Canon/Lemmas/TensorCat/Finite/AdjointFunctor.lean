/-
Right exact linear functors out of a finite linear abelian category have right adjoints.
-/
import Canon.Lemmas.TensorCat.Finite.Morita

/-!
# The adjoint functor theorem for finite linear abelian categories

Let `R` be a finite-dimensional algebra over a field `k` and `L` a `k`-linear category with
finite colimits. A right exact linear functor `H` from finitely generated `R`-modules to `L`
is the tensor product with the object `H R`, on which `R` acts from the right
(`FiniteModules.nonempty_actionTensor_iso`, the theorem of Eilenberg and Watts). When the
morphism spaces of `L` are finite dimensional, the tensor product with an object is left
adjoint to the functor of morphisms out of it, so `H` has a right adjoint
(`FiniteModules.isLeftAdjoint_of_preservesFiniteColimits`).

Since a finite linear abelian category is equivalent to a category of finitely generated
modules, every right exact linear functor from a finite linear abelian category to a linear
category with finite colimits and finite-dimensional morphism spaces has a right adjoint
(`IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits`,
`IsRightExactLinear.isLeftAdjoint`).
-/

open CategoryTheory CategoryTheory.Limits

universe v u₂ u w

namespace TensorCat

namespace FiniteModules

section EilenbergWatts

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R] [IsNoetherianRing R]
variable {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]

/-- The isomorphism `R ⊗_R Z ≅ Z` carries right multiplication by `r` on the module `R` to
the action of `r` on `Z`. -/
theorem actionTensor_map_mulRight_comp (Z : L) (a : R →ₐ[k] (End Z)ᵐᵒᵖ) (r : R) :
    (actionTensor k Z a).map (mulRight r) ≫ (actionTensorRingIso k Z a).hom =
      (actionTensorRingIso k Z a).hom ≫ (a r).unop := by
  apply (actionTensorHomEquiv k Z a (FGModuleCat.of R R) Z).injective
  rw [actionTensorHomEquiv_map_comp, actionTensorHomEquiv_comp,
    actionTensorHomEquiv_actionTensorRingIso_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  obtain ⟨s', rfl⟩ : ∃ s' : R, s' = s := ⟨s, rfl⟩
  change (ringActionHom k Z a).hom (s' * r) =
    homObj.ofHom k Z a (homObj.toHom k Z a ((ringActionHom k Z a).hom s') ≫ (a r).unop)
  rw [ringActionHom_apply, ringActionHom_apply, map_mul]
  rfl

/-- The theorem of Eilenberg and Watts for finitely generated modules: an additive,
`k`-linear functor `H` from the finitely generated modules over a Noetherian `k`-algebra
`R` to a `k`-linear category with finite colimits that preserves finite colimits is
isomorphic to the tensor product `X ↦ X ⊗_R H R` with its value at `R`, on which `R` acts
from the right through the right multiplications. -/
theorem nonempty_actionTensor_iso (H : FGModuleCat.{v} R ⥤ L) [H.Additive] [H.Linear k]
    [PreservesFiniteColimits H] :
    Nonempty (actionTensor k (H.obj (FGModuleCat.of R R)) (functorAction k H) ≅ H) := by
  obtain ⟨θ, hθ⟩ := exists_natTrans_of_commute
    (G := actionTensor k (H.obj (FGModuleCat.of R R)) (functorAction k H)) (G' := H)
    (φ := (actionTensorRingIso k (H.obj (FGModuleCat.of R R)) (functorAction k H)).hom)
    (fun e => by
      rw [eq_mulRight e, actionTensor_map_mulRight_comp, functorAction_apply])
  have : IsIso (θ.app (FGModuleCat.of R R)) := by
    rw [hθ]
    infer_instance
  have := isIso_of_isIso_app_ring θ
  exact ⟨asIso θ⟩

/-- A right exact linear functor from the finitely generated modules over a Noetherian
`k`-algebra to a `k`-linear category with finite colimits and finite-dimensional morphism
spaces has a right adjoint. -/
theorem isLeftAdjoint_of_preservesFiniteColimits (H : FGModuleCat.{v} R ⥤ L) [H.Additive]
    [H.Linear k] [PreservesFiniteColimits H] (hL : ∀ X Y : L, Module.Finite k (X ⟶ Y)) :
    H.IsLeftAdjoint := by
  obtain ⟨e⟩ := nonempty_actionTensor_iso k H
  have : ∀ W : L, Module.Finite k (H.obj (FGModuleCat.of R R) ⟶ W) := fun W => hL _ W
  exact ((actionTensorAdjunction k (H.obj (FGModuleCat.of R R)) (functorAction k H)).ofNatIsoLeft
    e).isLeftAdjoint

end EilenbergWatts

end FiniteModules

section AdjointFunctor

open ModuleCat

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]

/-- The adjoint functor theorem for finite linear abelian categories: an additive,
`k`-linear functor that preserves finite colimits, from a finite linear abelian category to
a linear category with finite colimits and finite-dimensional morphism spaces, has a right
adjoint. -/
theorem IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits {N : Type u₂}
    [Category.{v} N] [Preadditive N] [Linear k N] [HasFiniteColimits N] (F : M ⥤ N)
    [F.Additive] [F.Linear k] [PreservesFiniteColimits F]
    (hN : ∀ X Y : N, Module.Finite k (X ⟶ Y)) : F.IsLeftAdjoint := by
  obtain ⟨A, _, _, _, e, _, _⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat k M
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have : e.inverse.Additive := e.inverse_additive
  have : e.inverse.Linear k := e.inverseLinear k
  have : PreservesFiniteColimits e.inverse := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteColimits (e.inverse ⋙ F) := comp_preservesFiniteColimits _ _
  have h := FiniteModules.isLeftAdjoint_of_preservesFiniteColimits k (e.inverse ⋙ F) hN
  have : (e.functor ⋙ e.inverse ⋙ F).IsLeftAdjoint := inferInstance
  exact Functor.isLeftAdjoint_of_iso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm F ≪≫
      F.leftUnitor)

/-- A right exact linear functor from a finite linear abelian category to a linear category
with finite colimits and finite-dimensional morphism spaces has a right adjoint. -/
theorem IsRightExactLinear.isLeftAdjoint {N : Type u} [Category.{v} N] [Preadditive N]
    [Linear k N] [HasFiniteColimits N] {F : M ⥤ N} (hF : IsRightExactLinear k F)
    (hN : ∀ X Y : N, Module.Finite k (X ⟶ Y)) : F.IsLeftAdjoint := by
  obtain ⟨hadd, hlin, hcolim⟩ := hF
  exact IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits F hN

end AdjointFunctor

end TensorCat
