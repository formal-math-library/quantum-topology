import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Homology through equivalences with the derived category of modules

Let a triangulated category be equivalent, as a category, to the derived category of modules over a
ring. Then homology of complexes is a homological functor on it, as it is represented by the free
module of rank one.

## Main results

* `DerivedCategory.isHomological_comp_homologyFunctor`
-/

universe w' u v' u'

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {C : Type u'}
  [Category.{v'} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Homology is homological for every triangulated structure**: through an equivalence of
categories with the derived category of modules, whether or not it keeps triangles. -/
theorem isHomological_comp_homologyFunctor (F : C ⥤ DerivedCategory (ModuleCat.{u} R))
    [F.IsEquivalence] : (F ⋙ homologyFunctor (ModuleCat.{u} R) 0).IsHomological where
  exact T hT := by
    let H := homologyFunctor (ModuleCat.{u} R) 0
    let P := (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
    let i := singleHomologyIso (ModuleCat.of R R)
    refine (ShortComplex.moduleCat_exact_iff _).2 fun (x : H.obj (F.obj T.obj₂)) hx => ?_
    obtain ⟨φ, hφ, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of R R)
      (Y := F.obj T.obj₂) (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x))
    have h₀ : φ ≫ F.map T.mor₂ = 0 := by
      refine (existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := F.obj T.obj₃) 0).unique
        ?_ (by rw [Functor.map_zero, comp_zero])
      rw [Functor.map_comp, ← Category.assoc, hφ]
      ext
      exact (congrArg (H.map (F.map T.mor₂)).hom (one_smul R x)).trans hx
    let c : F.obj (F.objPreimage P) ≅ P := F.objObjPreimageIso P
    obtain ⟨ψ, hψ⟩ := F.map_surjective (c.hom ≫ φ)
    have h₁ : ψ ≫ T.mor₂ = 0 := F.map_injective (by
      rw [F.map_comp, hψ, Category.assoc, h₀, comp_zero, F.map_zero])
    obtain ⟨g, hg⟩ := T.coyoneda_exact₂ hT ψ h₁
    refine ⟨(i.inv ≫ H.map (c.inv ≫ F.map g)).hom (1 : R), ?_⟩
    have h₂ : (i.inv ≫ H.map (c.inv ≫ F.map g)) ≫ H.map (F.map T.mor₁) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x) := by
      rw [Category.assoc, ← H.map_comp, Category.assoc, ← F.map_comp, ← hg, hψ,
        Iso.inv_hom_id_assoc, hφ]
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h₂) (1 : R)).trans (one_smul R x)

end DerivedCategory

end
