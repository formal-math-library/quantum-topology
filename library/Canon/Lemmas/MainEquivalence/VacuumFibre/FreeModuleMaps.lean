import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Hypercohomology
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Maps from the free module and cohomology

## Main results

* `SatakeTheory.MainEquivalence.nonempty_freeObject_linearEquiv`: maps from the free module of rank
  one to the translates of a complex are its cohomology.
-/

noncomputable section

universe u w

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson
open scoped ModuleCat

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasDerivedCategory.{u} (ModuleCat.{u} D)]

/-- **Maps from the free module** of rank one to the translates of a complex are its cohomology. -/
theorem nonempty_freeObject_linearEquiv (K : DerivedCategory (ModuleCat.{u} D)) (p : ℤ) :
    Nonempty ((freeObject D ⟶ K⟦p⟧) ≃ₗ[k] (homologyFunctor (ModuleCat.{u} D) p).obj K) := by
  have := linear_homologyFunctor (R := k) (C := ModuleCat.{u} D) 0
  have : Projective (ModuleCat.of D D) := (IsProjective.iff_projective _).1 inferInstance
  let H := homologyFunctor (ModuleCat.{u} D) 0
  let x : H.obj (freeObject D) := (singleHomologyIso (ModuleCat.of D D)).inv (1 : D)
  let f : (freeObject D ⟶ K⟦p⟧) →ₗ[k] H.obj (K⟦p⟧) :=
    { toFun g := H.map g x
      map_add' g g' := by simp
      map_smul' a g := by
        rw [H.map_smul]
        rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun g g' h => (existsUnique_map_homologyFunctor _).unique rfl ?_, fun y => ?_⟩
    · exact ModuleCat.hom_ext (LinearMap.ext_ring h.symm)
    · obtain ⟨g, hg, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of D D) (Y := K⟦p⟧)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton D _ y))
      exact ⟨g, (ConcreteCategory.congr_hom hg (1 : D)).trans (one_smul D y)⟩
  let i : H.obj (K⟦p⟧) ≅ (homologyFunctor (ModuleCat.{u} D) p).obj K :=
    (H.shiftIso p 0 p (add_zero p)).app K
  exact ⟨(LinearEquiv.ofBijective f hf).trans (i.toLinearEquiv.restrictScalars k)⟩

end SatakeTheory.MainEquivalence

end
