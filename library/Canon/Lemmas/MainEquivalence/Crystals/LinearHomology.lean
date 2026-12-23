import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Hypercohomology
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Linearity of cohomology under equivalences with derived categories of modules

## Main results

* `DerivedCategory.linear_inv_comp_homologyFunctor`: linearity is seen on maps out of the free
  module.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace DerivedCategory

variable {k : Type u} [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasDerivedCategory.{u} (ModuleCat.{u} D)] {C : Type v} [Category.{w} C] [Preadditive C]
  [Linear k C]

open StatementNotions.WebsterWilliamson in
/-- Cohomology in degree zero after the inverse of an equivalence is linear, if the equivalence is
linear on maps out of the free module. -/
theorem linear_inv_comp_homologyFunctor {E : DerivedCategory (ModuleCat.{u} D) ⥤ C}
    [E.IsEquivalence] (h : ∀ {K : DerivedCategory (ModuleCat.{u} D)} (f : freeObject D ⟶ K) (a : k),
      E.map (a • f) = a • E.map f) : (E.inv ⋙ homologyFunctor (ModuleCat.{u} D) 0).Linear k := by
  have := linear_homologyFunctor (R := k) (C := ModuleCat.{u} D) 0
  have : Projective (ModuleCat.of D D) := (IsProjective.iff_projective _).1 inferInstance
  rw [Functor.linear_iff]
  intro Y a
  let H := homologyFunctor (ModuleCat.{u} D) 0
  let t := E.inv.map (a • 𝟙 Y)
  have ht : E.map t = a • 𝟙 _ := by
    let ε : E.inv ⋙ E ≅ 𝟭 C := E.asEquivalence.counitIso
    refine (cancel_mono (ε.hom.app Y)).1 ((ε.hom.naturality (a • 𝟙 Y)).trans ?_)
    simp [ε]
  have hg (g : freeObject D ⟶ E.inv.obj Y) : g ≫ t = a • g := E.map_injective (by
    rw [E.map_comp, ht, Linear.comp_smul, Category.comp_id, h])
  ext x
  obtain ⟨g, hx, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of D D)
    (Y := E.inv.obj Y) (ModuleCat.ofHom (LinearMap.toSpanSingleton D _ x))
  have h' : ModuleCat.ofHom (LinearMap.toSpanSingleton D _ x) ≫ H.map t =
      a • ModuleCat.ofHom (LinearMap.toSpanSingleton D _ x) := by
    rw [← hx, Category.assoc, ← H.map_comp, hg, H.map_smul, Linear.comp_smul]
  simpa using congrArg (fun f => f.hom (1 : D)) h'

end DerivedCategory

end
