import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Global sections of sheaves of modules

The global sections of a sheaf of modules are the compatible families of sections. A continuous
functor of sites has an inverse image of global sections.

## Main definition

* `WebsterWilliamson.globalPullback G`: the inverse image of global sections.

## Main result

* `WebsterWilliamson.existsUnique_ΓRes_eq`: global sections are compatible families of sections.
-/

open CategoryTheory Limits Opposite

noncomputable section

universe v v' u u'

namespace WebsterWilliamson

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]
  [HasWeakSheafify J (ModuleCat.{0} R)] [HasGlobalSectionsFunctor J (ModuleCat.{0} R)]

/-- A compatible family of sections comes from exactly one global section. -/
theorem existsUnique_ΓRes_eq (V : Sheaf J (ModuleCat.{0} R)) (s : ∀ p, V.obj.obj p)
    (hs : ∀ ⦃p q⦄ (f : p ⟶ q), V.obj.map f (s p) = s q) :
    ∃! x : (Sheaf.Γ J (ModuleCat.{0} R)).obj V, ∀ p, V.ΓRes p x = s p := by
  let c : Cone V.obj := ⟨.of R R,
    { app p := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (s p))
      naturality p q f := by
        ext
        simp [hs f] }⟩
  refine ⟨V.isLimitConeΓ.lift c (1 : R), fun p ↦ ?_, fun y hy ↦ ?_⟩
  · refine (ConcreteCategory.congr_hom (V.isLimitConeΓ.fac c p) (1 : R)).trans ?_
    simp [c]
  · have h := V.isLimitConeΓ.uniq c (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)) fun p ↦
      ModuleCat.hom_ext (LinearMap.ext_ring ((congrArg (V.ΓRes p) (one_smul R y)).trans
        ((hy p).trans (one_smul R (s p)).symm)))
    exact (one_smul R y).symm.trans (ConcreteCategory.congr_hom h (1 : R))

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  [HasWeakSheafify K (ModuleCat.{0} R)] [HasGlobalSectionsFunctor K (ModuleCat.{0} R)] (G : D ⥤ C)
  [G.IsContinuous K J]

/-- The inverse image of global sections under a continuous functor of sites. -/
def globalPullback : Sheaf.Γ J (ModuleCat.{0} R) ⟶
    G.sheafPushforwardContinuous (ModuleCat.{0} R) K J ⋙ Sheaf.Γ K (ModuleCat.{0} R) where
  app V := Sheaf.ΓHomEquiv (F := (G.sheafPushforwardContinuous (ModuleCat.{0} R) K J).obj V)
    (Functor.whiskerLeft G.op V.coneΓ.π)
  naturality V W f := by
    refine (Sheaf.ΓHomEquiv_naturality_left _ _).symm.trans
      (Eq.trans (congrArg _ ?_) (Sheaf.ΓHomEquiv_naturality_right _ _))
    ext p : 2
    exact Sheaf.ΓRes_naturality f (op (G.obj p.unop))

/-- The sections of the inverse image of a global section. -/
theorem globalPullback_app_comp_ΓRes (V : Sheaf J (ModuleCat.{0} R)) (p : Dᵒᵖ) :
    (globalPullback (K := K) G).app V ≫ Sheaf.ΓRes _ p = V.ΓRes (G.op.obj p) :=
  (Sheaf.isLimitConeΓ ((G.sheafPushforwardContinuous (ModuleCat.{0} R) K J).obj V)).fac
    ⟨_, Functor.whiskerLeft G.op V.coneΓ.π⟩ p

end WebsterWilliamson
