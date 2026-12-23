import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemAbelian
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Limits and colimits of Weil systems

The kernels and cokernels of maps of Weil systems are those of the maps of sheaves.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

instance (m : ℕ) : (charts S F m).IsCocontinuous (lisseEtaleTopology S F) (etaleTopology S F) where
  cover_lift {p T} hT P := by
    obtain ⟨q, f, hf, hf', hP⟩ := hT P
    have : IsIso (q.toScheme (i := m) 0 f.level_le) := Chart.isIso_toScheme 0 hf'.level_eq
    have h : chartMap (Chart.ofScheme (i := m) f hf'.power_eq) le_rfl =
        inv (q.toScheme (i := m) 0 f.level_le) ≫ f :=
      (IsIso.eq_inv_comp _).2 (Chart.toScheme_comp (i := m) f hf'.power_eq)
    have h' : T (chartMap (Chart.ofScheme (i := m) f hf'.power_eq) le_rfl) := by
      rw [h]
      exact T.downward_closed hf _
    exact ⟨q.scheme 0, Chart.ofScheme (i := m) f hf'.power_eq, h', hf'.etale, hP⟩

/-- The projective system of sheaves of a Weil system. -/
def forgetSystem : WeilSystem S F R ⥤ ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  ObjectProperty.ι _ ⋙ Endofunctor.Algebra.forget _

instance : (forgetSystem S F R).Additive where
  map_add := rfl

/-- The members of a system, as sheaves on the charts of one level. -/
def toSystemEvaluation (m : ℕᵒᵖ) :
    (toSystem S F R ⋙ forgetSystem S F R) ⋙ (evaluation _ _).obj m ≅
      (charts S F m.unop).sheafPushforwardContinuous _ _ _ :=
  Iso.refl _

instance (m : ℕ) (G : (LisseEtale S F)ᵒᵖ ⥤ ModuleCat.{0} R) :
    (charts S F m).op.HasPointwiseRightKanExtension G := fun X ↦
  have : HasLimitsOfShape (StructuredArrow X (charts S F m).op) (ModuleCat.{0} R) :=
    hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  inferInstance

instance (m : ℕ) (G : (LisseEtale S F)ᵒᵖ ⥤ ModuleCat.{0} R) :
    (charts S F m).op.HasPointwiseLeftKanExtension G := fun X ↦
  have : HasColimitsOfShape (CostructuredArrow (charts S F m).op X) (ModuleCat.{0} R) :=
    hasColimitsOfShape_of_essentiallySmall.{0, 0} _ _
  inferInstance

instance (m : ℕ) : ((charts S F m).sheafPushforwardContinuous (ModuleCat.{0} R)
    (lisseEtaleTopology S F) (etaleTopology S F)).IsRightAdjoint :=
  ((charts S F m).sheafAdjunctionContinuous _ _ _).isRightAdjoint

instance (m : ℕ) : ((charts S F m).sheafPushforwardContinuous (ModuleCat.{0} R)
    (lisseEtaleTopology S F) (etaleTopology S F)).IsLeftAdjoint :=
  ((charts S F m).sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint

instance : PreservesFiniteLimits (forgetSystem S F R) where
  preservesFiniteLimits J _ _ :=
    have : PreservesLimitsOfShape J (toSystem S F R ⋙ forgetSystem S F R) :=
      preservesLimitsOfShape_of_evaluation _ _ fun m ↦
        preservesLimitsOfShape_of_natIso (toSystemEvaluation S F R m).symm
    preservesLimitsOfShape_of_natIso
      (F := (toSystem S F R).inv ⋙ toSystem S F R ⋙ forgetSystem S F R)
      ((toSystem S F R).asEquivalence.invFunIdAssoc _)

instance : PreservesFiniteColimits (forgetSystem S F R) where
  preservesFiniteColimits J _ _ :=
    have : PreservesColimitsOfShape J (toSystem S F R ⋙ forgetSystem S F R) :=
      preservesColimitsOfShape_of_evaluation _ _ fun m ↦
        preservesColimitsOfShape_of_natIso (toSystemEvaluation S F R m).symm
    preservesColimitsOfShape_of_natIso
      (F := (toSystem S F R).inv ⋙ toSystem S F R ⋙ forgetSystem S F R)
      ((toSystem S F R).asEquivalence.invFunIdAssoc _)

end WebsterWilliamson
