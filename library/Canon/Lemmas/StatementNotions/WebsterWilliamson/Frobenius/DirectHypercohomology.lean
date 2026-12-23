import Canon.Lemmas.ClassicalLanglands.RightDerivedComposition
import Canon.Lemmas.MicrolocalSheaf.Derived.BaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Hypercohomology

/-!
# The hypercohomology of a direct image

The hypercohomology of the derived direct image of a complex of sheaves with Frobenius maps is that
of the complex, with the same operator.

## Main definition

* `WebsterWilliamson.FrobeniusSheaf.hypercohomologyDirectImageIso`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X Y : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y}

variable (ψ) in
/-- The sheaves with a Frobenius map whose underlying sheaves are injective compute
hypercohomology. -/
theorem isAcyclicClass_globalSections :
    (globalSections ψ).IsAcyclicClass fun F ↦ Injective F.V := by
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) ψ)
  have := preservesInjectiveObjects_forget ψ
  have hs {S : ShortComplex (FrobeniusSheaf ψ)} (hS : S.ShortExact) (h : Injective S.X₁.V) :
      Nonempty (S.map U).Splitting :=
    have : Injective (S.map U).X₁ := h
    ⟨(hS.map_of_exact U).splittingOfInjective⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts U
  exact {
    of_isZero := fun h ↦ (U.map_isZero h).injective
    of_injective := fun F _ ↦ U.injective_obj_of_injective ‹_›
    of_iso := fun e h ↦ Injective.of_iso (U.mapIso e) h
    biprod := fun {F G} h h' ↦
      have : Injective (U.obj F) := h
      have : Injective (U.obj G) := h'
      Injective.of_iso (U.mapBiprod F G).symm inferInstance
    epi_map := fun {S} hS h ↦ (hs hS h).elim fun s ↦
      (Endofunctor.Coalgebra.forget _).epi_of_epi_map
        (s.splitEpi_g.map (ClassicalLanglands.globalSections ℂ Y)).epi
    of_shortExact := fun {S} hS h h' ↦ (hs hS h).elim fun s ↦
      have : Injective (S.map U).X₂ := h'
      (Retract.mk s.s (S.map U).g s.s_g).injective }

/-- The global sections of a direct image, with their operator. -/
def directImageGlobalSectionsIso (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) :
    directImage f h ⋙ globalSections ψ ≅ globalSections φ :=
  NatIso.ofComponents fun F ↦ Endofunctor.Coalgebra.isoMk (Iso.refl _) (by
    have h₁ : (ClassicalLanglands.globalSections ℂ Y).map
        ((eqToHom (congrArg (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)) h)).app F.V) = 𝟙 _ := by
      rw [eqToHom_app, eqToHom_map]
      rfl
    have h₂ : ((globalSections ψ).obj ((directImage f h).obj F)).str =
        (ClassicalLanglands.globalSections ℂ X).map F.str := by
      refine (Category.comp_id _).trans ((Functor.map_comp _ _ _).trans ?_)
      exact (congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)
    refine (Category.comp_id _).trans (h₂.trans ?_)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The hypercohomology of a derived direct image, with its operator. -/
def hypercohomologyDirectImageIso (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) (r : ℤ) :
    (directImage f h).rightDerivedFunctorPlus ⋙ hypercohomology ψ r ≅ hypercohomology φ r :=
  have := preservesInjectiveObjects_forget φ
  have := Functor.isIso_rightDerivedPlusCompHom (directImageGlobalSectionsIso f h)
    (isAcyclicClass_globalSections ψ) fun F _ ↦
      injective_pushforward f _ ((Endofunctor.Coalgebra.forget _).injective_obj_of_injective ‹_›)
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (asIso (Functor.rightDerivedPlusCompHom (directImageGlobalSectionsIso f h))).symm _

end WebsterWilliamson.FrobeniusSheaf
