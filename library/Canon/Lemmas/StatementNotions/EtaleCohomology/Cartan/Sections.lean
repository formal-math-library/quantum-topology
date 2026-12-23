/-
Extensions of sheaves by the free sheaf of an object.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Acyclic
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.RightResolution
import Mathlib.CategoryTheory.Generator.Sheaf

/-!
# Cohomology of sheaves with retractions

The extensions of a sheaf of modules by the free sheaf of an object `X` are the cohomology of the
sheaf on `X`. It vanishes in positive degrees for the sheaves with natural retractions.

## Main definitions

* `EtaleCohomology.sectionEquiv`: maps from the free sheaf of an object are sections.

## Main results

* `EtaleCohomology.ext_freeYoneda_eq_zero`: sheaves with natural retractions are acyclic.
-/

universe w

open CategoryTheory Opposite Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [Ring R]
  [HasSheafify J (ModuleCat.{0} R)] {X Y : C} {F G : Sheaf J (ModuleCat.{0} R)}

lemma freeYonedaHomEquiv_comp {M : ModuleCat.{0} R} (α : Sheaf.freeYoneda J X M ⟶ F) (f : F ⟶ G) :
    Sheaf.freeYonedaHomEquiv (α ≫ f) = Sheaf.freeYonedaHomEquiv α ≫ f.hom.app (op X) :=
  (congrArg Presheaf.freeYonedaHomEquiv
    ((sheafificationAdjunction J _).homEquiv_naturality_right α f)).trans
      (Presheaf.freeYonedaHomEquiv_comp _ _)

/-- Maps from the free sheaf of an object are sections. -/
def sectionEquiv : (Sheaf.freeYoneda J X (ModuleCat.of R R) ⟶ F) ≃+ F.obj.obj (op X) :=
  .mk' (Sheaf.freeYonedaHomEquiv.trans
    (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf R ℕ _).toEquiv)) fun α β => by
      have h (γ : Sheaf.freeYoneda J X (ModuleCat.of R R) ⟶ F) := freeYonedaHomEquiv_comp (𝟙 _) γ
      simp only [Category.id_comp] at h
      change (Sheaf.freeYonedaHomEquiv (α + β)).hom 1 =
        (Sheaf.freeYonedaHomEquiv α).hom 1 + (Sheaf.freeYonedaHomEquiv β).hom 1
      rw [h, h α, h β]
      rfl

lemma sectionEquiv_comp (α : Sheaf.freeYoneda J X (ModuleCat.of R R) ⟶ F) (f : F ⟶ G) :
    sectionEquiv (α ≫ f) = f.hom.app (op X) (sectionEquiv α) :=
  ConcreteCategory.congr_hom (freeYonedaHomEquiv_comp α f) (1 : R)

/-- The map of the free sheaves of two objects for a morphism. -/
def freeYonedaMap (f : X ⟶ Y) :
    Sheaf.freeYoneda J X (ModuleCat.of R R) ⟶ Sheaf.freeYoneda J Y (ModuleCat.of R R) :=
  sectionEquiv.symm ((Sheaf.freeYoneda J Y (ModuleCat.of R R)).obj.map f.op (sectionEquiv (𝟙 _)))

lemma sectionEquiv_freeYonedaMap_comp (f : X ⟶ Y)
    (α : Sheaf.freeYoneda J Y (ModuleCat.of R R) ⟶ F) :
    sectionEquiv (freeYonedaMap f ≫ α) = F.obj.map f.op (sectionEquiv α) := by
  rw [sectionEquiv_comp, freeYonedaMap, AddEquiv.apply_symm_apply, NatTrans.naturality_apply,
    ← sectionEquiv_comp, Category.id_comp]

/-- The map of free sheaves for a cover is an epimorphism. -/
lemma epi_freeYonedaMap {f : X ⟶ Y} (hf : Sieve.generate (Presieve.singleton f) ∈ J Y) :
    Epi (freeYonedaMap (J := J) (R := R) f) where
  left_cancellation α β h := by
    rw [← Presieve.ofArrows_pUnit.{0}] at hf
    refine sectionEquiv.injective (eq_of_map_eq _ hf fun _ => ?_)
    rw [← sectionEquiv_freeYonedaMap_comp, h, sectionEquiv_freeYonedaMap_comp]

variable [EnoughInjectives (Sheaf J (ModuleCat.{0} R))]
  [HasExt.{w} (Sheaf J (ModuleCat.{0} R))] {𝒯 : ∀ X : C, Set (CoverFunctor X)}
  (h𝒯 : EnoughCovers J R 𝒯)

include h𝒯

/-- Sheaves with natural retractions for enough covers have no higher cohomology. -/
theorem ext_freeYoneda_eq_zero (hF : HasRetractions 𝒯 F.obj) {n : ℕ}
    (x : Ext (Sheaf.freeYoneda J X (ModuleCat.of R R)) F (n + 1)) : x = 0 :=
  ext_eq_zero h𝒯 (𝟭 _) (fun g hg f => by
    obtain ⟨y, hy⟩ := hg (op X) (sectionEquiv f)
    exact ⟨sectionEquiv.symm y, sectionEquiv.injective (by
      rw [sectionEquiv_comp, AddEquiv.apply_symm_apply]
      exact hy)⟩) hF x

end StatementNotions.EtaleCohomology
