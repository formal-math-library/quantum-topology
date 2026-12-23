import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.ExtendedRestriction
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# The restriction to an object of a site, extended by zero, is exact

The restriction of sheaves of modules to an object of a site, extended by zero, preserves finite
limits and finite colimits.
-/

open CategoryTheory MonoidalCategory Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]

theorem preservesFiniteLimits_tensorLeft (P : Cᵒᵖ ⥤ ModuleCat.{0} R)
    [∀ Y, Module.Flat R (P.obj Y)] : PreservesFiniteLimits (tensorLeft P) :=
  preservesFiniteLimits_of_evaluation _ fun Y ↦
    inferInstanceAs (PreservesFiniteLimits ((evaluation _ _).obj Y ⋙ tensorLeft (P.obj Y)))

instance isLocallySurjective_whiskerLeft (P : Cᵒᵖ ⥤ ModuleCat.{0} R) {F G : Cᵒᵖ ⥤ ModuleCat.{0} R}
    (f : F ⟶ G) [Presheaf.IsLocallySurjective J f] : Presheaf.IsLocallySurjective J (P ◁ f) where
  imageSieve_mem {Y} s := by
    induction s using TensorProduct.induction_on with
    | zero =>
      exact J.superset_covering (S := ⊤) (fun Z g _ ↦ ⟨0, (map_zero _).trans (map_zero _).symm⟩)
        (J.top_mem Y)
    | tmul a b =>
      refine J.superset_covering (S := Presheaf.imageSieve f b)
        (fun Z g ⟨t, ht⟩ ↦ ⟨P.map g.op a ⊗ₜ[R] t, ?_⟩) (Presheaf.imageSieve_mem J f b)
      exact congrArg (P.map g.op a ⊗ₜ[R] ·) ht
    | add a b ha hb =>
      refine J.superset_covering (fun Z g h ↦ ?_) (J.intersection_covering ha hb)
      obtain ⟨⟨t, ht⟩, u, hu⟩ := h
      exact ⟨t + u, (map_add _ _ _).trans ((congrArg₂ (· + ·) ht hu).trans (map_add _ _ _).symm)⟩

variable [EssentiallySmall.{0} C] (J R) (X : C)

instance : PreservesFiniteLimits ((extendedRestriction J R).obj X) := by
  have (Y : Cᵒᵖ) : Module.Flat R ((yoneda.obj X ⋙ ModuleCat.free R).obj Y) :=
    inferInstanceAs (Module.Flat R (_ →₀ R))
  have := preservesFiniteLimits_tensorLeft (yoneda.obj X ⋙ ModuleCat.free R)
  exact inferInstanceAs (PreservesFiniteLimits ((sheafToPresheaf J _ ⋙
    tensorLeft (yoneda.obj X ⋙ ModuleCat.free R)) ⋙ presheafToSheaf J _))

instance : J.WEqualsLocallyBijective (ModuleCat.{0} R) := .ofEssentiallySmall _

instance {F G : Sheaf J (ModuleCat.{0} R)} (f : F ⟶ G) [Epi f] :
    Epi (((extendedRestriction J R).obj X).map f) := by
  have : Presheaf.IsLocallySurjective J f.hom :=
    (Sheaf.isLocallySurjective_iff_epi' _ f).2 inferInstance
  exact (Sheaf.isLocallySurjective_iff_epi' _ _).1
    ((Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).2
      (isLocallySurjective_whiskerLeft (yoneda.obj X ⋙ ModuleCat.free R) f.hom))

instance : PreservesFiniteColimits ((extendedRestriction J R).obj X) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun _ hS ↦
    have := hS.epi_g
    ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 inferInstance _ hS).1,
      inferInstance⟩

end WebsterWilliamson
