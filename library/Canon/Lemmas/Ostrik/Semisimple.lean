/-
An exact module category over a fusion category is semisimple.
-/
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.SemisimpleAbelian.Indecomposable

/-!
# Exact module categories over fusion categories are semisimple

The unit object of a fusion category `C` is projective, so that in an exact module category
`M` over `C` every object `𝟙_ C ⊙ₗ n ≅ n` is projective. In an abelian category all of whose
objects are projective every morphism `f` is regular (`f ≫ g ≫ f = f` for some `g`), and a
linear category with split idempotents, regular morphisms and finite-dimensional spaces of
endomorphisms is semisimple.

* `TensorCat.Ostrik.projective_of_isExactModuleCategory`: every object of `M` is projective.
* `TensorCat.Ostrik.isSemisimple_of_isExactModuleCategory`: `M` is semisimple.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat.Ostrik

/-- In an abelian category all of whose objects are projective every morphism is regular. -/
theorem exists_regular_of_projective {A : Type u₂} [Category.{v₂} A] [Abelian A]
    (hproj : ∀ n : A, Projective n) {X Y : A}
    (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  have _ := hproj
  -- a section of the epimorphism onto the image
  let s : Abelian.image f ⟶ X := Projective.factorThru (𝟙 _) (Abelian.factorThruImage f)
  have hs : s ≫ Abelian.factorThruImage f = 𝟙 _ := Projective.factorThru_comp _ _
  -- a retraction of the inclusion of the image
  let t : cokernel (Abelian.image.ι f) ⟶ Y :=
    Projective.factorThru (𝟙 _) (cokernel.π (Abelian.image.ι f))
  have ht : t ≫ cokernel.π (Abelian.image.ι f) = 𝟙 _ := Projective.factorThru_comp _ _
  let r : Y ⟶ Abelian.image f :=
    Abelian.monoLift (Abelian.image.ι f) (𝟙 Y - cokernel.π (Abelian.image.ι f) ≫ t) (by
      rw [Preadditive.sub_comp, Category.assoc, ht, Category.id_comp, Category.comp_id, sub_self])
  have hr : r ≫ Abelian.image.ι f = 𝟙 Y - cokernel.π (Abelian.image.ι f) ≫ t :=
    Abelian.monoLift_comp _ _ _
  have hr' : Abelian.image.ι f ≫ r = 𝟙 _ := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, hr, Preadditive.comp_sub,
      Category.comp_id, cokernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]
  refine ⟨r ≫ s, ?_⟩
  have hf : Abelian.factorThruImage f ≫ Abelian.image.ι f = f := Abelian.image.fac f
  calc f ≫ (r ≫ s) ≫ f
      = Abelian.factorThruImage f ≫ (Abelian.image.ι f ≫ r) ≫
          (s ≫ Abelian.factorThruImage f) ≫ Abelian.image.ι f := by
        simp only [Category.assoc, hf, reassoc_of% hf]
    _ = f := by rw [hr', hs, Category.id_comp, Category.id_comp, hf]

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [IsExactModuleCategory k C M]

include k C in
/-- Every object of an exact module category over a fusion category is projective. -/
theorem projective_of_isExactModuleCategory (n : M) : Projective n :=
  Projective.of_iso (λₗ[C] n)
    (IsExactModuleCategory.projective_actionObj (k := k) (𝟙_ C) n
      (projective_of_isSemisimple_of_isLocallyFinite k (𝟙_ C)))

include k C in
/-- An exact module category over a fusion category is semisimple. -/
theorem isSemisimple_of_isExactModuleCategory : IsSemisimple M := by
  have hproj : ∀ n : M, Projective n := projective_of_isExactModuleCategory k C M
  have hfin : ∀ X : M, Module.Finite k (X ⟶ X) := fun X =>
    IsLocallyFinite.finite_hom (k := k) X X
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  exact SemisimpleAbelian.isSemisimple_of_regular k
    (fun f => exists_regular_of_projective hproj f) hfin

end TensorCat.Ostrik
