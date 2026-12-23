/-
The trivial component of an extension is the regular bimodule category.
-/
import Canon.TensorCat.BimoduleFunctor
import Canon.TensorCat.GradedExtension

/-!
# The trivial component of an extension as a bimodule category

The bimodule category of an extension `D` of `C` is all of `D`, each component being stable
under both actions. On the trivial component it is the regular bimodule category of `C`.

* `TensorCat.GradedExtension.inclBimoduleFunctor`: the inclusion of `C` is a bimodule functor
  from the regular bimodule category.
* `TensorCat.GradedExtension.exists_regular_bimoduleFunctor`: it is fully faithful and its
  essential image is the trivial component.
-/

universe w t

noncomputable section

namespace TensorCat.GradedExtension

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G)

section MonoidalFunctor

variable {A B : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  (F : A ⥤ B) [F.Monoidal]

theorem μ_assoc_left (c c' m : A) :
    μ F (c ⊗ c') m ≫ F.map (α_ c c' m).hom =
      (δ F c c' ▷ F.obj m ≫ (α_ _ _ _).hom) ≫ F.obj c ◁ μ F c' m ≫ μ F c (c' ⊗ m) := by
  rw [Category.assoc, ← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc,
    Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]

theorem μ_assoc_right (m c c' : A) :
    μ F m (c ⊗ c') ≫ F.map (α_ m c c').inv =
      (F.obj m ◁ δ F c c' ≫ (α_ _ _ _).inv) ≫ μ F m c ▷ F.obj c' ≫ μ F (m ⊗ c) c' := by
  rw [Category.assoc, ← Functor.LaxMonoidal.associativity_inv, ← whiskerLeft_comp_assoc,
    Functor.Monoidal.δ_μ, whiskerLeft_id, Category.id_comp]

theorem unit_left (m : A) :
    η F ▷ F.obj m ≫ (λ_ (F.obj m)).hom = μ F (𝟙_ A) m ≫ F.map (λ_ m).hom := by
  simp

theorem unit_right (m : A) :
    F.obj m ◁ η F ≫ (ρ_ (F.obj m)).hom = μ F m (𝟙_ A) ≫ F.map (ρ_ m).hom := by
  simp

theorem δ_assoc_right (m c c' : A) :
    δ F m (c ⊗ c') ≫ F.obj m ◁ δ F c c' ≫ (α_ _ _ _).inv =
      F.map (α_ m c c').inv ≫ δ F (m ⊗ c) c' ≫ δ F m c ▷ F.obj c' := by
  rw [← cancel_epi (F.map (α_ m c c').hom), ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
    Category.id_comp, ← Functor.OplaxMonoidal.associativity_assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem unit_left_inv (m : A) :
    F.map (λ_ m).inv ≫ δ F (𝟙_ A) m ≫ η F ▷ F.obj m ≫ (λ_ (F.obj m)).hom = 𝟙 _ := by
  simp

theorem unit_right_inv (m : A) :
    F.map (ρ_ m).inv ≫ δ F m (𝟙_ A) ≫ F.obj m ◁ η F ≫ (ρ_ (F.obj m)).hom = 𝟙 _ := by
  simp

end MonoidalFunctor

/-- The inclusion of `C` commutes with the left actions by the tensorator. -/
@[instance_reducible]
def regularLeftLinear :
    letI := E.leftAction
    E.incl.LeftLinear C.carrier :=
  letI := E.leftAction
  { μₗ := fun c m => μ E.incl c m
    δₗ := fun c m => δ E.incl c m
    μₗ_naturality_left := fun f m => μ_natural_left E.incl f m
    μₗ_naturality_right := fun c _ _ f => μ_natural_right E.incl c f
    μₗ_associativity := fun c c' m => μ_assoc_left E.incl c c' m
    μₗ_unitality := fun m => unit_left E.incl m
    δₗ_naturality_left := fun f m => (δ_natural_left E.incl f m).symm
    δₗ_naturality_right := fun c _ _ f => (δ_natural_right E.incl c f).symm
    δₗ_associativity := fun c c' m => Functor.OplaxMonoidal.associativity E.incl c c' m
    δₗ_unitality_inv := fun m => by
      rw [← cancel_mono (MonoidalLeftActionStruct.actionUnitIso
        (C := C.carrier) (E.incl.obj m)).hom, Iso.inv_hom_id]
      exact (unit_left_inv E.incl m).symm.trans (Category.assoc _ _ _).symm
    μₗ_comp_δₗ := fun c m => Functor.Monoidal.μ_δ E.incl c m
    δₗ_comp_μₗ := fun c m => Functor.Monoidal.δ_μ E.incl c m }

/-- The inclusion of `C` commutes with the right actions by the tensorator. -/
@[instance_reducible]
def regularRightLinear :
    letI := E.rightAction
    E.incl.RightLinear C.carrier :=
  letI := E.rightAction
  { μᵣ := fun m c => μ E.incl m c
    δᵣ := fun m c => δ E.incl m c
    μᵣ_naturality_right := fun m _ _ f => μ_natural_right E.incl m f
    μᵣ_naturality_left := fun f c => μ_natural_left E.incl f c
    μᵣ_associativity := fun m c c' => μ_assoc_right E.incl m c c'
    μᵣ_unitality := fun m => unit_right E.incl m
    δᵣ_naturality_right := fun m _ _ f => (δ_natural_right E.incl m f).symm
    δᵣ_naturality_left := fun f c => (δ_natural_left E.incl f c).symm
    δᵣ_associativity := fun m c c' => δ_assoc_right E.incl m c c'
    δᵣ_unitality_inv := fun m => by
      rw [← cancel_mono (MonoidalRightActionStruct.actionUnitIso
        (C := C.carrier) (E.incl.obj m)).hom, Iso.inv_hom_id]
      exact (unit_right_inv E.incl m).symm.trans (Category.assoc _ _ _).symm
    μᵣ_comp_δᵣ := fun m c => Functor.Monoidal.μ_δ E.incl m c
    δᵣ_comp_μᵣ := fun m c => Functor.Monoidal.δ_μ E.incl m c }

/-- The inclusion of `C` as a bimodule functor from the regular bimodule category. -/
def inclBimoduleFunctor :
    BimoduleFunctor k C.carrier C.carrier (FinBimodCat.regular C).carrier E.toBimod.carrier :=
  letI := E.leftAction
  letI := E.rightAction
  letI := E.bimoduleCategory
  { toFunctor := E.incl
    leftLinear := E.regularLeftLinear
    rightLinear := E.regularRightLinear
    isRightExactLinear := E.incl_isRightExactLinear
    middle := fun c m d => (Functor.OplaxMonoidal.associativity E.incl c m d).symm }

/-- **The trivial component is the regular bimodule category**: a bimodule functor from `C`,
fully faithful, whose essential image is the component of degree one. -/
theorem exists_regular_bimoduleFunctor :
    ∃ F : BimoduleFunctor k C.carrier C.carrier (FinBimodCat.regular C).carrier E.toBimod.carrier,
      F.toFunctor.Full ∧ F.toFunctor.Faithful ∧
        ∀ x : E.total.carrier,
          F.toFunctor.essImage x ↔ E.grading.component 1 x := by
  have := E.ι_isEquivalence
  have := E.grading.isClosedUnderIsomorphisms 1
  refine ⟨E.inclBimoduleFunctor, inferInstanceAs E.incl.Full, inferInstanceAs E.incl.Faithful,
    fun x => ⟨fun ⟨c, ⟨e⟩⟩ => (E.grading.component 1).prop_of_iso e (E.ι.obj c).property,
      fun hx => ⟨E.ι.objPreimage ⟨x, hx⟩,
        ⟨(E.grading.component 1).ι.mapIso (E.ι.objObjPreimageIso ⟨x, hx⟩)⟩⟩⟩⟩

end TensorCat.GradedExtension
