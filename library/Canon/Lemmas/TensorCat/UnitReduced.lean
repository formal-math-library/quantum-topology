/-
The endomorphisms of the unit object of a rigid abelian monoidal category form a reduced
ring.
-/
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The unit object of a rigid abelian monoidal category has a reduced endomorphism ring

Let `C` be an abelian monoidal category whose tensor product is additive and right exact in
each variable and preserves monomorphisms in the first variable, as in a rigid abelian
monoidal category. An endomorphism `a` of the unit object with `a ≫ a = 0` is zero
(`eq_zero_of_comp_self_eq_zero_unit`): let `J` be the image of `a` and `K` the kernel of the
projection `π : 𝟙 ⟶ J`. Then `a` acts by zero on `K`, because `K` lies in the kernel of `a`,
and on `J`, because `a` vanishes on its own image. So `K ⊗ J → 𝟙 ⊗ J` and `𝟙 ⊗ J → J ⊗ J`
are both zero; as the second is a cokernel of the first, it is an isomorphism, so that
`𝟙 ⊗ J = 0` and `J = 0`.

Hence the endomorphism ring of the unit object of a rigid abelian monoidal category is
reduced (`isReduced_end_unit_of_rigid`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace TensorCat

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- In an abelian monoidal category whose tensor product is right exact in each variable and
preserves monomorphisms in the first variable, an endomorphism of the unit object whose
square is zero is zero. -/
theorem eq_zero_of_comp_self_eq_zero_unit
    (hl : ∀ X : C, PreservesFiniteColimits (tensorLeft X))
    (hr : ∀ X : C, PreservesFiniteColimits (tensorRight X))
    (hm : ∀ X : C, (tensorRight X).PreservesMonomorphisms)
    (a : 𝟙_ C ⟶ 𝟙_ C) (h : a ≫ a = 0) : a = 0 := by
  -- the image factorisation `a = π ≫ ι` and the kernel `κ` of `π`
  let J : C := image a
  let π : 𝟙_ C ⟶ J := factorThruImage a
  let ι : J ⟶ 𝟙_ C := image.ι a
  have hπι : π ≫ ι = a := image.fac a
  let K : C := kernel π
  let κ : K ⟶ 𝟙_ C := kernel.ι π
  have hκπ : κ ≫ π = 0 := kernel.condition π
  have hκa : κ ≫ a = 0 := by rw [← hπι, reassoc_of% hκπ, zero_comp]
  have hιπ : ι ≫ π = 0 := by
    rw [← cancel_epi π, ← cancel_mono ι, Category.assoc, Category.assoc, comp_zero, zero_comp,
      reassoc_of% hπι, hπι, h]
  -- whiskering by the unit object on the left preserves monomorphisms
  have hmono : ∀ {X : C} (f : X ⟶ 𝟙_ C) [Mono f], Mono (𝟙_ C ◁ f) := by
    intro X f _
    have : Mono (𝟙_ C ◁ f ≫ (λ_ (𝟙_ C)).hom) := by
      rw [leftUnitor_naturality]
      infer_instance
    exact mono_of_mono (𝟙_ C ◁ f) (λ_ (𝟙_ C)).hom
  -- `a` acts by zero on `K`
  have hKa : K ◁ a = 0 := by
    have : Mono (κ ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom) := by
      rw [rightUnitor_naturality]
      infer_instance
    rw [← cancel_mono (κ ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom), zero_comp, ← Category.assoc,
      whisker_exchange, Category.assoc, ← unitors_equal, leftUnitor_naturality, unitors_equal,
      ← Category.assoc, rightUnitor_naturality, Category.assoc, hκa, comp_zero]
  have hKι : K ◁ ι = 0 := by
    have := (hl K).preservesFiniteColimits
    have : Epi (K ◁ π) := (tensorLeft K).map_epi π
    rw [← cancel_epi (K ◁ π), comp_zero, ← MonoidalCategory.whiskerLeft_comp, hπι, hKa]
  have hκJ : κ ▷ J = 0 := by
    have := hmono ι
    rw [← cancel_mono (𝟙_ C ◁ ι), zero_comp, ← whisker_exchange, hKι, zero_comp]
  -- `a` acts by zero on `J`
  have haJ : a ▷ J = 0 := by
    have := hmono ι
    have : Mono (𝟙_ C ◁ ι ≫ (ρ_ (𝟙_ C)).hom) := mono_comp _ _
    rw [← cancel_mono (𝟙_ C ◁ ι ≫ (ρ_ (𝟙_ C)).hom), zero_comp, ← Category.assoc,
      ← whisker_exchange, Category.assoc, rightUnitor_naturality, ← unitors_equal,
      ← Category.assoc, leftUnitor_naturality, Category.assoc, ← hπι, reassoc_of% hιπ,
      zero_comp, comp_zero]
  have hπJ : π ▷ J = 0 := by
    have := hm J
    have : Mono (ι ▷ J) := (tensorRight J).map_mono ι
    rw [← cancel_mono (ι ▷ J), zero_comp, ← MonoidalCategory.comp_whiskerRight, hπι, haJ]
  -- right exactness of tensoring with `J`
  let S : ShortComplex C := ShortComplex.mk κ π hκπ
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel π)
  have := (hr J).preservesFiniteColimits
  have hS' : (S.map (tensorRight J)).Exact :=
    hS.map_of_epi_of_preservesCokernel (tensorRight J) (inferInstanceAs (Epi π)) inferInstance
  have hmonoπJ : Mono (π ▷ J) := hS'.mono_g hκJ
  have h1 : 𝟙 (𝟙_ C ⊗ J) = 0 := by
    rw [← cancel_mono (π ▷ J), Category.id_comp, zero_comp, hπJ]
  have h2 : 𝟙 J = 0 := by
    have := congrArg (fun t => (λ_ J).inv ≫ t ≫ (λ_ J).hom) h1
    simpa using this
  have hπ : π = 0 := by rw [← Category.comp_id π, h2, comp_zero]
  rw [← hπι, hπ, zero_comp]

/-- The endomorphism ring of the unit object of a rigid abelian monoidal category, with a
tensor product additive in each variable, is reduced. -/
theorem isReduced_end_unit_of_rigid_of_abelian [RigidCategory C] : IsReduced (End (𝟙_ C)) := by
  have hl : ∀ X : C, PreservesFiniteColimits (tensorLeft X) := fun X =>
    have := (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
    ⟨fun _ _ _ => inferInstance⟩
  have hr : ∀ X : C, PreservesFiniteColimits (tensorRight X) := fun X =>
    have := (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits
    ⟨fun _ _ _ => inferInstance⟩
  have hm : ∀ X : C, (tensorRight X).PreservesMonomorphisms := fun X =>
    have := (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
    preservesMonomorphisms_of_preservesLimitsOfShape (tensorRight X)
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro a ha
  exact eq_zero_of_comp_self_eq_zero_unit hl hr hm a (by rwa [pow_two] at ha)

end Abelian

/-- The endomorphism ring of the unit object of a rigid monoidal category with an additive
tensor product is reduced, when the additive structure is that of an abelian category. -/
theorem isReduced_end_unit_of_rigid {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
    (hab : ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C›) : IsReduced (End (𝟙_ C)) := by
  obtain ⟨a, rfl⟩ := hab
  exact isReduced_end_unit_of_rigid_of_abelian

end TensorCat
