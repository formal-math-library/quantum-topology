import Canon.Lemmas.Links3.Proofs.TensorCat.FusionSubcategory
import Canon.Lemmas.Links3.Proofs.TensorCat.Rank
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Other.Proofs.Lemmas.Category.Fusion.SubcategoryFPDim
import Canon.Published3.FusionCategory.OfSimples

/-!
# The subcategory with given simple objects

A set of classes of simple objects of a fusion category gives the full subcategory of the objects
with all simple constituents in these classes.  The proofs describe the constituents of an object by
the morphisms from simple objects to it, and the official notion by the subquotients of the object.

## Main results

* `constituentsIn_eq`: the two full subcategories are equal.
* `ofClasses_eq`: the two fusion subcategories are equal.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Published3.Links.SubcategoryOfClasses

open CategoryRank FusionSubcategory

section Classes

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]

/-- The class of a simple object belongs to the official set if and only if it belongs to the
proofs' set. -/
theorem mk_mem_image_iff (P : Set (Canon.SimpleClass C)) (Z : C) [Simple Z] :
    TensorCat.SimpleClass.mk Z ∈ simpleClassEquiv C '' P ↔ Canon.SimpleClass.mk Z ∈ P := by
  rw [← simpleClassEquiv_mk, (simpleClassEquiv C).injective.mem_set_image]

/-- The two representatives of a class of simple objects are isomorphic. -/
theorem nonempty_out_iso_rep (s : Canon.SimpleClass C) :
    Nonempty ((simpleClassEquiv C s).out ≅ s.rep) := by
  refine Quotient.exact (s := TensorCat.simpleSetoid C) ((Quotient.out_eq _).trans ?_)
  conv_lhs => rw [← Canon.SimpleClass.mk_rep s]
  rfl

end Classes

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [TensorCat.IsFusion k C] (P : Set (Canon.SimpleClass C))

include k in
/-- **The objects with all constituents in given classes are the same.** -/
theorem constituentsIn_eq :
    Canon.constituentsIn P = simpleSubquotientsIn (simpleClassEquiv C '' P) := by
  ext X
  rw [simpleSubquotientsIn_iff k]
  constructor
  · intro h Z _ f hf
    rw [mk_mem_image_iff]
    by_contra hZ
    obtain ⟨e⟩ := Canon.SimpleClass.mk_eq_mk_iff.1
      (Canon.SimpleClass.mk_rep (Canon.SimpleClass.mk Z))
    refine hf ?_
    rw [← cancel_epi e.hom, h _ hZ (e.hom ≫ f), Limits.comp_zero]
  · intro h s hs f
    by_contra hf
    refine hs ?_
    have := (mk_mem_image_iff P s.rep).1 (h s.rep f hf)
    rwa [Canon.SimpleClass.mk_rep] at this

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [Canon.IsFusionCategory k C]

/-- **The fusion subcategory spanned by a set of classes is the official one.** -/
theorem ofClasses_eq (hone : Canon.constituentsIn P (𝟙_ C))
    (hmul : ∀ s ∈ P, ∀ t ∈ P, ∀ u, Canon.multiplicity k (s.rep ⊗ t.rep) u ≠ 0 → u ∈ P)
    (hdual : ∀ s ∈ P, Canon.GrothendieckRing.dualClass k s ∈ P) :
    ∃ h₁ h₂, Canon.TensorSubcategory.ofClasses k P hone hmul hdual =
      fusionSubcategoryEquiv k
        (fusionSubcategoryOfSimples k (S := simpleClassEquiv C '' P) h₁ h₂) := by
  refine ⟨?_, ?_, ?_⟩
  · have := TensorCat.IsFusion.simple_unit k C
    exact (mk_mem_image_iff P (𝟙_ C)).2 ((Canon.constituentsIn_simple_iff k P (𝟙_ C)).1 hone)
  · rintro _ _ c ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h
    obtain ⟨c, rfl⟩ := (simpleClassEquiv C).surjective c
    obtain ⟨ea⟩ := nonempty_out_iso_rep a
    obtain ⟨eb⟩ := nonempty_out_iso_rep b
    obtain ⟨ec⟩ := nonempty_out_iso_rep c
    refine Set.mem_image_of_mem _ (hmul a ha b hb c ?_)
    rw [Canon.multiplicity_eq_finrank_hom]
    rwa [TensorCat.fusionCoeff_congr k ea eb ec] at h
  · have h : ∀ S T : Canon.TensorSubcategory C, S.prop = T.prop → S = T := by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl
      rfl
    exact h _ _ (constituentsIn_eq k P)

end Published3.Links.SubcategoryOfClasses
