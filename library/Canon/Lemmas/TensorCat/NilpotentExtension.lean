/-
Extension steps of cyclically nilpotent categories: the universe of the group, and its finiteness
for fusion categories.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.GradingTransport
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Canon.Lemmas.TensorCat.TensorFactorScalar
import Canon.TensorCat.Nilpotent
import Mathlib.Algebra.Group.Shrink
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Extension steps of cyclically nilpotent categories

The extension steps of `TensorCat.IsCyclicallyNilpotent` take the group in the universe of the
objects of the category. This loses nothing:

* `TensorCat.Grading.relabel`: a grading relabelled along an isomorphism of groups;
* `TensorCat.Grading.small_of_isFaithful`: a group that grades a category faithfully is no
  larger than the type of objects, since non-zero objects of different degrees are different;
* `TensorCat.IsCyclicallyNilpotent.of_grading`: an extension step by a cyclic group in any
  universe.

For fusion categories the groups are finite, and the previous category is a fusion category:

* `TensorCat.HasFiniteOrthogonalFamilies C`: every family of non-zero objects of `C` without
  non-zero morphisms between different members is finite. This passes to the source of a fully
  faithful additive functor (`TensorCat.HasFiniteOrthogonalFamilies.of_fullyFaithful`), so from
  a category to the previous category of an extension step, and it holds in a fusion category
  (`TensorCat.hasFiniteOrthogonalFamilies_of_isFusion`);
* `TensorCat.Grading.finite_of_hasFiniteOrthogonalFamilies`,
  `TensorCat.Grading.finite_of_isFusion`: a group that grades such a category faithfully, in
  particular a fusion category, is finite, because non-zero objects of different degrees form
  such a family;
* `TensorCat.Grading.isFusion_of_isTensorEquivalent_component_one`: over an algebraically
  closed field, a category tensor equivalent to the component of degree `1` of a grading of
  a fusion category is a fusion category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe x y w v u

namespace Grading

section Relabel

variable {G : Type x} [Group G] {Z : Type y} [Group Z]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A grading relabelled along an isomorphism of groups `e : G ≃* Z`: the objects of degree
`z` are those of degree `e.symm z` for the original grading. -/
def relabel (γ : Grading G C) (e : G ≃* Z) : Grading Z C :=
  haveI := γ.monoidalPreadditive
  ofTensorAdditive
    (component := fun z => γ.component (e.symm z))
    (tensor_mem := fun hX hY => by
      have h := γ.tensor_mem hX hY
      rwa [← map_mul] at h)
    (eq_zero_of_ne := fun hne => γ.eq_zero_of_ne (e.symm.injective.ne hne))
    (exists_decomposition := fun X => by
      obtain ⟨n, g, Y, b, hY, hb, hX⟩ := γ.exists_decomposition X
      refine ⟨n, fun i => e (g i), Y, b, fun i => ?_, hb, hX⟩
      change γ.component (e.symm (e (g i))) (Y i)
      rw [MulEquiv.symm_apply_apply]
      exact hY i)
    (biproduct_mem := fun z => γ.biproduct_mem (e.symm z))

/-- The relabelled grading has the same component of degree `1`. -/
theorem relabel_component_one (γ : Grading G C) (e : G ≃* Z) :
    (γ.relabel e).component 1 = γ.component 1 := by
  change γ.component (e.symm 1) = γ.component 1
  rw [map_one]

/-- The relabelled grading is faithful when the original one is. -/
theorem relabel_isFaithful (γ : Grading G C) (e : G ≃* Z) (hγ : γ.IsFaithful) :
    (γ.relabel e).IsFaithful :=
  fun z => hγ (e.symm z)

/-- A group that grades a category faithfully is no larger than the type of objects: a choice
of a non-zero object of each degree is injective. -/
theorem small_of_isFaithful (γ : Grading G C) (hγ : γ.IsFaithful) : Small.{u} G := by
  choose X hX hX0 using hγ
  refine small_of_injective (f := X) fun g g' h => ?_
  exact γ.eq_of_mem_of_mem (hX0 g) (hX g) (h ▸ hX g')

end Relabel

end Grading

section Orthogonal

/-- Every family of non-zero objects of the category without non-zero morphisms between
different members is finite. -/
def HasFiniteOrthogonalFamilies (C : Type u) [Category.{v} C] [Preadditive C] : Prop :=
  ∀ (ι : Type u) (X : ι → C), (∀ i, ¬ IsZero (X i)) →
    (∀ i j, i ≠ j → ∀ f : X i ⟶ X j, f = 0) → Finite ι

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u} [Category.{v} D] [Preadditive D]

/-- The finiteness of orthogonal families passes to the source of a fully faithful additive
functor: the images of an orthogonal family of non-zero objects form one. -/
theorem HasFiniteOrthogonalFamilies.of_fullyFaithful (h : HasFiniteOrthogonalFamilies C)
    (F : D ⥤ C) [F.Full] [F.Faithful] [F.Additive] : HasFiniteOrthogonalFamilies D := by
  intro ι X hX hXX
  refine h ι (fun i => F.obj (X i)) (fun i h0 => hX i ?_) (fun i j hij f => ?_)
  · rw [IsZero.iff_id_eq_zero] at h0 ⊢
    apply F.map_injective
    rw [F.map_id, h0, F.map_zero]
  · rw [← F.map_preimage f, hXX i j hij (F.preimage f), F.map_zero]

/-- A group that grades faithfully a category whose orthogonal families are finite is finite:
non-zero objects of different degrees form an orthogonal family. -/
theorem Grading.finite_of_hasFiniteOrthogonalFamilies {G : Type x} [Group G]
    [MonoidalCategory C] (γ : Grading G C) (hγ : γ.IsFaithful)
    (hC : HasFiniteOrthogonalFamilies C) : Finite G := by
  have := γ.small_of_isFaithful hγ
  choose X hX hX0 using hγ
  have hfin : Finite (Shrink.{u} G) :=
    hC (Shrink.{u} G) (fun z => X ((equivShrink G).symm z)) (fun z => hX0 _)
      (fun z z' hzz' f =>
        γ.eq_zero_of_ne ((equivShrink G).symm.injective.ne hzz') (hX _) (hX _) f)
  exact Finite.of_equiv _ (equivShrink G).symm

end Orthogonal

section Fusion

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

include k in
/-- In a fusion category every family of non-zero objects without non-zero morphisms between
different members is finite: each member receives a non-zero morphism from a simple object,
which has a retraction, so that different members receive morphisms from non-isomorphic simple
objects, and there are finitely many simple objects up to isomorphism. -/
theorem hasFiniteOrthogonalFamilies_of_isFusion : HasFiniteOrthogonalFamilies C := by
  intro ι X hX hXX
  have : HasKernels C := IsLocallyFinite.hasKernels k C
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have key : ∀ i : ι, ∃ (a : SimpleClass C) (f : a.out ⟶ X i), f ≠ 0 := by
    intro i
    obtain ⟨a, ha⟩ := exists_finrank_out_ne_zero k (hX i)
    by_contra hne
    have : Subsingleton (a.out ⟶ X i) :=
      ⟨fun f f' => (not_not.1 fun h => hne ⟨a, f, h⟩).trans
        (not_not.1 fun h => hne ⟨a, f', h⟩).symm⟩
    exact ha Module.finrank_zero_of_subsingleton
  choose a f hf using key
  refine Finite.of_injective a fun i j hij => ?_
  by_contra hne
  obtain ⟨r, hr⟩ :=
    IsSemisimpleObject.exists_retraction (exists_bicone_simple k (X i)) (hf i)
  have hzero : ∀ g : (a i).out ⟶ X j, g = 0 := fun g => by
    calc g = f i ≫ r ≫ g := by rw [← Category.assoc, hr, Category.id_comp]
      _ = 0 := by rw [hXX i j hne (r ≫ g), comp_zero]
  exact hf j ((hij ▸ hzero) (f j))

namespace Grading

variable {G : Type x} [Group G]

include k in
/-- A group that grades a fusion category faithfully is finite: non-zero objects of different
degrees have no non-zero morphisms between them, and such families are finite in a fusion
category. -/
theorem finite_of_isFusion (γ : Grading G C) (hγ : γ.IsFaithful) : Finite G :=
  γ.finite_of_hasFiniteOrthogonalFamilies hγ (hasFiniteOrthogonalFamilies_of_isFusion k)

/-- Over an algebraically closed field, a category tensor equivalent to the component of
degree `1` of a grading of a fusion category is a fusion category: the component is a fusion
subcategory. -/
theorem isFusion_of_isTensorEquivalent_component_one [IsAlgClosed k] (γ : Grading G C)
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory) : IsFusion k D :=
  haveI : IsFusion k (γ.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
  hD.symm.isFusion

end Grading

end Fusion

namespace Grading

section Linear

variable {G : Type x} [Group G] {Z : Type y} [Group Z] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Two gradings with the same component of degree `1` have tensor equivalent full
subcategories on it. -/
theorem isTensorEquivalent_component_one_of_eq (γ : Grading G C) (γ' : Grading Z C)
    (h1 : γ'.component 1 = γ.component 1) :
    IsTensorEquivalent k (γ.component 1).FullSubcategory (γ'.component 1).FullSubcategory :=
  SubcategoryLift.isTensorEquivalent (γ'.component 1) (γ.component 1).ι
    (fun X => by rw [h1]; exact X.property)
    (fun Y hY => ⟨⟨Y, by rw [← h1]; exact hY⟩, ⟨Iso.refl _⟩⟩)

end Linear

end Grading

section Extension

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- An extension step of cyclic nilpotency by a cyclic group in any universe: the grading is
relabelled along an isomorphism to a group in the universe of the objects. -/
theorem IsCyclicallyNilpotent.of_grading {G : Type x} [Group G] [IsCyclic G] (γ : Grading G C)
    (hγ : γ.IsFaithful) (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory)
    (h : IsCyclicallyNilpotent k D) : IsCyclicallyNilpotent k C := by
  have := γ.small_of_isFaithful hγ
  let e : G ≃* Shrink.{u} G := Shrink.mulEquiv.symm
  have : IsCyclic (Shrink.{u} G) := isCyclic_of_surjective e.toMonoidHom e.surjective
  exact IsCyclicallyNilpotent.extension C D (Shrink.{u} G) (γ.relabel e)
    (γ.relabel_isFaithful e hγ)
    (hD.trans_left
      (γ.isTensorEquivalent_component_one_of_eq _ (γ.relabel_component_one e))) h

end Extension

end TensorCat
