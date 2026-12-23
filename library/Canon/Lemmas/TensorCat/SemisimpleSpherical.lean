import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Simple objects and splitting families of a semisimple spherical category

Consequences of the definitions of `Canon.TensorCat.SemisimpleSpherical`, in the form in which
proofs use them.  Let `S` be a splitting family of a linear category over a field `k`.

* `IsSplittingFamily.isSimpleObject`, `IsSplittingFamily.eq_zero_of_ne`,
  `IsSplittingFamily.exists_sum_comp_eq`: the members of `S` are simple, there is no non-zero
  morphism between distinct members, and every morphism is a finite sum of composites through
  members.
* `IsSplittingFamily.existsUnique_iso`: every simple object is isomorphic to exactly one member
  (Barrett–Westbury, Lemma 2.11).
* `IsSplittingFamily.of_complete`, `IsSemisimpleSpherical.isSplittingFamily`: a complete system
  of pairwise non-isomorphic simple objects of a semisimple spherical category is a splitting
  family.
* `exists_equiv_of_complete`: two complete systems of pairwise non-isomorphic simple objects are
  in bijection, corresponding members being isomorphic.
* `IsFiniteSemisimpleSpherical.finite`: in a finite semisimple spherical category such a system
  is finite.
* `PivotalCategoryB.categoryDim_eq_of_equiv`, `PivotalCategoryB.categoryDim_eq_of_complete`: the
  dimension of a family depends only on the isomorphism classes of its members, so all complete
  systems of pairwise non-isomorphic simple objects have the same dimension.
* `IsAdditiveSpherical.categoryDim_eq_finsum`, `IsAdditiveSpherical.categoryDim_eq_of_complete`:
  this common value is the dimension of the category.
* `isSimpleObject_iff_simple_of_isSemisimple`, `IsAdditiveSpherical.of_isFusion`,
  `IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass`: in a spherical fusion category
  over an algebraically closed field the simple objects are those of Mathlib, and the dimension
  of the category is the sum of the squares of the dimensions over the isomorphism classes of
  simple objects.
-/

universe w v u

namespace CategoryTheory

open scoped TensorProduct

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

namespace IsSimpleObject

/-- The identity of a simple object is not zero. -/
theorem id_ne_zero {X : C} (h : IsSimpleObject k X) : 𝟙 X ≠ 0 :=
  TensorCat.id_ne_zero_of_bijective_algebraMap h

/-- Every endomorphism of a simple object is a scalar multiple of the identity. -/
theorem exists_smul_id_eq {X : C} (h : IsSimpleObject k X) (f : X ⟶ X) :
    ∃ a : k, a • 𝟙 X = f :=
  TensorCat.exists_smul_id_eq h f

/-- An object isomorphic to a simple object is simple. -/
theorem of_iso {X Y : C} (h : IsSimpleObject k X) (e : X ≅ Y) : IsSimpleObject k Y :=
  bijective_algebraMap_end_of_iso h e

end IsSimpleObject

/-- An object is simple exactly when its endomorphisms form a space of dimension one. -/
theorem isSimpleObject_iff_finrank (X : C) :
    IsSimpleObject k X ↔ Module.finrank k (X ⟶ X) = 1 :=
  bijective_algebraMap_end_iff_finrank X

variable {J : Type*} {S : J → C}

namespace IsSplittingFamily

variable (h : IsSplittingFamily k S)

include h

/-- The identity of a member of a splitting family is not zero. -/
theorem id_ne_zero (j : J) : 𝟙 (S j) ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := (h.1 j).exists_pair_ne
  apply hab
  have ha : a = a ≫ 𝟙 (S j) := (Category.comp_id a).symm
  have hb : b = b ≫ 𝟙 (S j) := (Category.comp_id b).symm
  rw [ha, hb, h0, Limits.comp_zero, Limits.comp_zero]

/-- The members of a splitting family are simple (Barrett–Westbury, Lemma 2.11). -/
theorem isSimpleObject (j : J) : IsSimpleObject k (S j) :=
  Splitting.bijective_algebraMap_end h.id_ne_zero h.2.2 j

/-- Every endomorphism of a member of a splitting family is a scalar multiple of the
identity. -/
theorem exists_smul_id_eq (j : J) (g : S j ⟶ S j) : ∃ a : k, a • 𝟙 (S j) = g :=
  Splitting.exists_smul_id_eq h.id_ne_zero h.2.2 j g

/-- There is no non-zero morphism between distinct members of a splitting family. -/
theorem eq_zero_of_ne {i j : J} (hij : i ≠ j) (g : S i ⟶ S j) : g = 0 :=
  Splitting.eq_zero_of_ne h.id_ne_zero h.2.2 hij g

/-- The identity of every object is a finite sum of composites through members of a splitting
family. -/
theorem exists_sum_comp_eq_id (X : C) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)), ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X :=
  Splitting.exists_sum_comp_eq_id h.2.2 X

/-- Every morphism is a finite sum of composites through members of a splitting family. -/
theorem exists_sum_comp_eq {X Y : C} (f : X ⟶ Y) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)), ∑ m, (a m).2.1 ≫ (a m).2.2 = f := by
  classical
  obtain ⟨t, ht⟩ := (h.2.2 X Y).2 f
  exact Splitting.exists_sum_comp_of_toModule_eq ht

/-- Every simple object is isomorphic to a member of a splitting family (Barrett–Westbury,
Lemma 2.11). -/
theorem exists_iso {X : C} (hX : IsSimpleObject k X) : ∃ j, Nonempty (X ≅ S j) :=
  Splitting.exists_iso h.isSimpleObject h.exists_sum_comp_eq_id hX

/-- A simple object is isomorphic to exactly one member of a splitting family
(Barrett–Westbury, Lemma 2.11). -/
theorem existsUnique_iso {X : C} (hX : IsSimpleObject k X) : ∃! j, Nonempty (X ≅ S j) := by
  obtain ⟨j, ⟨e⟩⟩ := h.exists_iso hX
  exact ⟨j, ⟨e⟩, fun j' ⟨e'⟩ => h.2.1 j' j ⟨e'.symm ≪≫ e⟩⟩

/-- Any complete system of pairwise non-isomorphic simple objects is a splitting family, if
there is a splitting family at all. -/
theorem of_complete {J' : Type*} {S' : J' → C} (hs : ∀ j, IsSimpleObject k (S' j))
    (hinj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hc : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S' j)) :
    IsSplittingFamily k S' :=
  ⟨fun j => ⟨⟨𝟙 (S' j), 0, (hs j).id_ne_zero⟩⟩, hinj,
    Splitting.bijective_of_complete h.id_ne_zero h.2.2 hs hinj hc⟩

end IsSplittingFamily

/-- The splitting condition in elementary terms: the members are simple, there is no non-zero
morphism between distinct members, and every identity is a finite sum of composites through
members. -/
theorem isSplittingFamily_iff :
    IsSplittingFamily k S ↔ (∀ j, IsSimpleObject k (S j)) ∧
      (∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0) ∧
      ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
        ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X := by
  refine ⟨fun h => ⟨h.isSimpleObject, fun _ _ hij g => h.eq_zero_of_ne hij g,
    h.exists_sum_comp_eq_id⟩, fun h => ⟨fun j => ⟨⟨𝟙 (S j), 0, (h.1 j).id_ne_zero⟩⟩,
    fun i j ⟨e⟩ => ?_, Splitting.bijective_of_orthogonal h.1 h.2.1 h.2.2⟩⟩
  by_contra hij
  apply (h.1 i).id_ne_zero
  rw [← e.hom_inv_id, h.2.1 i j hij e.hom, Limits.zero_comp]

/-- Two complete systems of pairwise non-isomorphic simple objects are in bijection, with
corresponding members isomorphic. -/
theorem exists_equiv_of_complete {J' : Type*} {S' : J' → C} (hS : ∀ j, IsSimpleObject k (S j))
    (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j))
    (hS' : ∀ j, IsSimpleObject k (S' j)) (hS'inj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hS'all : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S' j)) :
    ∃ e : J ≃ J', ∀ j, Nonempty (S j ≅ S' (e j)) :=
  exists_equiv_of_forall_exists_iso hS hSinj hSall hS' hS'inj hS'all

section Spherical

open MonoidalCategory

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- Two families whose members correspond under a bijection of the index types, corresponding
members being isomorphic, have the same dimension. -/
theorem PivotalCategoryB.categoryDim_eq_of_equiv {J' : Type*} {S' : J' → C} (e : J ≃ J')
    (he : ∀ j, Nonempty (S j ≅ S' (e j))) :
    PivotalCategoryB.categoryDim k S = PivotalCategoryB.categoryDim k S' := by
  unfold PivotalCategoryB.categoryDim
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun j => by rw [PivotalCategoryB.scalarDim_eq_of_iso k (he j).some]

/-- Two complete systems of pairwise non-isomorphic simple objects have the same dimension:
the dimension of the category does not depend on the simple objects chosen (Barrett–Westbury,
Definition 2.13). -/
theorem PivotalCategoryB.categoryDim_eq_of_complete {J' : Type*} {S' : J' → C}
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j))
    (hS' : ∀ j, IsSimpleObject k (S' j)) (hS'inj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hS'all : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S' j)) :
    PivotalCategoryB.categoryDim k S = PivotalCategoryB.categoryDim k S' := by
  obtain ⟨e, he⟩ := exists_equiv_of_complete hS hSinj hSall hS' hS'inj hS'all
  exact PivotalCategoryB.categoryDim_eq_of_equiv e he

variable [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k C) in
/-- The dimension of an additive spherical category is the sum of the squares of the dimensions of
the simple objects, one of each isomorphism class. -/
theorem IsAdditiveSpherical.categoryDim_eq_finsum_mem [hC : IsAdditiveSpherical k C] :
    IsAdditiveSpherical.categoryDim k C =
      ∑ᶠ c ∈ Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X},
        PivotalCategoryB.scalarDim k (Quotient.out c) ^ 2 := by
  have hd : ∀ X : C, (RingEquiv.ofBijective (algebraMap k (End (𝟙_ C)))
      hC.algebraMap_bijective).symm (PivotalCategoryB.dim X) = PivotalCategoryB.scalarDim k X :=
    fun X => ringEquiv_ofBijective_symm_apply _ _
  simp only [← hd]
  unfold IsAdditiveSpherical.categoryDim IsAdditiveSpherical.extendedDim
  dsimp only
  split_ifs with h
  · exact (finsum_mem_eq_sum _ h).symm
  · exact (finsum_mem_eq_zero_of_infinite h).symm

/-- The dimension of an additive spherical category is the sum of the squares of the dimensions
of the members of any complete system of pairwise non-isomorphic simple objects: it does not
depend on the object chosen in each isomorphism class (Barrett–Westbury, Definition 2.13). -/
theorem IsAdditiveSpherical.categoryDim_eq_finsum [hC : IsAdditiveSpherical k C]
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsAdditiveSpherical.categoryDim k C = ∑ᶠ j, PivotalCategoryB.scalarDim k (S j) ^ 2 :=
  (IsAdditiveSpherical.categoryDim_eq_finsum_mem k C).trans
    (finsum_mem_image_quotient_out (P := IsSimpleObject k) hS hSinj hSall
      (fun X => PivotalCategoryB.scalarDim k X ^ 2)
      fun X Y ⟨e⟩ => by rw [PivotalCategoryB.scalarDim_eq_of_iso k e])

/-- The dimension of an additive spherical category is the sum of the squares of the dimensions
of the members of a set of simple objects that contains exactly one isomorphic copy of every
simple object. -/
theorem IsAdditiveSpherical.categoryDim_eq_of_existsUnique [IsAdditiveSpherical k C]
    (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X → ∃! a, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    IsAdditiveSpherical.categoryDim k C =
      ∑ᶠ a : J, PivotalCategoryB.scalarDim k ((a : {X : C // IsSimpleObject k X}) : C) ^ 2 :=
  IsAdditiveSpherical.categoryDim_eq_finsum
    (S := fun a : J => ((a : {X : C // IsSimpleObject k X}) : C)) (fun a => a.1.2)
    (fun a b h => by
      obtain ⟨c, -, hc⟩ := hJ a.1.1 a.1.2
      exact Subtype.ext ((hc a.1 ⟨a.2, ⟨Iso.refl _⟩⟩).trans (hc b.1 ⟨b.2, h⟩).symm))
    (fun X hX => by
      obtain ⟨c, ⟨hc, hiso⟩, -⟩ := hJ X hX
      exact ⟨⟨c, hc⟩, hiso⟩)

/-- The dimension of an additive spherical category, computed from a complete system of pairwise
non-isomorphic simple objects. -/
theorem IsAdditiveSpherical.categoryDim_eq_of_complete [IsAdditiveSpherical k C]
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsAdditiveSpherical.categoryDim k C = PivotalCategoryB.categoryDim k S :=
  IsAdditiveSpherical.categoryDim_eq_finsum hS hSinj hSall

/-- In a semisimple spherical category every complete system of pairwise non-isomorphic simple
objects is a splitting family. -/
theorem IsSemisimpleSpherical.isSplittingFamily (hC : IsSemisimpleSpherical k C)
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsSplittingFamily k S := by
  obtain ⟨J₀, hJ₀⟩ := hC.2.2
  exact hJ₀.of_complete hS hSinj hSall

/-- In a finite semisimple spherical category a system of pairwise non-isomorphic simple objects
is finite. -/
theorem IsFiniteSemisimpleSpherical.finite (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j) :
    Finite J := by
  have hfin := hC.2
  have : Finite (Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X}) := hfin
  refine Finite.of_injective
    (fun j => (⟨Quotient.mk (isIsomorphicSetoid C) (S j), S j, hS j, rfl⟩ :
      Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X})) fun i j hij => ?_
  exact hSinj i j (Quotient.exact (Subtype.ext_iff.mp hij))

end Spherical

section Fusion

open TensorCat MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

/-- In a locally finite semisimple linear category over an algebraically closed field, the
endomorphisms of an object are the scalars if and only if the object is simple in the sense of
Mathlib (Schur's lemma and its converse). -/
theorem isSimpleObject_iff_simple_of_isSemisimple (X : C) : IsSimpleObject k X ↔ Simple X := by
  rw [isSimpleObject_iff_finrank]
  refine ⟨simple_of_finrank_end_eq_one k X, fun _ => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  exact finrank_endomorphism_simple_eq_one k X

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The dimension of a spherical fusion category.**  In an additive spherical category that is
locally finite and semisimple over an algebraically closed field, as a spherical fusion category
is, the dimension of the category is the sum of the squares of the dimensions of the chosen
representatives of the isomorphism classes of simple objects in the sense of Mathlib. -/
theorem IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass [IsAdditiveSpherical k C] :
    IsAdditiveSpherical.categoryDim k C =
      PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) :=
  IsAdditiveSpherical.categoryDim_eq_of_complete
    (fun a => (isSimpleObject_iff_simple_of_isSemisimple k a.out).2 inferInstance)
    (fun _ _ h => SimpleClass.eq_of_nonempty_out_iso h)
    (fun X hX => SimpleClass.exists_nonempty_iso_out X
      ((isSimpleObject_iff_simple_of_isSemisimple k X).1 hX))

end Fusion

section OfFusion

open TensorCat MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A spherical fusion category is an additive spherical category. -/
theorem IsAdditiveSpherical.of_isFusion [IsSpherical C] [h : IsFusion k C] :
    IsAdditiveSpherical k C :=
  { algebraMap_bijective := h.unit_end
    finite_hom := fun X Y => IsLocallyFinite.finite_hom (k := k) X Y }

end OfFusion

end CategoryTheory
