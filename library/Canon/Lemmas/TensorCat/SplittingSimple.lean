import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplittingFamily

/-!
# Splitting families and simple objects

Let `S` be a family of objects that splits a linear category over a field `k`, in the elementary
form of `Canon.Lemmas.TensorCat.SplittingFamily`: the endomorphisms of each member are the
scalars, there is no non-zero morphism between distinct members, and the identity of every
object is a finite sum of morphisms that factor through members.  No kernels or direct sums are
assumed.  Then the objects whose endomorphisms are the scalars are exactly the simple objects
in the sense of Mathlib, `CategoryTheory.Simple`: the objects such that a monomorphism into
them is an isomorphism exactly when it is not zero.

* `Splitting.mono_of_ne_zero`: a non-zero morphism out of a member is a monomorphism.
* `Splitting.simple`: the members are simple.
* `Splitting.bijective_algebraMap_end_iff_simple`: the endomorphisms of an object are the
  scalars if and only if it is simple.
* `Splitting.exists_equiv_simpleClass`: a system of representatives of the isomorphism classes
  of the objects with scalar endomorphisms is in bijection with `TensorCat.SimpleClass C`.
* `Splitting.finsum_eq_finsum_simpleClass`, `Splitting.finsum_scalarDim_sq_eq_finsum_simpleClass`:
  sums over such a system are sums over `TensorCat.SimpleClass C`; in particular the sum of the
  squares of the dimensions in a pivotal category.
* `Splitting.finite_image_quotient_iff_finite_simpleClass`: there are finitely many classes of
  objects with scalar endomorphisms exactly when `TensorCat.SimpleClass C` is finite.
-/

universe w v u

namespace CategoryTheory

namespace Splitting

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {J : Type*} {S : J → C}

/-- A morphism composed with the identity, written as a finite sum of composites through
members of a family, is the sum of the composites. -/
theorem sum_comp_comp_eq {X Y : C} {n : ℕ} {a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)}
    (ha : ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X) (f : X ⟶ Y) :
    ∑ m, (a m).2.1 ≫ (a m).2.2 ≫ f = f := by
  calc ∑ m, (a m).2.1 ≫ (a m).2.2 ≫ f = (∑ m, (a m).2.1 ≫ (a m).2.2) ≫ f := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun m _ => (Category.assoc _ _ _).symm
    _ = f := by rw [ha, Category.id_comp]

/-- Distinct members of a family of non-zero objects without non-zero morphisms between
distinct members are not isomorphic. -/
theorem eq_of_nonempty_iso (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0) (i j : J) (h : Nonempty (S i ≅ S j)) :
    i = j := by
  obtain ⟨e⟩ := h
  by_contra hij
  apply TensorCat.id_ne_zero_of_bijective_algebraMap (hs i)
  rw [← e.hom_inv_id, ho i j hij e.hom, Limits.zero_comp]

/-- In a category split by a family of objects, a non-zero morphism out of a member of the
family is a monomorphism. -/
theorem mono_of_ne_zero (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    {j : J} {X : C} (q : S j ⟶ X) (hq : q ≠ 0) : Mono q := by
  refine Preadditive.mono_of_cancel_zero q fun {Z} g hg => ?_
  obtain ⟨n, a, ha⟩ := hd Z
  have key : ∀ b : Σ i, (Z ⟶ S i) × (S i ⟶ Z), b.2.2 ≫ g = 0 := by
    rintro ⟨i, p', q'⟩
    by_cases hi : i = j
    · subst hi
      obtain ⟨c, hc⟩ := TensorCat.exists_smul_id_eq (hs i) (q' ≫ g)
      have h1 : c • q = 0 := by
        rw [← Category.id_comp q, ← Linear.smul_comp, hc, Category.assoc, hg, Limits.comp_zero]
      rcases smul_eq_zero.mp h1 with rfl | h
      · rw [← hc, zero_smul]
      · exact absurd h hq
    · exact ho i j hi _
  rw [← sum_comp_comp_eq ha g]
  exact Finset.sum_eq_zero fun m _ => by rw [key (a m), Limits.comp_zero]

/-- The members of a family of objects that splits a category are simple objects: a
monomorphism into a member is an isomorphism exactly when it is not zero. -/
theorem simple (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X) (j : J) : Simple (S j) := by
  refine ⟨fun {Y} f _ => ⟨fun hf h0 => ?_, fun hf => ?_⟩⟩
  · exact TensorCat.id_ne_zero_of_bijective_algebraMap (hs j)
      ((IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans Limits.comp_zero))
  · obtain ⟨n, a, ha⟩ := hd Y
    -- some term of the sum composes with `f` to a non-zero endomorphism of `S j`
    obtain ⟨b, hb⟩ : ∃ b : Σ i, (Y ⟶ S i) × (S i ⟶ Y), b.2.2 ≫ f ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      apply hf
      rw [← sum_comp_comp_eq ha f]
      exact Finset.sum_eq_zero fun m _ => by rw [hall (a m), Limits.comp_zero]
    obtain ⟨i, p, q⟩ := b
    have hi : i = j := by
      by_contra hi
      exact hb (ho i j hi _)
    subst hi
    obtain ⟨c, hc⟩ := TensorCat.exists_smul_id_eq (hs i) (q ≫ f)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hc, zero_smul])
    -- `f` is a monomorphism with a section, hence an isomorphism
    have h1 : (c⁻¹ • q) ≫ f = 𝟙 (S i) := by
      rw [Linear.smul_comp, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have h2 : f ≫ (c⁻¹ • q) = 𝟙 Y := by
      rw [← cancel_mono f, Category.assoc, h1, Category.comp_id, Category.id_comp]
    exact ⟨⟨c⁻¹ • q, h2, h1⟩⟩

/-- In a category split by a family of objects, an object whose endomorphisms are the scalars
is simple. -/
theorem simple_of_bijective_algebraMap_end
    (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    {X : C} (hX : Function.Bijective (algebraMap k (End X))) : Simple X := by
  obtain ⟨j, ⟨e⟩⟩ := exists_iso hs hd hX
  have := simple hs ho hd j
  exact Simple.of_iso e

/-- In a category split by a family of objects, a simple object is isomorphic to a member of
the family. -/
theorem exists_iso_of_simple (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    (X : C) [Simple X] : ∃ j, Nonempty (X ≅ S j) := by
  obtain ⟨n, a, ha⟩ := hd X
  obtain ⟨m, hm⟩ : ∃ m, (a m).2.2 ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply id_nonzero X
    rw [← ha]
    exact Finset.sum_eq_zero fun m _ => by rw [hall m, Limits.comp_zero]
  have := mono_of_ne_zero hs ho hd _ hm
  have := isIso_of_mono_of_nonzero hm
  exact ⟨(a m).1, ⟨(asIso (a m).2.2).symm⟩⟩

/-- In a category split by a family of objects, the endomorphisms of a simple object are the
scalars. -/
theorem bijective_algebraMap_end_of_simple
    (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    (X : C) [Simple X] : Function.Bijective (algebraMap k (End X)) := by
  obtain ⟨j, ⟨e⟩⟩ := exists_iso_of_simple hs ho hd X
  exact bijective_algebraMap_end_of_iso (hs j) e.symm

/-- **Simple objects of a split category.**  In a linear category split by a family of
objects, the endomorphisms of an object are the scalars if and only if the object is simple in
the sense of Mathlib: a monomorphism into it is an isomorphism exactly when it is not zero. -/
theorem bijective_algebraMap_end_iff_simple
    (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    (X : C) : Function.Bijective (algebraMap k (End X)) ↔ Simple X :=
  ⟨simple_of_bijective_algebraMap_end hs ho hd,
    fun _ => bijective_algebraMap_end_of_simple hs ho hd X⟩

section Classes

variable {J' : Type*} {S' : J' → C}

/-- In a category split by a family of objects, a system of representatives of the isomorphism
classes of the objects with scalar endomorphisms is in bijection with the isomorphism classes
of simple objects, each representative being isomorphic to the chosen representative of its
class. -/
theorem exists_equiv_simpleClass (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    (hS : ∀ j, Function.Bijective (algebraMap k (End (S' j))))
    (hSinj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hSall : ∀ X : C, Function.Bijective (algebraMap k (End X)) → ∃ j, Nonempty (X ≅ S' j)) :
    ∃ e : J' ≃ TensorCat.SimpleClass C, ∀ j, Nonempty (S' j ≅ (e j).out) :=
  exists_equiv_of_forall_exists_iso
    (P := fun X : C => Function.Bijective (algebraMap k (End X))) hS hSinj hSall
    (fun a => bijective_algebraMap_end_of_simple hs ho hd a.out)
    (fun _ _ h => TensorCat.SimpleClass.eq_of_nonempty_out_iso h)
    (fun X hX => TensorCat.SimpleClass.exists_nonempty_iso_out X
      (simple_of_bijective_algebraMap_end hs ho hd hX))

/-- The members of a family of objects that splits a category are in bijection with the
isomorphism classes of simple objects, each member being isomorphic to the chosen
representative of its class. -/
theorem exists_equiv_simpleClass_self (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X) :
    ∃ e : J ≃ TensorCat.SimpleClass C, ∀ j, Nonempty (S j ≅ (e j).out) :=
  exists_equiv_simpleClass hs ho hd hs (eq_of_nonempty_iso hs ho) fun _ hX => exists_iso hs hd hX

/-- In a category split by a family of objects, the sum of an isomorphism invariant over a
system of representatives of the isomorphism classes of the objects with scalar endomorphisms
is its sum over the isomorphism classes of simple objects. -/
theorem finsum_eq_finsum_simpleClass (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    (hS : ∀ j, Function.Bijective (algebraMap k (End (S' j))))
    (hSinj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hSall : ∀ X : C, Function.Bijective (algebraMap k (End X)) → ∃ j, Nonempty (X ≅ S' j))
    {M : Type*} [AddCommMonoid M] (d : C → M) (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → d X = d Y) :
    ∑ᶠ j, d (S' j) = ∑ᶠ a : TensorCat.SimpleClass C, d a.out := by
  obtain ⟨e, he⟩ := exists_equiv_simpleClass hs ho hd hS hSinj hSall
  exact finsum_eq_of_bijective e e.bijective fun j => hiso _ _ (he j)

/-- In a category split by a family of objects, the isomorphism classes of the objects with
scalar endomorphisms form a finite set exactly when there are finitely many isomorphism classes
of simple objects. -/
theorem finite_image_quotient_iff_finite_simpleClass
    (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X) :
    (Quotient.mk (isIsomorphicSetoid C) ''
      {X : C | Function.Bijective (algebraMap k (End X))}).Finite ↔
      Finite (TensorCat.SimpleClass C) :=
  finite_image_quotient_iff (P := fun X : C => Function.Bijective (algebraMap k (End X)))
    (S := fun a : TensorCat.SimpleClass C => a.out)
    (fun a => bijective_algebraMap_end_of_simple hs ho hd a.out)
    (fun _ _ h => TensorCat.SimpleClass.eq_of_nonempty_out_iso h)
    (fun X hX => TensorCat.SimpleClass.exists_nonempty_iso_out X
      (simple_of_bijective_algebraMap_end hs ho hd hX))

/-- In a pivotal category split by a family of objects, the sum of the squares of the
dimensions over a system of representatives of the isomorphism classes of the objects with
scalar endomorphisms is the sum of the squares of the dimensions of the chosen representatives
of the isomorphism classes of simple objects. -/
theorem finsum_scalarDim_sq_eq_finsum_simpleClass [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    (hS : ∀ j, Function.Bijective (algebraMap k (End (S' j))))
    (hSinj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hSall : ∀ X : C, Function.Bijective (algebraMap k (End X)) → ∃ j, Nonempty (X ≅ S' j)) :
    ∑ᶠ j, PivotalCategoryB.scalarDim k (S' j) ^ 2 =
      ∑ᶠ a : TensorCat.SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2 :=
  finsum_eq_finsum_simpleClass hs ho hd hS hSinj hSall
    (fun X => PivotalCategoryB.scalarDim k X ^ 2) fun X Y ⟨e⟩ => by
      rw [PivotalCategoryB.scalarDim_eq_of_iso k e]

end Classes

end Splitting

end CategoryTheory
