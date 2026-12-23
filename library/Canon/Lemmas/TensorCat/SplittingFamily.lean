import Canon.Lemmas.TensorCat.EndScalar
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Families of objects that split a linear category

Let `S` be a family of objects of a linear category over a field `k`.  Composition gives a linear
map from the direct sum over `j` of the spaces `(X ⟶ S j) ⊗ (S j ⟶ Y)` to `X ⟶ Y`; the family
splits the category when all these maps are bijective and the members are not zero objects.
This file shows, in terms of Mathlib alone, that this is the same as the following elementary
conditions: the endomorphisms of each member are the scalars, there is no non-zero morphism
between distinct members, and the identity of every object is a finite sum of morphisms that
factor through members of the family.

* `Splitting.bijective_algebraMap_end`, `Splitting.eq_zero_of_ne`,
  `Splitting.exists_sum_comp_eq_id`: the three conditions hold for a splitting family.
* `Splitting.bijective_of_orthogonal`: conversely they make the composition maps bijective.
* `Splitting.exists_iso`: an object whose endomorphisms are the scalars is isomorphic to a
  member of a splitting family (Barrett–Westbury, Lemma 2.11).
* `Splitting.bijective_of_complete`: the composition maps of every complete system of pairwise
  non-isomorphic objects with scalar endomorphisms are bijective as well.
* `Splitting.apply_id_eq_finsum`: a cyclic additive function on endomorphisms takes on the
  identity of an object `Y` the value `∑ t (𝟙 (S j)) * dim (S j ⟶ Y)` (the form of
  Barrett–Westbury, Lemma 2.14, for an arbitrary trace).
* `exists_equiv_of_forall_exists_iso`, `finite_image_quotient_iff`,
  `finsum_mem_image_quotient_out`: two systems of representatives of the isomorphism classes of
  the objects with a given property are in bijection, such a system is finite exactly when there
  are finitely many classes, and a sum over the classes is a sum over the system.
-/

universe w v u

namespace CategoryTheory

open scoped TensorProduct

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Representatives

/-- Two systems of representatives of the isomorphism classes of the objects with a property
`P` are in bijection, corresponding members being isomorphic. -/
theorem exists_equiv_of_forall_exists_iso {C : Type u} [Category.{v} C] {P : C → Prop}
    {J J' : Type*} {S : J → C} {S' : J' → C} (hS : ∀ j, P (S j))
    (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, P X → ∃ j, Nonempty (X ≅ S j)) (hS' : ∀ j, P (S' j))
    (hS'inj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hS'all : ∀ X : C, P X → ∃ j, Nonempty (X ≅ S' j)) :
    ∃ e : J ≃ J', ∀ j, Nonempty (S j ≅ S' (e j)) := by
  choose f hf using fun j => hS'all (S j) (hS j)
  have hinj : Function.Injective f := fun i j hij => by
    obtain ⟨ei⟩ := hf i
    obtain ⟨ej⟩ := hf j
    exact hSinj i j ⟨ei ≪≫ eqToIso (congrArg S' hij) ≪≫ ej.symm⟩
  have hsurj : Function.Surjective f := fun j' => by
    obtain ⟨j, ⟨e⟩⟩ := hSall (S' j') (hS' j')
    obtain ⟨e'⟩ := hf j
    exact ⟨j, hS'inj _ _ ⟨e'.symm ≪≫ e.symm⟩⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- The isomorphism classes of the objects with a property `P` form a finite set exactly when a
system of representatives of these classes is finite. -/
theorem finite_image_quotient_iff {C : Type u} [Category.{v} C] {P : C → Prop} {J : Type*}
    {S : J → C} (hS : ∀ j, P (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, P X → ∃ j, Nonempty (X ≅ S j)) :
    (Quotient.mk (isIsomorphicSetoid C) '' {X : C | P X}).Finite ↔ Finite J := by
  let f : J → Quotient.mk (isIsomorphicSetoid C) '' {X : C | P X} := fun j =>
    ⟨Quotient.mk (isIsomorphicSetoid C) (S j), S j, hS j, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => hSinj i j (Quotient.exact (Subtype.ext_iff.mp hij)), ?_⟩
    rintro ⟨_, X, hX, rfl⟩
    obtain ⟨j, ⟨e⟩⟩ := hSall X hX
    exact ⟨j, Subtype.ext (Quotient.sound ⟨e.symm⟩)⟩
  exact (Set.finite_coe_iff.symm.trans (Equiv.ofBijective f hf).finite_iff.symm)

/-- A sum over the isomorphism classes of the objects with a property `P`, of a function of a
chosen representative that is the same on isomorphic objects, is the sum over any system of
representatives of these classes. -/
theorem finsum_mem_image_quotient_out {C : Type u} [Category.{v} C] {P : C → Prop} {J : Type*}
    {S : J → C} (hS : ∀ j, P (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, P X → ∃ j, Nonempty (X ≅ S j)) {M : Type*} [AddCommMonoid M] (d : C → M)
    (hd : ∀ X Y : C, Nonempty (X ≅ Y) → d X = d Y) :
    ∑ᶠ c ∈ Quotient.mk (isIsomorphicSetoid C) '' {X : C | P X}, d (Quotient.out c) =
      ∑ᶠ j, d (S j) := by
  have hbij : Set.BijOn (fun j => Quotient.mk (isIsomorphicSetoid C) (S j)) Set.univ
      (Quotient.mk (isIsomorphicSetoid C) '' {X : C | P X}) := by
    refine ⟨fun j _ => ⟨S j, hS j, rfl⟩, fun i _ j _ hij => hSinj i j (Quotient.exact hij), ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨j, ⟨e⟩⟩ := hSall X hX
    exact ⟨j, Set.mem_univ j, Quotient.sound ⟨e.symm⟩⟩
  rw [← finsum_mem_univ fun j => d (S j)]
  refine (finsum_mem_eq_of_bijOn _ hbij fun j _ => ?_).symm
  exact (hd _ _ (Quotient.mk_out (s := isIsomorphicSetoid C) (S j))).symm

end Representatives

section ScalarEnd

/-- An object whose identity is not zero and all of whose endomorphisms are scalar multiples of
the identity has the scalars as its endomorphisms. -/
theorem bijective_algebraMap_end_of_forall_exists_smul {X : C} (h0 : 𝟙 X ≠ 0)
    (hs : ∀ f : X ⟶ X, ∃ a : k, a • 𝟙 X = f) : Function.Bijective (algebraMap k (End X)) := by
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · rw [TensorCat.algebraMap_end_apply, TensorCat.algebraMap_end_apply] at hab
    exact TensorCat.smul_id_injective k h0 hab
  · obtain ⟨a, ha⟩ := hs f
    exact ⟨a, by rw [TensorCat.algebraMap_end_apply]; exact ha⟩

/-- For an object with the scalars as endomorphisms, the inverse of the bijection from the
scalars to the endomorphisms sends an endomorphism to its scalar. -/
theorem ringEquiv_ofBijective_symm_apply {X : C} (h : Function.Bijective (algebraMap k (End X)))
    (f : End X) :
    (RingEquiv.ofBijective (algebraMap k (End X)) h).symm f = TensorCat.endScalar k f := by
  rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, TensorCat.algebraMap_end_apply]
  exact (TensorCat.endScalar_smul_id_eq h f).symm

/-- Having the scalars as endomorphisms passes to isomorphic objects. -/
theorem bijective_algebraMap_end_of_iso {X Y : C} (h : Function.Bijective (algebraMap k (End X)))
    (e : X ≅ Y) : Function.Bijective (algebraMap k (End Y)) := by
  refine bijective_algebraMap_end_of_forall_exists_smul
    (fun h0 => TensorCat.id_ne_zero_of_bijective_algebraMap h ?_) fun f => ?_
  · rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, Limits.comp_zero, Limits.zero_comp]
  · obtain ⟨a, ha⟩ := TensorCat.exists_smul_id_eq h (e.hom ≫ f ≫ e.inv)
    refine ⟨a, ?_⟩
    have h1 : e.inv ≫ (a • 𝟙 X) ≫ e.hom = e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom := by rw [ha]
    simpa [Linear.smul_comp, Linear.comp_smul] using h1

/-- The endomorphisms of an object are the scalars exactly when they form a space of
dimension one. -/
theorem bijective_algebraMap_end_iff_finrank (X : C) :
    Function.Bijective (algebraMap k (End X)) ↔ Module.finrank k (X ⟶ X) = 1 := by
  constructor
  · intro h
    refine (finrank_eq_one_iff_of_nonzero' (𝟙 X)
      (TensorCat.id_ne_zero_of_bijective_algebraMap h)).mpr fun f => ?_
    exact TensorCat.exists_smul_id_eq h f
  · intro h
    have h0 : 𝟙 X ≠ 0 := by
      intro h0
      have hsub : ∀ f : X ⟶ X, f = 0 := fun f => by
        rw [← Category.comp_id f, h0, Limits.comp_zero]
      have : Subsingleton (X ⟶ X) := ⟨fun f g => by rw [hsub f, hsub g]⟩
      rw [Module.finrank_zero_of_subsingleton] at h
      exact zero_ne_one h
    exact bijective_algebraMap_end_of_forall_exists_smul h0
      ((finrank_eq_one_iff_of_nonzero' (𝟙 X) h0).mp h)

/-- A linear form on the endomorphisms of a non-zero object that does not vanish on the
identity. -/
theorem exists_dual_id_ne_zero (k : Type w) [Field k] [Linear k C] {X : C} (h0 : 𝟙 X ≠ 0) :
    ∃ φ : Module.Dual k (X ⟶ X), φ (𝟙 X) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact h0 ((Module.forall_dual_apply_eq_zero_iff k (𝟙 X)).mp h)

end ScalarEnd

namespace Splitting

variable {J : Type*} {S : J → C}

open Classical in
/-- The sum of the composition maps sends a pure tensor in one summand to the composite. -/
theorem toModule_lof_tmul {X Y : C} (j : J) (f : X ⟶ S j) (g : S j ⟶ Y) :
    DirectSum.toModule k J (X ⟶ Y) (fun j => TensorProduct.lift (Linear.comp X (S j) Y))
      (DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) j (f ⊗ₜ[k] g)) = f ≫ g := by
  simp

open Classical in
/-- Every element of the direct sum of the spaces `(X ⟶ S j) ⊗ (S j ⟶ Y)` is a finite sum of
pure tensors, each in one summand. -/
theorem exists_eq_sum_lof_tmul {X Y : C}
    (t : DirectSum J fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)),
      t = ∑ m, DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) (a m).1
        ((a m).2.1 ⊗ₜ[k] (a m).2.2) := by
  induction t using DirectSum.induction_on with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | of j x =>
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | tmul f g => exact ⟨1, fun _ => ⟨j, f, g⟩, by simp [DirectSum.lof_eq_of]⟩
    | add x y hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨n', a', ha'⟩ := hy
      refine ⟨n + n', Fin.append a a', ?_⟩
      rw [map_add, ha, ha', Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left]
      · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_right]
  | add x y hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨n', a', ha'⟩ := hy
    refine ⟨n + n', Fin.append a a', ?_⟩
    rw [ha, ha', Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left]
    · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_right]

open Classical in
/-- Every morphism in the image of the sum of the composition maps is a finite sum of composites
through members of the family. -/
theorem exists_sum_comp_of_toModule_eq {X Y : C} {f : X ⟶ Y}
    {t : DirectSum J fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)}
    (h : DirectSum.toModule k J (X ⟶ Y) (fun j => TensorProduct.lift (Linear.comp X (S j) Y)) t
      = f) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)), ∑ m, (a m).2.1 ≫ (a m).2.2 = f := by
  obtain ⟨n, a, rfl⟩ := exists_eq_sum_lof_tmul t
  refine ⟨n, a, ?_⟩
  rw [← h, map_sum]
  exact Finset.sum_congr rfl fun m _ => (toModule_lof_tmul _ _ _).symm

open Classical in
/-- If two composites through distinct members of the family agree and are not zero, the sum of
the composition maps is not injective. -/
theorem not_injective_of_comp_eq {X Y : C} {i j : J} (hij : i ≠ j) (p : X ⟶ S i) (q : S i ⟶ Y)
    (p' : X ⟶ S j) (q' : S j ⟶ Y) (h : p ≫ q = p' ≫ q') (h0 : p ≫ q ≠ 0) :
    ¬ Function.Injective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)) := by
  intro hinj
  have h1 : DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) i (p ⊗ₜ[k] q) =
      DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) j (p' ⊗ₜ[k] q') :=
    hinj (by rw [toModule_lof_tmul, toModule_lof_tmul, h])
  have h2 := congrArg (DirectSum.component k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) i) h1
  rw [DirectSum.component.lof_self, DirectSum.component.of, dif_neg (Ne.symm hij)] at h2
  apply h0
  have h3 := congrArg (TensorProduct.lift (Linear.comp X (S i) Y)) h2
  simpa using h3

open Classical in
/-- Two distinct members of the family that are isomorphic and not zero prevent the sum of the
composition maps from being injective. -/
theorem not_injective_of_iso {i j : J} (hij : i ≠ j) (e : S i ≅ S j) (h0 : 𝟙 (S i) ≠ 0) :
    ¬ Function.Injective
      (DirectSum.toModule k J (S i ⟶ S i) fun a =>
        TensorProduct.lift (Linear.comp (S i) (S a) (S i))) :=
  not_injective_of_comp_eq hij (𝟙 (S i)) (𝟙 (S i)) e.hom e.inv
    (by rw [Category.id_comp, e.hom_inv_id]) (by rwa [Category.id_comp])

open Classical in
/-- If the identity of every object is a finite sum of composites through members of the
family, the sums of the composition maps are surjective. -/
theorem surjective_of_exists_sum_comp_eq_id
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X) (X Y : C) :
    Function.Surjective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)) := by
  intro f
  obtain ⟨n, a, ha⟩ := hd X
  refine ⟨∑ m, DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) (a m).1
    ((a m).2.1 ⊗ₜ[k] ((a m).2.2 ≫ f)), ?_⟩
  simp only [map_sum, toModule_lof_tmul]
  calc ∑ m, (a m).2.1 ≫ (a m).2.2 ≫ f = (∑ m, (a m).2.1 ≫ (a m).2.2) ≫ f := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun m _ => (Category.assoc _ _ _).symm
    _ = f := by rw [ha, Category.id_comp]

open Classical in
/-- If the sum of the composition maps reaches the identity of a non-zero object, the family
has a member. -/
theorem nonempty_of_surjective {X : C} (h0 : 𝟙 X ≠ 0)
    (hsurj : Function.Surjective
      (DirectSum.toModule k J (X ⟶ X) fun j => TensorProduct.lift (Linear.comp X (S j) X))) :
    Nonempty J := by
  obtain ⟨t, ht⟩ := hsurj (𝟙 X)
  obtain ⟨n, a, ha⟩ := exists_sum_comp_of_toModule_eq ht
  rcases n with _ | n
  · exact absurd (by simpa using ha.symm) h0
  · exact ⟨(a 0).1⟩

section Bijective

open Classical in
/-- In a splitting family, the two ways of writing a morphism between members as a composite
with an identity agree in the direct sum. -/
theorem lof_id_tmul_eq
    (hbij : ∀ X Y : C, Function.Bijective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)))
    {i j : J} (g : S i ⟶ S j) :
    DirectSum.lof k J (fun a => (S i ⟶ S a) ⊗[k] (S a ⟶ S j)) i (𝟙 (S i) ⊗ₜ[k] g) =
      DirectSum.lof k J (fun a => (S i ⟶ S a) ⊗[k] (S a ⟶ S j)) j (g ⊗ₜ[k] 𝟙 (S j)) := by
  apply (hbij (S i) (S j)).1
  rw [toModule_lof_tmul, toModule_lof_tmul, Category.id_comp, Category.comp_id]

open Classical in
/-- There is no non-zero morphism between distinct members of a splitting family. -/
theorem eq_zero_of_ne (h0 : ∀ j, 𝟙 (S j) ≠ 0)
    (hbij : ∀ X Y : C, Function.Bijective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)))
    {i j : J} (hij : i ≠ j) (g : S i ⟶ S j) : g = 0 := by
  have h1 := congrArg (DirectSum.component k J (fun a => (S i ⟶ S a) ⊗[k] (S a ⟶ S j)) i)
    (lof_id_tmul_eq hbij g)
  rw [DirectSum.component.lof_self, DirectSum.component.of, dif_neg (Ne.symm hij)] at h1
  obtain ⟨φ, hφ⟩ := exists_dual_id_ne_zero k (h0 i)
  have h2 := congrArg (TensorProduct.lift ((LinearMap.lsmul k (S i ⟶ S j)) ∘ₗ φ)) h1
  simp only [TensorProduct.lift.tmul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.lsmul_apply, map_zero] at h2
  exact (smul_eq_zero.mp h2).resolve_left hφ

open Classical in
/-- Every endomorphism of a member of a splitting family is a scalar multiple of the
identity. -/
theorem exists_smul_id_eq (h0 : ∀ j, 𝟙 (S j) ≠ 0)
    (hbij : ∀ X Y : C, Function.Bijective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)))
    (j : J) (g : S j ⟶ S j) : ∃ a : k, a • 𝟙 (S j) = g := by
  have h1 := congrArg (DirectSum.component k J (fun a => (S j ⟶ S a) ⊗[k] (S a ⟶ S j)) j)
    (lof_id_tmul_eq hbij g)
  rw [DirectSum.component.lof_self, DirectSum.component.lof_self] at h1
  obtain ⟨φ, hφ⟩ := exists_dual_id_ne_zero k (h0 j)
  have h2 := congrArg (TensorProduct.lift ((LinearMap.lsmul k (S j ⟶ S j)) ∘ₗ φ)) h1
  simp only [TensorProduct.lift.tmul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.lsmul_apply] at h2
  refine ⟨(φ (𝟙 (S j)))⁻¹ * φ g, ?_⟩
  rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hφ, one_smul]

open Classical in
/-- The endomorphisms of a member of a splitting family are the scalars (Barrett–Westbury,
Lemma 2.11, second half). -/
theorem bijective_algebraMap_end (h0 : ∀ j, 𝟙 (S j) ≠ 0)
    (hbij : ∀ X Y : C, Function.Bijective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)))
    (j : J) : Function.Bijective (algebraMap k (End (S j))) :=
  bijective_algebraMap_end_of_forall_exists_smul (h0 j) (exists_smul_id_eq h0 hbij j)

open Classical in
/-- The identity of every object is a finite sum of composites through members of a splitting
family. -/
theorem exists_sum_comp_eq_id
    (hbij : ∀ X Y : C, Function.Bijective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)))
    (X : C) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)), ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X := by
  obtain ⟨t, ht⟩ := (hbij X X).2 (𝟙 X)
  exact exists_sum_comp_of_toModule_eq ht

end Bijective

open Classical in
/-- For a family of objects with scalar endomorphisms and without non-zero morphisms between
distinct members, such that the identity of every object is a finite sum of composites through
members, the sums of the composition maps are bijective. -/
theorem bijective_of_orthogonal (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X) (X Y : C) :
    Function.Bijective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)) := by
  obtain ⟨n, a, ha⟩ := hd X
  -- the inverse of the composition map
  let σ : (X ⟶ Y) → DirectSum J fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y) := fun f =>
    ∑ m, DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) (a m).1
      ((a m).2.1 ⊗ₜ[k] ((a m).2.2 ≫ f))
  have hσ_add : ∀ f f', σ (f + f') = σ f + σ f' := by
    intro f f'
    simp only [σ, Preadditive.comp_add, TensorProduct.tmul_add, map_add,
      Finset.sum_add_distrib]
  have hright : ∀ f, DirectSum.toModule k J (X ⟶ Y)
      (fun j => TensorProduct.lift (Linear.comp X (S j) Y)) (σ f) = f := by
    intro f
    simp only [σ, map_sum, toModule_lof_tmul]
    calc ∑ m, (a m).2.1 ≫ (a m).2.2 ≫ f = (∑ m, (a m).2.1 ≫ (a m).2.2) ≫ f := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun m _ => (Category.assoc _ _ _).symm
      _ = f := by rw [ha, Category.id_comp]
  -- one term of `σ (u ≫ v)`
  have hterm : ∀ (j : J) (u : X ⟶ S j) (v : S j ⟶ Y) (b : Σ j, (X ⟶ S j) × (S j ⟶ X)),
      DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) b.1
        (b.2.1 ⊗ₜ[k] (b.2.2 ≫ u ≫ v)) =
      DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) j
        ((b.2.1 ≫ b.2.2 ≫ u) ⊗ₜ[k] v) := by
    rintro j u v ⟨j', p, q⟩
    by_cases hj : j' = j
    · subst hj
      obtain ⟨c, hc⟩ := TensorCat.exists_smul_id_eq (hs j') (q ≫ u)
      simp only
      rw [← Category.assoc q u v, ← hc, Linear.smul_comp, Category.id_comp,
        Linear.comp_smul, Category.comp_id, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    · have h0 : q ≫ u = 0 := ho j' j hj _
      simp only
      rw [← Category.assoc q u v, h0, Limits.zero_comp, Limits.comp_zero,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
  have hleft : ∀ t, σ (DirectSum.toModule k J (X ⟶ Y)
      (fun j => TensorProduct.lift (Linear.comp X (S j) Y)) t) = t := by
    intro t
    induction t using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      simp [σ]
    | of j x =>
      induction x using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero]
        simp [σ]
      | tmul u v =>
        rw [← DirectSum.lof_eq_of k, toModule_lof_tmul]
        simp only [σ]
        rw [Finset.sum_congr rfl fun m _ => hterm j u v (a m), ← map_sum,
          ← TensorProduct.sum_tmul]
        congr 2
        calc ∑ m, (a m).2.1 ≫ (a m).2.2 ≫ u = (∑ m, (a m).2.1 ≫ (a m).2.2) ≫ u := by
              rw [Preadditive.sum_comp]
              exact Finset.sum_congr rfl fun m _ => (Category.assoc _ _ _).symm
          _ = u := by rw [ha, Category.id_comp]
      | add x y hx hy => rw [map_add, map_add, hσ_add, hx, hy]
    | add x y hx hy => rw [map_add, hσ_add, hx, hy]
  exact ⟨Function.LeftInverse.injective hleft, fun f => ⟨σ f, hright f⟩⟩

/-- An object whose endomorphisms are the scalars, in a category where the identity of every
object is a finite sum of composites through members of a family with scalar endomorphisms, is
isomorphic to a member of the family (Barrett–Westbury, Lemma 2.11, first half). -/
theorem exists_iso (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (hd : ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    {X : C} (hX : Function.Bijective (algebraMap k (End X))) : ∃ j, Nonempty (X ≅ S j) := by
  obtain ⟨n, a, ha⟩ := hd X
  have hX0 := TensorCat.id_ne_zero_of_bijective_algebraMap hX
  -- some term of the sum is not zero
  obtain ⟨j, p, q, hm⟩ : ∃ (j : J) (p : X ⟶ S j) (q : S j ⟶ X), p ≫ q ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hX0
    rw [← ha]
    exact Finset.sum_eq_zero fun m _ => hall _ _ _
  obtain ⟨c, hc⟩ := TensorCat.exists_smul_id_eq hX (p ≫ q)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hm (by rw [← hc, zero_smul])
  obtain ⟨d, hd⟩ := TensorCat.exists_smul_id_eq (hs j) (q ≫ p)
  -- `q ≫ p` is `c` times the identity as well
  have hpq : (p ≫ q) ≫ p = c • p := by rw [← hc, Linear.smul_comp, Category.id_comp]
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hm Limits.zero_comp
  have hdc : d = c := by
    have h1 : d • p = c • p := by
      rw [← hpq, Category.assoc, ← hd, Linear.comp_smul, Category.comp_id]
    have h2 : (d - c) • p = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hp0)
  refine ⟨j, ⟨⟨p, c⁻¹ • q, ?_, ?_⟩⟩⟩
  · rw [Linear.comp_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rw [Linear.smul_comp, ← hd, hdc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

open Classical in
/-- If some family splits the category, then the sums of the composition maps of any complete
system of pairwise non-isomorphic objects with scalar endomorphisms are bijective. -/
theorem bijective_of_complete (h0 : ∀ j, 𝟙 (S j) ≠ 0)
    (hbij : ∀ X Y : C, Function.Bijective
      (DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)))
    {J' : Type*} {S' : J' → C} (hs : ∀ j, Function.Bijective (algebraMap k (End (S' j))))
    (hinj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hc : ∀ X : C, Function.Bijective (algebraMap k (End X)) → ∃ j, Nonempty (X ≅ S' j))
    (X Y : C) :
    Function.Bijective
      (DirectSum.toModule k J' (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S' j) Y)) := by
  have hsS := bijective_algebraMap_end h0 hbij
  have hdS := exists_sum_comp_eq_id hbij
  refine bijective_of_orthogonal hs (fun i j hij g => ?_) (fun X => ?_) X Y
  · obtain ⟨i₀, ⟨ei⟩⟩ := exists_iso hsS hdS (hs i)
    obtain ⟨j₀, ⟨ej⟩⟩ := exists_iso hsS hdS (hs j)
    have hne : i₀ ≠ j₀ := by
      rintro rfl
      exact hij (hinj i j ⟨ei ≪≫ ej.symm⟩)
    have hz := eq_zero_of_ne h0 hbij hne (ei.inv ≫ g ≫ ej.hom)
    have h1 : ei.hom ≫ (ei.inv ≫ g ≫ ej.hom) ≫ ej.inv = g := by simp
    rw [← h1, hz, Limits.zero_comp, Limits.comp_zero]
  · obtain ⟨n, a, ha⟩ := hdS X
    choose τ hτ using fun m => hc (S (a m).1) (hsS (a m).1)
    let e := fun m => (hτ m).some
    refine ⟨n, fun m => ⟨τ m, (a m).2.1 ≫ (e m).hom, (e m).inv ≫ (a m).2.2⟩, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact ha

section Dimension

/-- The space of morphisms between two members of a family with scalar endomorphisms and
without non-zero morphisms between distinct members has dimension one when the members coincide
and zero otherwise. -/
theorem finrank_hom_of_orthogonal [DecidableEq J]
    (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0) (i j : J) :
    Module.finrank k (S i ⟶ S j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact (bijective_algebraMap_end_iff_finrank (S i)).1 (hs i)
  · have : Subsingleton (S i ⟶ S j) := ⟨fun f g => by rw [ho i j h f, ho i j h g]⟩
    exact Module.finrank_zero_of_subsingleton

/-- Let the identity of `Y` be a sum of composites `p m ≫ q m` through members of a family with
scalar endomorphisms and without non-zero morphisms between distinct members, and let `c m` be
the scalar with `q m ≫ p m = c m • 𝟙`.  Then the dimension of the space of morphisms from a
member `S j₀` to `Y` is, as an element of `k`, the sum of the `c m` over those `m` for which the
composite passes through `S j₀`. -/
theorem finrank_hom_eq_sum [DecidableEq J] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    {Y : C} {n : ℕ} (a : Fin n → Σ j, (Y ⟶ S j) × (S j ⟶ Y))
    (ha : ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 Y) (c : Fin n → k)
    (hc : ∀ m, c m • 𝟙 (S (a m).1) = (a m).2.2 ≫ (a m).2.1) (j₀ : J) :
    (Module.finrank k (S j₀ ⟶ Y) : k) = ∑ m, if (a m).1 = j₀ then c m else 0 := by
  rw [← LinearMap.trace_id k (S j₀ ⟶ Y)]
  have hid : (LinearMap.id : (S j₀ ⟶ Y) →ₗ[k] (S j₀ ⟶ Y)) =
      ∑ m, Linear.rightComp k (S j₀) (a m).2.2 ∘ₗ Linear.rightComp k (S j₀) (a m).2.1 := by
    ext f
    simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      Linear.rightComp_apply]
    conv_lhs => rw [← Category.comp_id f, ← ha, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun m _ => (Category.assoc _ _ _).symm
  rw [hid, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.trace_comp_comm']
  have hcm : Linear.rightComp k (S j₀) (a m).2.1 ∘ₗ Linear.rightComp k (S j₀) (a m).2.2 =
      c m • LinearMap.id := by
    ext g
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    rw [Category.assoc, ← hc m, Linear.comp_smul, Category.comp_id]
  rw [hcm, map_smul, LinearMap.trace_id, finrank_hom_of_orthogonal hs ho, smul_eq_mul]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- For an additive, homogeneous and cyclic family `t` of functions on the endomorphisms of the
objects, and a family `S` with scalar endomorphisms and without non-zero morphisms between
distinct members, the value of `t` on the identity of an object `Y` whose identity is a finite
sum of composites through members is the sum over the members `S j` of the value on the
identity of `S j` times the dimension of the space of morphisms from `S j` to `Y`. -/
theorem apply_id_eq_finsum [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (hs : ∀ j, Function.Bijective (algebraMap k (End (S j))))
    (ho : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)
    (t : ∀ X : C, (X ⟶ X) → k) (hadd : ∀ (X : C) (f g : X ⟶ X), t X (f + g) = t X f + t X g)
    (hsmul : ∀ (X : C) (b : k) (f : X ⟶ X), t X (b • f) = b * t X f)
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), t X (f ≫ g) = t Y (g ≫ f)) {Y : C}
    (hd : ∃ (n : ℕ) (a : Fin n → Σ j, (Y ⟶ S j) × (S j ⟶ Y)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 Y) :
    t Y (𝟙 Y) = ∑ᶠ j, t (S j) (𝟙 (S j)) * (Module.finrank k (S j ⟶ Y) : k) := by
  classical
  obtain ⟨n, a, ha⟩ := hd
  choose c hc using fun m => TensorCat.exists_smul_id_eq (hs (a m).1) ((a m).2.2 ≫ (a m).2.1)
  have hsum : ∀ (X : C) (s : Finset (Fin n)) (f : Fin n → (X ⟶ X)),
      t X (∑ m ∈ s, f m) = ∑ m ∈ s, t X (f m) := fun X s f =>
    map_sum (AddMonoidHom.mk' (t X) (hadd X)) f s
  have h1 : t Y (𝟙 Y) = ∑ m, c m * t (S (a m).1) (𝟙 (S (a m).1)) := by
    rw [← ha, hsum]
    exact Finset.sum_congr rfl fun m _ => by rw [hcyc, ← hc m, hsmul]
  have h2 : ∀ j, t (S j) (𝟙 (S j)) * (Module.finrank k (S j ⟶ Y) : k) =
      ∑ m, if (a m).1 = j then c m * t (S (a m).1) (𝟙 (S (a m).1)) else 0 := fun j => by
    rw [finrank_hom_eq_sum hs ho a ha c hc j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]
  rw [h1, finsum_congr h2, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [finsum_eq_single _ (a m).1 fun j hj => if_neg (Ne.symm hj), if_pos rfl]
  · intro m _
    refine (Set.finite_singleton (a m).1).subset fun j hj => ?_
    by_contra hne
    exact hj (if_neg fun h => hne h.symm)

end Dimension

end Splitting

end CategoryTheory
