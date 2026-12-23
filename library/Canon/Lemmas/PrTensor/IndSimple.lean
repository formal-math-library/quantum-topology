/-
Simple objects of a category generated under colimits by a full subcategory whose objects are
finite direct sums of simple objects; families of vector spaces indexed by the natural numbers.
-/
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Simple objects of an ind-completion of a semisimple category

Let `I : M₀ ⥤ M` be a fully faithful additive functor such that every object of `M₀` is a finite
direct sum of simple objects and every object of `M` is a colimit of values of `I`.

* `exists_section_of_isBilimit_simple`: a non-zero morphism from a finite direct sum of simple
  objects to a simple object has a section.
* `exists_comp_eq_id_of_ne_zero`: a non-zero morphism to the image `I S` of a simple object has
  a right inverse.
* `simple_obj_of_simple`: `I` sends simple objects to simple objects.
* `exists_simple_iso_obj`: every simple object of `M` is the image of a simple object of `M₀`.
* `exists_fin_simple_of_ind`: if `M₀` has finitely many simple objects up to isomorphism, so
  has `M`.

## Families of vector spaces indexed by the natural numbers

In the category `Discrete ℕ ⥤ ModuleCat k` of families of vector spaces indexed by `ℕ` the
families `delta k n`, with the ground field at `n` and zero elsewhere, are simple and pairwise
not isomorphic (`simple_delta`, `eq_of_delta_iso`): the category has infinitely many simple
objects up to isomorphism (`not_exists_fin_simple_functor_discrete_nat`).
-/

open CategoryTheory CategoryTheory.Limits

universe w v₀ u₀ v u

namespace PrTensorLemmas

section Section

variable {C : Type u₀} [Category.{v₀} C] [Preadditive C] [HasKernels C]

/-- A non-zero morphism from a finite direct sum of simple objects to a simple object has a
section. -/
theorem exists_section_of_isBilimit_simple {n : ℕ} {T : Fin n → C} (b : Bicone T)
    (hb : b.IsBilimit) (hT : ∀ i, Simple (T i)) {B S : C} [Simple S] (e : B ≅ b.pt)
    (t : B ⟶ S) (ht : t ≠ 0) : ∃ s : S ⟶ B, s ≫ t = 𝟙 S := by
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.inv ≫ t ≠ 0 := by
    by_contra h
    push Not at h
    refine ht ?_
    have h0 : e.inv ≫ t = 0 := hb.isColimit.hom_ext fun j => by simpa using h j.as
    rw [← cancel_epi e.inv, h0, comp_zero]
  have := hT i
  have := isIso_of_hom_simple hi
  exact ⟨inv (b.ι i ≫ e.inv ≫ t) ≫ b.ι i ≫ e.inv, by simp⟩

end Section

section Ind

variable {M₀ : Type u₀} [Category.{v₀} M₀] [Preadditive M₀] [HasKernels M₀]
  {M : Type u} [Category.{v} M] [Preadditive M] (I : M₀ ⥤ M) [I.Full] [I.Faithful]
  [I.Additive]
  (hss : ∀ B : M₀, ∃ (n : ℕ) (T : Fin n → M₀) (b : Bicone T),
    (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (B ≅ b.pt))
  (hI : ∀ Y : M, ∃ (J : Type w) (_ : SmallCategory J) (F : J ⥤ M₀) (c : Cocone (F ⋙ I)),
    Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y))

include hss hI

omit [I.Faithful] in
/-- A non-zero morphism to the image of a simple object has a right inverse: it is non-zero
on a generator, which is a finite direct sum of simple objects. -/
theorem exists_comp_eq_id_of_ne_zero {S : M₀} [Simple S] {Z : M} (f : Z ⟶ I.obj S)
    (hf : f ≠ 0) : ∃ r : I.obj S ⟶ Z, r ≫ f = 𝟙 (I.obj S) := by
  obtain ⟨J, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI Z
  obtain ⟨j, hj⟩ : ∃ j, c.ι.app j ≫ e.hom ≫ f ≠ 0 := by
    by_contra h
    push Not at h
    refine hf ?_
    have h0 : e.hom ≫ f = 0 := hc.hom_ext fun j => by simpa using h j
    rw [← cancel_epi e.hom, h0, comp_zero]
  obtain ⟨t, ht⟩ := I.map_surjective (c.ι.app j ≫ e.hom ≫ f)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hj (by rw [← ht, I.map_zero])
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e'⟩⟩ := hss (F.obj j)
  obtain ⟨s, hs⟩ := exists_section_of_isBilimit_simple b hb hT e' t ht0
  exact ⟨I.map s ≫ c.ι.app j ≫ e.hom, by
    rw [Category.assoc, Category.assoc, ← ht, ← I.map_comp, hs, I.map_id]⟩

/-- The image of a simple object is simple. -/
theorem simple_obj_of_simple (S : M₀) [Simple S] : Simple (I.obj S) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have h1 : 𝟙 (I.obj S) = 0 := by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ I.obj S), comp_zero]
      have h2 : I.map (𝟙 S) = I.map 0 := by rw [I.map_id, I.map_zero, h1]
      exact id_nonzero S (I.map_injective h2)
    · intro hf
      obtain ⟨r, hr⟩ := exists_comp_eq_id_of_ne_zero I hss hI f hf
      have : IsSplitEpi f := ⟨⟨r, hr⟩⟩
      exact isIso_of_mono_of_isSplitEpi f

omit [I.Faithful] in
/-- A non-zero morphism out of the image of a simple object is a monomorphism. -/
theorem mono_of_ne_zero {S : M₀} [Simple S] {X : M} (h : I.obj S ⟶ X) (hh : h ≠ 0) : Mono h :=
  Preadditive.mono_of_cancel_zero _ fun {Z} f hf => by
    by_contra hf0
    obtain ⟨r, hr⟩ := exists_comp_eq_id_of_ne_zero I hss hI f hf0
    exact hh (by rw [← Category.id_comp h, ← hr, Category.assoc, hf, comp_zero])

omit [I.Faithful] in
/-- Every simple object is isomorphic to the image of a simple object. -/
theorem exists_simple_iso_obj (X : M) [Simple X] :
    ∃ S : M₀, Simple S ∧ Nonempty (X ≅ I.obj S) := by
  obtain ⟨J, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI X
  obtain ⟨j, hj⟩ : ∃ j, c.ι.app j ≫ e.hom ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : e.hom = 0 := hc.hom_ext fun j => by simpa using h j
    exact id_nonzero X (by rw [← e.inv_hom_id, h0, comp_zero])
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e'⟩⟩ := hss (F.obj j)
  obtain ⟨i, hi⟩ : ∃ i, I.map (b.ι i ≫ e'.inv) ≫ c.ι.app j ≫ e.hom ≠ 0 := by
    by_contra h
    push Not at h
    refine hj ?_
    have h2 : I.map e'.inv ≫ c.ι.app j ≫ e.hom = 0 := by
      rw [← Category.id_comp (I.map e'.inv ≫ c.ι.app j ≫ e.hom), ← I.map_id,
        ← IsBilimit.total hb, I.map_sum, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := h i
      rw [I.map_comp, Category.assoc] at hi
      rw [I.map_comp, Category.assoc, hi, comp_zero]
    have h3 : c.ι.app j ≫ e.hom = I.map e'.hom ≫ I.map e'.inv ≫ c.ι.app j ≫ e.hom := by
      rw [← I.map_comp_assoc, e'.hom_inv_id, I.map_id]
      exact (Category.id_comp _).symm
    rw [h3, h2, comp_zero]
  have := hT i
  have := mono_of_ne_zero I hss hI _ hi
  have := (Simple.mono_isIso_iff_nonzero (I.map (b.ι i ≫ e'.inv) ≫ c.ι.app j ≫ e.hom)).2 hi
  exact ⟨T i, hT i, ⟨(asIso (I.map (b.ι i ≫ e'.inv) ≫ c.ι.app j ≫ e.hom)).symm⟩⟩

/-- If the generators have finitely many simple objects up to isomorphism, then so has the
whole category: the simple objects are the images of the simple generators. -/
theorem exists_fin_simple_of_ind
    (hfin : ∃ (n : ℕ) (S : Fin n → M₀),
      (∀ i, Simple (S i)) ∧ ∀ X : M₀, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    ∃ (n : ℕ) (S : Fin n → M),
      (∀ i, Simple (S i)) ∧ ∀ X : M, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨n, S, hS, hall⟩ := hfin
  refine ⟨n, fun i => I.obj (S i), fun i => ?_, fun X hX => ?_⟩
  · have := hS i
    exact simple_obj_of_simple I hss hI (S i)
  · obtain ⟨S', hS', ⟨e⟩⟩ := exists_simple_iso_obj I hss hI X
    obtain ⟨i, ⟨e'⟩⟩ := hall S' hS'
    exact ⟨i, ⟨e ≪≫ I.mapIso e'⟩⟩

end Ind

section Families

variable (k : Type u) [Field k]

/-- The family of vector spaces indexed by `ℕ` with the ground field at the index `n` and the
zero space at the other indices. At the index `m` it is the space of functions from the proofs
of `m = n` to `k`. -/
noncomputable def delta (n : ℕ) : Discrete ℕ ⥤ ModuleCat.{u} k :=
  Discrete.functor fun m => ModuleCat.of k (PLift (m = n) → k)

/-- The family `delta k n` is zero at every index other than `n`. -/
theorem isZero_delta_obj {n : ℕ} {m : Discrete ℕ} (h : m.as ≠ n) :
    IsZero ((delta k n).obj m) :=
  have : IsEmpty (PLift (m.as = n)) := ⟨fun p => h p.down⟩
  ModuleCat.isZero_of_subsingleton (ModuleCat.of k (PLift (m.as = n) → k))

/-- The family `delta k n` is the ground field, a simple object, at the index `n`. -/
theorem simple_delta_obj (n : ℕ) : Simple ((delta k n).obj ⟨n⟩) := by
  have : Unique (PLift (n = n)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
  refine simple_of_finrank_eq_one (k := k) (V := ModuleCat.of k (PLift (n = n) → k)) ?_
  rw [(LinearEquiv.funUnique (PLift (n = n)) k k).finrank_eq, Module.finrank_self]

/-- The family `delta k n` is a simple object of the category of families of vector spaces
indexed by `ℕ`. -/
theorem simple_delta (n : ℕ) : Simple (delta k n) where
  mono_isIso_iff_nonzero {Y} f _ := by
    have hmono : ∀ m, Mono (f.app m) := (NatTrans.mono_iff_mono_app f).1 inferInstance
    have hs := simple_delta_obj k n
    constructor
    · intro _ h0
      have h1 : f.app ⟨n⟩ ≠ 0 := (Simple.mono_isIso_iff_nonzero (f.app ⟨n⟩)).1 inferInstance
      exact h1 (by rw [h0]; rfl)
    · intro hf
      have h1 : f.app ⟨n⟩ ≠ 0 := by
        intro h0
        refine hf ?_
        ext m : 2
        by_cases hm : m.as = n
        · obtain ⟨m⟩ := m
          obtain rfl : m = n := hm
          exact h0
        · exact (isZero_delta_obj k hm).eq_of_tgt _ _
      have h2 : ∀ m, IsIso (f.app m) := by
        intro m
        by_cases hm : m.as = n
        · obtain ⟨m⟩ := m
          obtain rfl : m = n := hm
          exact (Simple.mono_isIso_iff_nonzero (f.app ⟨m⟩)).2 h1
        · have hY : IsZero (Y.obj m) := IsZero.of_mono (f.app m) (isZero_delta_obj k hm)
          exact ⟨⟨0, hY.eq_of_src _ _, (isZero_delta_obj k hm).eq_of_src _ _⟩⟩
      exact NatIso.isIso_of_isIso_app f

/-- The families `delta k m` and `delta k n` are isomorphic only for `m = n`. -/
theorem eq_of_delta_iso {m n : ℕ} (e : delta k m ≅ delta k n) : m = n := by
  by_contra h
  have := simple_delta_obj k m
  exact Simple.not_isZero ((delta k m).obj ⟨m⟩)
    ((isZero_delta_obj k (m := ⟨m⟩) h).of_iso (e.app ⟨m⟩))

/-- The category of families of vector spaces indexed by `ℕ` has infinitely many simple
objects up to isomorphism: no finite list of simple objects contains an isomorphic copy of
each simple object. -/
theorem not_exists_fin_simple_functor_discrete_nat :
    ¬ ∃ (N : ℕ) (S : Fin N → (Discrete ℕ ⥤ ModuleCat.{u} k)), (∀ i, Simple (S i)) ∧
      ∀ X : Discrete ℕ ⥤ ModuleCat.{u} k, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  rintro ⟨N, S, -, hS⟩
  choose φ hφ using fun n => hS (delta k n) (simple_delta k n)
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite φ
  obtain ⟨e⟩ := hφ m
  obtain ⟨e'⟩ := hφ n
  exact hmn (eq_of_delta_iso k (e ≪≫ eqToIso (by rw [h]) ≪≫ e'.symm))

end Families

end PrTensorLemmas
