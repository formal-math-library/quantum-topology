/-
Vector spaces graded by the integers: a linear monoidal category with infinitely many simple
objects.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Graded vector spaces

Vector spaces over a field `k` graded by the integers are Mathlib's
`GradedObject ℤ (ModuleCat k)`; morphisms are the families of linear maps that preserve the
degree. Mathlib's monoidal structure on graded objects applies: the tensor product is
`(X ⊗ Y)ₙ = ⨁_{i + j = n} Xᵢ ⊗ Yⱼ`, and the unit is `k` in degree `0`. Morphisms are added
and multiplied by scalars degree by degree.

The lines `PrTensorLemmas.gradedLine k n`, with `k` in degree `n` and zero elsewhere, are
simple and pairwise non-isomorphic, so no finite list of simple objects contains an isomorphic
copy of each simple object.
-/

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace PrTensorLemmas

section Graded

variable {β : Type*} {C : Type*} [Category C] [Preadditive C]

/-- Graded objects of a preadditive category form a preadditive category: morphisms are added
degree by degree. Not a global instance: a file that needs it makes it a local instance. -/
@[instance_reducible]
def gradedObjectPreadditive : Preadditive (GradedObject β C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp X Y Z f g h := by
    funext i
    exact Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add X Y Z f g h := by
    funext i
    exact Preadditive.comp_add _ _ _ (f i) (g i) (h i)

attribute [local instance] gradedObjectPreadditive in
/-- Graded objects of a linear category form a linear category: morphisms are multiplied by
scalars degree by degree. Not a global instance: a file that needs it makes it a local
instance. -/
@[instance_reducible]
def gradedObjectLinear (R : Type*) [Semiring R] [Linear R C] :
    @Linear R _ (GradedObject β C) _ gradedObjectPreadditive where
  homModule X Y := inferInstanceAs (Module R (∀ i, X i ⟶ Y i))
  smul_comp X Y Z r f g := by
    funext i
    exact Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul X Y Z f r g := by
    funext i
    exact Linear.comp_smul _ _ _ (f i) r (g i)

end Graded

section GradedVect

variable (k : Type u) [Field k]

/-- Tensoring on the left with a vector space preserves countable colimits; Mathlib's monoidal
structure on graded objects asks for this instance. -/
instance preservesColimits_curriedTensor_obj (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{u} k)).obj X) :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0} (tensorLeft X))

/-- Tensoring on the right with a vector space preserves countable colimits; Mathlib's monoidal
structure on graded objects asks for this instance. -/
instance preservesColimits_curriedTensor_flip_obj (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{u} k)).flip.obj X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

variable {k}

/-- A monomorphism of graded vector spaces is injective in each degree. -/
theorem injective_of_mono_gradedObject {Y Z : GradedObject ℤ (ModuleCat.{u} k)} (f : Y ⟶ Z)
    [Mono f] (j : ℤ) : Function.Injective (f j).hom := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton k (Y j) v)
    (LinearMap.ker_eq_bot.2 (fun a b hab => by
      have h1 : (a - b) • v = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.2 hab
      rcases smul_eq_zero.1 h1 with h2 | h2
      · exact sub_eq_zero.1 h2
      · exact absurd h2 hne))
  have hlv : l v = 1 := by
    have := congrArg (fun g => g (1 : k)) hl
    simpa using this
  let φ : Y j ⟶ Y j := ModuleCat.ofHom (LinearMap.toSpanSingleton k (Y j) v ∘ₗ l)
  let E : Y ⟶ Y := Function.update (0 : Y ⟶ Y) j φ
  have hE : E ≫ f = (0 : Y ⟶ Y) ≫ f := by
    funext i
    by_cases hi : i = j
    · subst hi
      change E i ≫ f i = (0 : Y i ⟶ Y i) ≫ f i
      rw [show E i = φ from Function.update_self _ _ _, zero_comp]
      ext w
      change (f i).hom (l w • v) = 0
      rw [map_smul, hv, smul_zero]
    · change E i ≫ f i = (0 : Y i ⟶ Y i) ≫ f i
      rw [show E i = 0 from Function.update_of_ne hi _ _]
  have hE0 : E = 0 := (cancel_mono f).1 hE
  have hφ : φ = 0 := by
    have := congrFun hE0 j
    rwa [show E j = φ from Function.update_self _ _ _] at this
  have : φ.hom v = 0 := by rw [hφ]; rfl
  apply hne
  have h3 : φ.hom v = l v • v := rfl
  rw [h3, hlv, one_smul] at this
  exact this

variable (k)

/-- The graded vector space with the ground field in degree `n` and zero in the other
degrees. -/
def gradedLine (n : ℤ) : GradedObject ℤ (ModuleCat.{u} k) :=
  fun i => ModuleCat.of k (PLift (i = n) → k)

/-- The graded line is zero outside its degree. -/
theorem subsingleton_gradedLine {n i : ℤ} (h : i ≠ n) : Subsingleton (gradedLine k n i) :=
  have : IsEmpty (PLift (i = n)) := ⟨fun h' => h h'.down⟩
  inferInstanceAs (Subsingleton (PLift (i = n) → k))

/-- The graded line is one-dimensional in its degree. -/
theorem finrank_gradedLine (n : ℤ) : Module.finrank k (gradedLine k n n) = 1 := by
  have : Unique (PLift (n = n)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
  exact (LinearEquiv.funUnique (PLift (n = n)) k k).finrank_eq.trans (Module.finrank_self k)

/-- The graded lines are simple objects of the category of graded vector spaces. -/
theorem simple_gradedLine (n : ℤ) : Simple (gradedLine k n) := by
  have hnt : Nontrivial (gradedLine k n n) :=
    Module.nontrivial_of_finrank_pos (R := k) (by rw [finrank_gradedLine]; exact one_pos)
  have hsimple : IsSimpleModule k (gradedLine k n n) :=
    isSimpleModule_iff_finrank_eq_one.2 (finrank_gradedLine k n)
  refine ⟨fun {Y} f hf => ⟨fun hiso h0 => ?_, fun hne => ?_⟩⟩
  · -- an isomorphism onto the line is not zero
    have h1 : IsIso (f n) := inferInstance
    have h2 : Function.Bijective (f n).hom :=
      (ConcreteCategory.isIso_iff_bijective (f n)).1 h1
    obtain ⟨x, hx⟩ := exists_ne (0 : gradedLine k n n)
    obtain ⟨y, hy⟩ := h2.2 x
    apply hx
    rw [← hy, h0]
    rfl
  · -- a non-zero monomorphism into the line is an isomorphism
    have hinj : ∀ j, Function.Injective (f j).hom := injective_of_mono_gradedObject f
    have hsub : ∀ j, j ≠ n → Subsingleton (Y j) := fun j hj =>
      have := subsingleton_gradedLine k hj
      (hinj j).subsingleton
    have hn : (f n).hom ≠ 0 := by
      intro h0
      apply hne
      funext j
      by_cases hj : j = n
      · subst hj
        exact ModuleCat.hom_ext h0
      · have := subsingleton_gradedLine k hj
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
    have hsurj : ∀ j, Function.Surjective (f j).hom := fun j => by
      by_cases hj : j = n
      · subst hj
        exact (LinearMap.surjective_or_eq_zero (f j).hom).resolve_right hn
      · have := subsingleton_gradedLine k hj
        exact fun y => ⟨0, Subsingleton.elim _ _⟩
    have : ∀ j, IsIso (f j) := fun j =>
      (ConcreteCategory.isIso_iff_bijective (f j)).2 ⟨hinj j, hsurj j⟩
    exact GradedObject.isIso_of_isIso_apply f

/-- Graded lines in different degrees are not isomorphic. -/
theorem eq_of_iso_gradedLine {m n : ℤ} (e : gradedLine k m ≅ gradedLine k n) : m = n := by
  by_contra h
  have h1 : IsIso (e.hom m) := inferInstance
  have h2 : Function.Bijective (e.hom m).hom :=
    (ConcreteCategory.isIso_iff_bijective (e.hom m)).1 h1
  have hsub : Subsingleton (gradedLine k n m) := subsingleton_gradedLine k h
  have hsub' : Subsingleton (gradedLine k m m) := h2.1.subsingleton
  have hnt : Nontrivial (gradedLine k m m) :=
    Module.nontrivial_of_finrank_pos (R := k) (by rw [finrank_gradedLine]; exact one_pos)
  exact not_subsingleton _ hsub'

/-- No finite list of simple graded vector spaces contains an isomorphic copy of each simple
graded vector space: the lines in the different degrees are simple and pairwise
non-isomorphic. -/
theorem not_exists_fin_simple_gradedObject_int :
    ¬ ∃ (n : ℕ) (S : Fin n → GradedObject ℤ (ModuleCat.{u} k)),
      (∀ i, Simple (S i)) ∧
        ∀ X : GradedObject ℤ (ModuleCat.{u} k), Simple X → ∃ i, Nonempty (X ≅ S i) := by
  rintro ⟨n, S, -, h⟩
  choose i hi using fun m : ℤ => h (gradedLine k m) (simple_gradedLine k m)
  obtain ⟨m, m', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite i
  obtain ⟨e⟩ := hi m
  obtain ⟨e'⟩ := hi m'
  exact hne (eq_of_iso_gradedLine k (e ≪≫ eqToIso (by rw [heq]) ≪≫ e'.symm))

end GradedVect
end PrTensorLemmas
