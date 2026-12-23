/-
Composition multiplicities along a family of pairwise non-isomorphic simple objects.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.CompositionMultiplicity
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Composition multiplicities along a family of simple objects

Let `X : I → C` be a family of pairwise non-isomorphic objects of an abelian category and `Y`
an object with a Jordan–Hölder series.

* `CategoryTheory.Abelian.compositionMultiplicity_of_iso_simple`: the multiplicities in an
  object isomorphic to a simple object.
* `CategoryTheory.Abelian.finite_support_compositionMultiplicity`: only finitely many members
  of the family have a non-zero multiplicity in `Y`.
* `CategoryTheory.Abelian.map_eq_finsum_compositionMultiplicity_nsmul`: if every simple object
  is isomorphic to a member of the family, a function `m` on objects that is additive on short
  exact sequences satisfies `m Y = ∑ᶠ i, [Y : X i] • m (X i)`.
* `CategoryTheory.Abelian.finsum_compositionMultiplicity`: under the same hypothesis the
  multiplicities `[Y : X i]` add up to the number of steps of a Jordan–Hölder series of `Y`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w w' v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {A : Type w} [AddCommMonoid A]

/-- The weight of a weighted Jordan–Hölder series depends only on the values of the weight
function on the simple objects. -/
theorem CompositionValue.congr_simple {φ ψ : C → A} (h : ∀ S : C, Simple S → φ S = ψ S) {X : C}
    {a : A} (ha : CompositionValue φ X a) : CompositionValue ψ X a := by
  induction ha with
  | zero X hX => exact CompositionValue.zero X hX
  | step i p w hi hp _ hZ ih =>
    rw [h _ hZ]
    exact CompositionValue.step i p w hi hp ih hZ

/-- An additive map carries a weighted Jordan–Hölder series to a weighted Jordan–Hölder
series: the weight function is composed with the map, and the weight is its image. -/
theorem CompositionValue.map {B : Type w'} [AddCommMonoid B] (f : A →+ B) {φ : C → A} {X : C}
    {a : A} (ha : CompositionValue φ X a) : CompositionValue (fun S => f (φ S)) X (f a) := by
  induction ha with
  | zero X hX =>
    rw [map_zero]
    exact CompositionValue.zero X hX
  | step i p w hi hp _ hZ ih =>
    rw [map_add]
    exact CompositionValue.step i p w hi hp ih hZ

end ZeroMorphisms

end TensorCat

namespace CategoryTheory.Abelian

open Limits TensorCat

universe w w' v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A function on objects that is additive on short exact sequences takes on an object with a
weighted Jordan–Hölder series, weighted by the function itself, the weight of the series. -/
theorem eq_of_compositionValue_of_shortExact {B : Type w'} [AddCancelCommMonoid B] (m : C → B)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃) {Y : C} {b : B}
    (h : CompositionValue m Y b) : m Y = b := by
  induction h with
  | zero X hX => exact AdditiveOnShortExact.map_isZero m hadd hX
  | @step X Y Z a i p w hi hp _ hZ ih =>
    have hepi : Epi p := epi_of_step i p w hp
    obtain ⟨hp⟩ := hp
    have hS : (ShortComplex.mk i p w).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hp) hi hepi
    rw [← ih]
    exact hadd _ hS

/-- For an object `X` isomorphic to a simple object `S`, `[X : Y]` is `1` when `S` is isomorphic
to `Y` and `0` otherwise. -/
theorem compositionMultiplicity_of_iso_simple {X S : C} [Simple S] (e : X ≅ S) (Y : C) :
    compositionMultiplicity X Y = isoIndicator Y S :=
  compositionMultiplicity_eq_of_compositionValue
    ((CompositionValue.of_simple (isoIndicator Y) S).of_iso e.symm)

variable {I : Type w} (X : I → C)

omit [Abelian C] in
/-- At most one member of a family of pairwise non-isomorphic objects is isomorphic to a given
object. -/
theorem subsingleton_setOf_nonempty_iso (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j) (S : C) :
    {i | Nonempty (S ≅ X i)}.Subsingleton :=
  fun i ⟨e⟩ j ⟨f⟩ => hinj i j ⟨e.symm ≪≫ f⟩

/-- For a family `X` of pairwise non-isomorphic objects and an object `S`: the finitely
supported function on the index set whose value at `i` is `1` when `S` is isomorphic to `X i`
and `0` otherwise. -/
noncomputable def isoIndicatorFinsupp (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j) (S : C) :
    I →₀ ℕ :=
  Finsupp.ofSupportFinite (fun i => isoIndicator (X i) S)
    ((subsingleton_setOf_nonempty_iso X hinj S).finite.subset fun i hi => by
      classical
      by_contra h
      exact hi (if_neg h))

omit [Abelian C] in
/-- The value of `isoIndicatorFinsupp X hinj S` at an index `i` is `isoIndicator (X i) S`. -/
theorem isoIndicatorFinsupp_apply (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j) (S : C) (i : I) :
    isoIndicatorFinsupp X hinj S i = isoIndicator (X i) S :=
  rfl

omit [Abelian C] in
/-- On an object isomorphic to the member `X i`, the indicator function of the family is the
basis vector at `i`. -/
theorem isoIndicatorFinsupp_eq_single (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j) {S : C} {i : I}
    (e : S ≅ X i) : isoIndicatorFinsupp X hinj S = Finsupp.single i 1 := by
  classical
  ext j
  rw [isoIndicatorFinsupp_apply, Finsupp.single_apply, isoIndicator]
  exact if_congr ⟨fun ⟨f⟩ => hinj i j ⟨e.symm ≪≫ f⟩, fun h => h ▸ ⟨e⟩⟩ rfl rfl

/-- An object `Y` with a Jordan–Hölder series has a weighted series for the indicator function
of a family of pairwise non-isomorphic objects; its weight is the family of multiplicities
`[Y : X i]`. -/
theorem exists_compositionValue_isoIndicatorFinsupp (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    {Y : C} (hY : ∃ s : RelSeries (simpleQuotient Y), IsJordanHolderSeries s) :
    ∃ a : I →₀ ℕ, CompositionValue (isoIndicatorFinsupp X hinj) Y a ∧
      ∀ i, a i = compositionMultiplicity Y (X i) := by
  obtain ⟨s, hs⟩ := hY
  refine ⟨_, hs.compositionValue (isoIndicatorFinsupp X hinj), fun i => ?_⟩
  exact (compositionMultiplicity_eq_of_compositionValue
    ((hs.compositionValue (isoIndicatorFinsupp X hinj)).map (Finsupp.applyAddHom i))).symm

/-- Only finitely many members of a family of pairwise non-isomorphic objects have a non-zero
multiplicity in a given object. -/
theorem finite_support_compositionMultiplicity (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (Y : C) : (Function.support fun i => compositionMultiplicity Y (X i)).Finite := by
  by_cases hY : ∃ s : RelSeries (simpleQuotient Y), IsJordanHolderSeries s
  · obtain ⟨a, -, ha⟩ := exists_compositionValue_isoIndicatorFinsupp X hinj hY
    have h : (fun i => compositionMultiplicity Y (X i)) = a := funext fun i => (ha i).symm
    rw [h]
    exact a.hasFiniteSupport
  · have h : (fun i => compositionMultiplicity Y (X i)) = 0 :=
      funext fun i => compositionMultiplicity_of_not_exists hY (X i)
    rw [h, Function.support_zero]
    exact Set.finite_empty

/-- Let `X` be a family of pairwise non-isomorphic objects such that every simple object is
isomorphic to a member. A function `m` on objects that is additive on short exact sequences
takes on an object `Y` with a Jordan–Hölder series the value `∑ᶠ i, [Y : X i] • m (X i)`. -/
theorem map_eq_finsum_compositionMultiplicity_nsmul {B : Type w'} [AddCancelCommMonoid B]
    (m : C → B) (hadd : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) {Y : C}
    (hY : ∃ s : RelSeries (simpleQuotient Y), IsJordanHolderSeries s) :
    m Y = ∑ᶠ i, compositionMultiplicity Y (X i) • m (X i) := by
  obtain ⟨a, hval, ha⟩ := exists_compositionValue_isoIndicatorFinsupp X hinj hY
  let F : (I →₀ ℕ) →+ B := Finsupp.liftAddHom fun i => multiplesHom B (m (X i))
  have hF : ∀ S : C, Simple S → F (isoIndicatorFinsupp X hinj S) = m S := by
    intro S hS
    obtain ⟨i, ⟨e⟩⟩ := hsurj S hS
    rw [isoIndicatorFinsupp_eq_single X hinj e, Finsupp.liftAddHom_apply_single,
      multiplesHom_apply, one_nsmul]
    exact (AdditiveOnShortExact.map_iso m hadd e).symm
  have h1 : m Y = F a :=
    eq_of_compositionValue_of_shortExact m hadd ((hval.map F).congr_simple hF)
  have h2 : F a = ∑ i ∈ a.support, a i • m (X i) := by
    rw [Finsupp.liftAddHom_apply, Finsupp.sum]
    rfl
  have h3 : ∑ᶠ i, a i • m (X i) = ∑ i ∈ a.support, a i • m (X i) := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    exact hi (show a i • m (X i) = 0 by rw [h0, zero_nsmul])
  rw [h1, h2, ← h3]
  exact finsum_congr fun i => by rw [ha i]

/-- Let `X` be a family of pairwise non-isomorphic objects such that every simple object is
isomorphic to a member. The multiplicities `[Y : X i]` add up to the number of steps of any
Jordan–Hölder series of `Y`. -/
theorem finsum_compositionMultiplicity (hinj : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hsurj : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i)) {Y : C}
    {s : RelSeries (simpleQuotient Y)} (hs : IsJordanHolderSeries s) :
    ∑ᶠ i, compositionMultiplicity Y (X i) = s.length := by
  obtain ⟨a, hval, ha⟩ := exists_compositionValue_isoIndicatorFinsupp X hinj ⟨s, hs⟩
  let F : (I →₀ ℕ) →+ ℕ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℕ
  have hF : ∀ S : C, Simple S → F (isoIndicatorFinsupp X hinj S) = 1 := by
    intro S hS
    obtain ⟨i, ⟨e⟩⟩ := hsurj S hS
    rw [isoIndicatorFinsupp_eq_single X hinj e, Finsupp.liftAddHom_apply_single,
      AddMonoidHom.id_apply]
  have h1 : F a = s.length :=
    CompositionValue.length_unique ((hval.map F).congr_simple hF) hs.compositionValue_length
  have h2 : F a = ∑ i ∈ a.support, a i := by
    rw [Finsupp.liftAddHom_apply, Finsupp.sum]
    rfl
  have h3 : ∑ᶠ i, a i = ∑ i ∈ a.support, a i := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    exact hi
  rw [← h1, h2, ← h3]
  exact finsum_congr fun i => (ha i).symm

end CategoryTheory.Abelian
