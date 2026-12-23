/-
Finite direct sums of linear monoidal categories: families of objects, with all structure taken
member by member.
-/
import Canon.Lemmas.CategoryTheory.Abelian.Pi
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# Finite direct sums of linear monoidal categories

The direct sum of finitely many categories `D i` is the category `∀ i, D i` of families with one
object of each. Everything is taken member by member: morphisms, sums, scalars, the tensor product,
duals and twists.

* `TensorCat.FiniteSum.linear`, `TensorCat.FiniteSum.rightRigid`: scalars and duals.
* `TensorCat.FiniteSum.twist θ`: the automorphism of the identity functor with members `θ i`.
* `TensorCat.FiniteSum.simple_iff`: a family is simple exactly when one member is simple and the
  others are zero.
* `TensorCat.FiniteSum.isMultifusion`: a finite direct sum of multifusion categories is a
  multifusion category.
-/

universe w v u

namespace TensorCat.FiniteSum

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {ι : Type} (D : ι → Type u) [∀ i, Category.{v} (D i)]

attribute [local instance] PiAbelian.preadditive

section Structure

/-- Scalars act on a family of morphisms member by member. -/
@[implicit_reducible]
def linear (k : Type w) [Semiring k] [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] :
    Linear k (∀ i, D i) where
  homModule X Y := inferInstanceAs (Module k (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ r f g := funext fun i => Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul _ _ _ f r g := funext fun i => Linear.comp_smul _ _ _ (f i) r (g i)

variable [∀ i, MonoidalCategory (D i)]

/-- The right dual of a family consists of the right duals of its members. -/
@[implicit_reducible]
def rightRigid [∀ i, RightRigidCategory (D i)] : RightRigidCategory (∀ i, D i) where
  rightDual X :=
    { rightDual := fun i => (X i)ᘁ
      exact :=
        { coevaluation' := fun i => η_ (X i) (X i)ᘁ
          evaluation' := fun i => ε_ (X i) (X i)ᘁ
          coevaluation_evaluation' := funext fun i =>
            ExactPairing.coevaluation_evaluation (X i) (X i)ᘁ
          evaluation_coevaluation' := funext fun i =>
            ExactPairing.evaluation_coevaluation (X i) (X i)ᘁ } }

/-- The left dual of a family consists of the left duals of its members. -/
@[implicit_reducible]
def leftRigid [∀ i, LeftRigidCategory (D i)] : LeftRigidCategory (∀ i, D i) where
  leftDual X :=
    { leftDual := fun i => ᘁ(X i)
      exact :=
        { coevaluation' := fun i => η_ (ᘁ(X i)) (X i)
          evaluation' := fun i => ε_ (ᘁ(X i)) (X i)
          coevaluation_evaluation' := funext fun i =>
            ExactPairing.coevaluation_evaluation (ᘁ(X i)) (X i)
          evaluation_coevaluation' := funext fun i =>
            ExactPairing.evaluation_coevaluation (ᘁ(X i)) (X i) } }

variable {D} in
omit [∀ i, MonoidalCategory (D i)] in
/-- The automorphism of the identity functor of a direct sum with given members. -/
def twist (θ : ∀ i, 𝟭 (D i) ≅ 𝟭 (D i)) : 𝟭 (∀ i, D i) ≅ 𝟭 (∀ i, D i) where
  hom :=
    { app := fun X i => (θ i).hom.app (X i)
      naturality := fun _ _ f => funext fun i => (θ i).hom.naturality (f i) }
  inv :=
    { app := fun X i => (θ i).inv.app (X i)
      naturality := fun _ _ f => funext fun i => (θ i).inv.naturality (f i) }
  hom_inv_id := by
    ext X i
    exact (θ i).hom_inv_id_app (X i)
  inv_hom_id := by
    ext X i
    exact (θ i).inv_hom_id_app (X i)

end Structure

section Objects

variable {D} [∀ i, Preadditive (D i)]

section Hom

variable [DecidableEq ι]

/-- A morphism of one member, with zero morphisms of the others, as a morphism of families. -/
abbrev hom {X Y : ∀ i, D i} (j : ι) (f : X j ⟶ Y j) : X ⟶ Y :=
  Pi.single (M := fun i => (X i ⟶ Y i)) j f

theorem hom_apply_self {X Y : ∀ i, D i} (j : ι) (f : X j ⟶ Y j) : hom j f j = f :=
  Pi.single_eq_same (M := fun i => (X i ⟶ Y i)) j f

theorem hom_apply_of_ne {X Y : ∀ i, D i} {i j : ι} (h : i ≠ j) (f : X j ⟶ Y j) : hom j f i = 0 :=
  Pi.single_eq_of_ne (M := fun i => (X i ⟶ Y i)) h f

theorem hom_comp_hom {X Y Z : ∀ i, D i} (j : ι) (f : X j ⟶ Y j) (g : Y j ⟶ Z j) :
    hom j f ≫ hom j g = hom j (f ≫ g) := by
  funext i
  change hom j f i ≫ hom j g i = hom j (f ≫ g) i
  by_cases h : i = j
  · subst h
    rw [hom_apply_self, hom_apply_self, hom_apply_self]
  · rw [hom_apply_of_ne h, hom_apply_of_ne h, hom_apply_of_ne h, zero_comp]

end Hom

omit [∀ i, Preadditive (D i)] in
/-- Every object of a member extends by zero to a family. -/
theorem exists_extension [∀ i, HasZeroObject (D i)] (j : ι) (S : D j) :
    ∃ X : ∀ i, D i, Nonempty (X j ≅ S) ∧ ∀ i, i ≠ j → IsZero (X i) := by
  classical
  choose Z hZ using fun i => (HasZeroObject.zero : ∃ X : D i, IsZero X)
  refine ⟨Function.update Z j S, ⟨eqToIso (Function.update_self j S Z)⟩, fun i hi => ?_⟩
  rw [Function.update_of_ne hi]
  exact hZ i

omit [∀ i, Preadditive (D i)] in
/-- Families with isomorphic members are isomorphic. -/
theorem nonempty_iso {X Y : ∀ i, D i} (h : ∀ i, Nonempty (X i ≅ Y i)) : Nonempty (X ≅ Y) :=
  ⟨Pi.isoMk fun i => (h i).some⟩

/-- The member of a family at one place is simple, and the others are zero. -/
structure IsSimpleAt (j : ι) (X : ∀ i, D i) : Prop where
  /-- The member at the place is simple. -/
  simple : Simple (X j)
  /-- The other members are zero. -/
  isZero {i : ι} (h : i ≠ j) : IsZero (X i)

/-- Between families with a simple member at one place and zeros elsewhere every morphism that is
not zero is an isomorphism. -/
theorem IsSimpleAt.isIso_of_ne_zero [∀ i, HasKernels (D i)] {X Y : ∀ i, D i} {j j' : ι}
    (hX : IsSimpleAt j X) (hY : IsSimpleAt j' Y) (t : X ⟶ Y) (ht : t ≠ 0) : IsIso t := by
  have := hX.simple
  have := hY.simple
  obtain rfl : j = j' := by
    by_contra hne
    refine ht (funext fun i => ?_)
    by_cases h : i = j
    · exact (hY.isZero (h ▸ hne)).eq_of_tgt _ _
    · exact (hX.isZero h).eq_of_src _ _
  have hj : t j ≠ 0 := fun h0 => ht <| funext fun i => by
    by_cases h : i = j
    · subst h
      exact h0
    · exact (hX.isZero h).eq_of_src _ _
  refine (isIso_pi_iff t).2 fun i => ?_
  by_cases h : i = j
  · subst h
    exact isIso_of_hom_simple hj
  · exact ⟨0, (hX.isZero h).eq_of_src _ _, (hY.isZero h).eq_of_src _ _⟩

/-- A family isomorphic to one with a simple member at one place and zeros elsewhere is of this
form. -/
theorem IsSimpleAt.of_iso {X Y : ∀ i, D i} {j : ι} (hX : IsSimpleAt j X) (e : X ≅ Y) :
    IsSimpleAt j Y where
  simple := have := hX.simple; Simple.of_iso (Pi.isoApp e j).symm
  isZero {i} h := (hX.isZero h).of_iso (Pi.isoApp e i).symm

end Objects

section Multifusion

variable {D} [Finite ι] (k : Type w) [Field k] [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)]

attribute [local instance] linear

omit [∀ i, Linear k (D i)] in
/-- Every family of semisimple objects is a direct sum of families with one simple member. -/
theorem exists_bicone [∀ i, HasZeroObject (D i)] (X : ∀ i, D i)
    (hX : ∀ i, IsSemisimpleObject (X i)) :
    ∃ (n : ℕ) (S : Fin n → ∀ i, D i) (b : Bicone S),
      (∀ a, ∃ j, IsSimpleAt j (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  classical
  have := Fintype.ofFinite ι
  choose n S b hS hb e using fun i => (hX i).exists_bicone
  choose T hT hT' using fun p : Σ i, Fin (n i) => exists_extension p.1 (S p.1 p.2)
  obtain ⟨m, c, b', hb', hpt⟩ := SemisimpleAbelian.exists_bicone_of_decomposition (X := X) T
    (fun p => hom p.1 ((hT p).some.hom ≫ (b p.1).ι p.2 ≫ (e p.1).some.inv))
    (fun p => hom p.1 ((e p.1).some.hom ≫ (b p.1).π p.2 ≫ (hT p).some.inv))
    (by
      rintro ⟨j, a⟩
      rw [hom_comp_hom]
      funext i
      by_cases h : i = j
      · subst h
        rw [hom_apply_self]
        simp
      · exact (hT' ⟨j, a⟩ i h).eq_of_src _ _)
    (by
      rintro ⟨j, a⟩ ⟨j', a'⟩ hne
      funext i
      by_cases h : i = j
      · subst h
        by_cases h' : i = j'
        · subst h'
          have ha : a ≠ a' := fun h => hne (h ▸ rfl)
          change hom i _ i ≫ hom i _ i = 0
          rw [hom_apply_self, hom_apply_self]
          simp [ha]
        · exact (hT' ⟨j', a'⟩ i h').eq_of_tgt _ _
      · exact (hT' ⟨j, a⟩ i h).eq_of_src _ _)
    (by
      funext i
      refine (Finset.sum_apply i Finset.univ _).trans ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · calc _ = ∑ a, (e i).some.hom ≫ ((b i).π a ≫ (b i).ι a) ≫ (e i).some.inv := by
              refine Finset.sum_congr rfl fun a _ => ?_
              change hom i _ i ≫ hom i _ i = _
              rw [hom_apply_self, hom_apply_self]
              simp
          _ = (e i).some.hom ≫ (∑ a, (b i).π a ≫ (b i).ι a) ≫ (e i).some.inv := by
              rw [Preadditive.sum_comp, Preadditive.comp_sum]
          _ = _ := by
              rw [IsBilimit.total (hb i).some, Category.id_comp, Iso.hom_inv_id]
              rfl
      · refine fun j _ hj => Finset.sum_eq_zero fun a _ => ?_
        change hom j _ i ≫ hom j _ i = 0
        rw [hom_apply_of_ne (Ne.symm hj), zero_comp]
      · exact fun h => absurd (Finset.mem_univ i) h)
  exact ⟨m, fun a => T (c a), b', fun a => ⟨(c a).1, Simple.of_iso (hT (c a)).some,
    fun h => hT' (c a) _ h⟩, hb', ⟨eqToIso hpt.symm⟩⟩

omit [∀ i, Linear k (D i)] in
/-- A family of semisimple objects is simple exactly when one member is simple and the others are
zero. -/
theorem simple_iff_of_isSemisimple [∀ i, HasZeroObject (D i)] [∀ i, HasKernels (D i)]
    [h : ∀ i, IsSemisimple (D i)] (X : ∀ i, D i) : Simple X ↔ ∃ j, IsSimpleAt j X := by
  have schur : ∀ {S T : ∀ i, D i}, (∃ j, IsSimpleAt j S) → (∃ j, IsSimpleAt j T) →
      ∀ t : S ⟶ T, t ≠ 0 → IsIso t :=
    fun ⟨_, hS⟩ ⟨_, hT⟩ t ht => hS.isIso_of_ne_zero hT t ht
  have hdec := SemisimpleAbelian.exists_cover_of_forall_bicone
    (fun X : ∀ i, D i => ∃ j, IsSimpleAt j X)
    fun X => exists_bicone X fun i => (h i).isSemisimpleObject (X i)
  refine ⟨fun hX => ?_, fun ⟨j, hj⟩ => ?_⟩
  · obtain ⟨S, ⟨j, hS⟩, ⟨e⟩⟩ := SemisimpleAbelian.exists_iso_of_simple _ schur hdec X
    exact ⟨j, hS.of_iso e⟩
  · exact SemisimpleAbelian.simple_of_schur _ schur hdec ⟨j, hj⟩ fun h0 =>
      have := hj.simple
      Simple.not_isZero (X j) ((IsZero.iff_id_eq_zero _).2
        (congrFun ((IsZero.iff_id_eq_zero X).1 h0) j))

variable [∀ i, MonoidalCategory (D i)]

omit [Finite ι] [∀ i, Linear k (D i)] in
/-- The tensor product of a direct sum is additive in each variable when that of every member is. -/
theorem monoidalPreadditive [∀ i, MonoidalPreadditive (D i)] : MonoidalPreadditive (∀ i, D i) where
  whiskerLeft_zero := funext fun _ => MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := funext fun _ => MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := funext fun i => MonoidalPreadditive.whiskerLeft_add (f i) (g i)
  add_whiskerRight f g := funext fun i => MonoidalPreadditive.add_whiskerRight (f i) (g i)

omit [Finite ι] in
/-- The tensor product of a direct sum is linear in each variable when that of every member is. -/
theorem monoidalLinear [∀ i, MonoidalPreadditive (D i)] [∀ i, MonoidalLinear k (D i)] :
    @MonoidalLinear k _ (∀ i, D i) _ _ _ _ monoidalPreadditive :=
  @MonoidalLinear.mk k _ (∀ i, D i) _ _ _ _ monoidalPreadditive
    (fun X _ _ r f => funext fun i => MonoidalLinear.whiskerLeft_smul (X i) r (f i))
    (fun r _ _ f X => funext fun i => MonoidalLinear.smul_whiskerRight r (f i) (X i))

/-- In a finite direct sum of multifusion categories a family is simple exactly when one member is
simple and the others are zero. -/
theorem simple_iff [∀ i, IsMultifusion k (D i)] (X : ∀ i, D i) :
    Simple X ↔ ∃ j, IsSimpleAt j X := by
  have (i : ι) : HasKernels (D i) := IsLocallyFinite.hasKernels k (D i)
  have (i : ι) : HasFiniteBiproducts (D i) := IsLocallyFinite.hasFiniteBiproducts k (D i)
  have (i : ι) : HasZeroObject (D i) := hasZeroObject_of_hasFiniteBiproducts (D i)
  exact simple_iff_of_isSemisimple X

/-- A finite direct sum of multifusion categories is a multifusion category. -/
theorem isMultifusion [h : ∀ i, IsMultifusion k (D i)] : IsMultifusion k (∀ i, D i) := by
  classical
  have (i : ι) : HasKernels (D i) := IsLocallyFinite.hasKernels k (D i)
  have (i : ι) : HasFiniteBiproducts (D i) := IsLocallyFinite.hasFiniteBiproducts k (D i)
  have (i : ι) : HasZeroObject (D i) := hasZeroObject_of_hasFiniteBiproducts (D i)
  have : HasFiniteBiproducts (∀ i, D i) := .of_hasFiniteProducts
  choose n S hS hS' using fun i => (h i).finite_simples
  choose T hT hT' using fun p : Σ i, Fin (n i) => exists_extension p.1 (S p.1 p.2)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (n i))
  refine SemisimpleAbelian.isMultifusion_of_schur k (fun X : ∀ i, D i => ∃ j, IsSimpleAt j X)
    (fun ⟨_, hX⟩ ⟨_, hY⟩ t ht => hX.isIso_of_ne_zero hY t ht) ?_
    (fun X => exists_bicone X fun i => (h i).isSemisimpleObject (X i)) (fun a => T (e.symm a)) ?_ ?_
    ?_ ?_
  · intro X Y _ _
    have (i : ι) : Module.Finite k (X i ⟶ Y i) := (h i).finite_hom (X i) (Y i)
    exact inferInstanceAs (Module.Finite k (∀ i, X i ⟶ Y i))
  · rintro X ⟨j, hX⟩
    obtain ⟨a, ⟨φ⟩⟩ := hS' j (X j) hX.simple
    refine Or.inr ⟨e ⟨j, a⟩, nonempty_iso fun i => ?_⟩
    rw [e.symm_apply_apply]
    by_cases hi : i = j
    · subst hi
      exact ⟨φ ≪≫ (hT ⟨i, a⟩).some.symm⟩
    · exact ⟨(hX.isZero hi).iso (hT' ⟨j, a⟩ i hi)⟩
  · let r (i : ι) : RigidCategory (D i) := (h i).rigid.some
    exact ⟨{ rightRigid D, leftRigid D with }⟩
  · have (i : ι) : MonoidalPreadditive (D i) := (h i).monoidalPreadditiveB
    exact monoidalPreadditive
  · have (i : ι) : MonoidalPreadditive (D i) := (h i).monoidalPreadditiveB
    have (i : ι) : MonoidalLinear k (D i) := (h i).monoidalLinear
    exact monoidalLinear k

end Multifusion

end TensorCat.FiniteSum
