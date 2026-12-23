import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Fusion
import Canon.Published3.Subfactor.TwoDTwoFusion
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The fusion rules of the 2D2 subfactor

`FarTopology.Subfactor.TwoDTwo.Rules` asks for four isomorphisms between products of two objects `T`
and `S` of a monoidal category and a generator.  They hold exactly when the six objects `1`, `T`,
`S`, `TS`, `ST` and `TST` multiply by the official table `Published3.Subfactor.twoDTwoFusion` and
the generator is `1 + TST`.  The table `FarTopology.Subfactor.TwoDTwo.rightTable` of the products
with the generator is part of the official one.

The products are compared in the semiring of the isomorphism classes of objects, whose sum is the
direct sum.

## Main definition

* `Published3.Links.TwoDTwo.isoClassSemiring`: the semiring of isomorphism classes.

## Main results

* `Published3.Links.TwoDTwo.rules_iff`: the relations and the official table.
* `Published3.Links.TwoDTwo.rightTable_eq`: the two tables.
-/

open CategoryTheory Limits MonoidalCategory FarTopology.Subfactor.TwoDTwo
open CategoryTheory.HaagerupCount (whiskerLeftBiprodIso biprodWhiskerRightIso)
open Published3.Subfactor (twoDTwoFusion)

universe v u

namespace Published3.Links.TwoDTwo

/-- The products with the generator are those with `1` and with `TST`; the objects are numbered
`1, TST, T, TS, ST, S` on the left and `1, T, S, TS, ST, TST` on the right. -/
theorem rightTable_eq : ∀ i j : Fin 6,
    rightTable (![0, 2, 5, 3, 4, 1] i) (![0, 2, 5, 3, 4, 1] j) =
      twoDTwoFusion i 0 j + twoDTwoFusion i 5 j := by
  decide

open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
variable (C) in
/-- The isomorphism classes of the objects of a preadditive category with finite direct sums form a
commutative monoid, whose sum is the direct sum. -/
noncomputable abbrev isoClassAddCommMonoid : AddCommMonoid (Skeleton C) where
  add := Quotient.map₂ (· ⊞ ·) fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨biprod.mapIso e f⟩
  zero := toSkeleton 0
  add_assoc := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact Quotient.sound ⟨biprod.associator X Y Z⟩
  zero_add := by
    rintro ⟨X⟩
    exact Quotient.sound ⟨(isoZeroBiprod (isZero_zero C)).symm⟩
  add_zero := by
    rintro ⟨X⟩
    exact Quotient.sound ⟨(isoBiprodZero (isZero_zero C)).symm⟩
  add_comm := by
    rintro ⟨X⟩ ⟨Y⟩
    exact Quotient.sound ⟨biprod.braiding X Y⟩
  nsmul := letI : Zero (Skeleton C) := ⟨toSkeleton 0⟩
    letI : Add (Skeleton C) :=
      ⟨Quotient.map₂ (· ⊞ ·) fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨biprod.mapIso e f⟩⟩
    nsmulRec

variable (C) in
/-- The isomorphism classes of the objects of a preadditive monoidal category with finite direct
sums form a semiring.  The sum is the direct sum, and the product is the tensor product. -/
noncomputable abbrev isoClassSemiring : Semiring (Skeleton C) :=
  { Skeleton.instMonoid (C := C), isoClassAddCommMonoid C with
    left_distrib := by
      rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
      change toSkeleton X * toSkeleton (Y ⊞ Z) = Quotient.map₂ _ _ (toSkeleton X * toSkeleton Y)
        (toSkeleton X * toSkeleton Z)
      simp only [← Skeleton.toSkeleton_tensorObj]
      exact Quotient.sound ⟨whiskerLeftBiprodIso X Y Z⟩
    right_distrib := by
      rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
      change toSkeleton (X ⊞ Y) * toSkeleton Z = Quotient.map₂ _ _ (toSkeleton X * toSkeleton Z)
        (toSkeleton Y * toSkeleton Z)
      simp only [← Skeleton.toSkeleton_tensorObj]
      exact Quotient.sound ⟨biprodWhiskerRightIso X Y Z⟩
    zero_mul := by
      rintro ⟨X⟩
      change toSkeleton 0 * toSkeleton X = toSkeleton 0
      rw [← Skeleton.toSkeleton_tensorObj]
      exact Quotient.sound ⟨((tensorRight X).map_isZero (isZero_zero C)).isoZero⟩
    mul_zero := by
      rintro ⟨X⟩
      change toSkeleton X * toSkeleton 0 = toSkeleton 0
      rw [← Skeleton.toSkeleton_tensorObj]
      exact Quotient.sound ⟨((tensorLeft X).map_isZero (isZero_zero C)).isoZero⟩ }

/-- The product of the tables of `b` and of `a` is the table of `a * b`. -/
theorem mul_mul_eq {A : Type*} [Semiring A] {a b : A} {x : Fin 6 → A} {M N : Fin 6 → Fin 6 → ℕ}
    (ha : ∀ j, a * x j = ∑ l, M j l • x l) (hb : ∀ j, b * x j = ∑ l, N j l • x l)
    (P : Fin 6 → Fin 6 → ℕ) (hP : ∀ j l, ∑ m, N j m * M m l = P j l) (j : Fin 6) :
    a * b * x j = ∑ l, P j l • x l := by
  simp only [mul_assoc, hb, Finset.mul_sum, mul_smul_comm, ha, Finset.smul_sum, ← hP,
    Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- A row of the table as a sum. -/
theorem sum_eq {A : Type*} [Semiring A] (t s : A) (a b c d e f : ℕ) :
    ∑ l, ![a, b, c, d, e, f] l • ![1, t, s, t * s, s * t, t * s * t] l =
      a • 1 + b • t + c • s + d • (t * s) + e • (s * t) + f • (t * s * t) :=
  Fin.sum_univ_six _

/-- In every semiring, elements `t` and `s` with `t² = 1 + t`, `s² = 1 + s` and `tst = sts` multiply
by the table. -/
theorem mul_of_relations {A : Type*} [Semiring A] {t s : A} (ht : t * t = 1 + t)
    (hs : s * s = 1 + s) (hts : t * s * t = s * t * s) (i j : Fin 6) :
    ![1, t, s, t * s, s * t, t * s * t] i * ![1, t, s, t * s, s * t, t * s * t] j =
      ∑ l, twoDTwoFusion i j l • ![1, t, s, t * s, s * t, t * s * t] l := by
  have key := sum_eq t s
  have ht' (x : A) : t * (t * x) = x + t * x := by rw [← mul_assoc, ht, add_mul, one_mul]
  have hs' (x : A) : s * (s * x) = x + s * x := by rw [← mul_assoc, hs, add_mul, one_mul]
  have h1 (j : Fin 6) : t * ![1, t, s, t * s, s * t, t * s * t] j =
      ∑ l, twoDTwoFusion 1 j l • ![1, t, s, t * s, s * t, t * s * t] l := by
    fin_cases j
    · exact .trans (by simp) (key 0 1 0 0 0 0).symm
    · exact .trans (by simp [ht]) (key 1 1 0 0 0 0).symm
    · exact .trans (by simp) (key 0 0 0 1 0 0).symm
    · exact .trans (by simp [ht']) (key 0 0 1 1 0 0).symm
    · exact .trans (by simp [mul_assoc]) (key 0 0 0 0 0 1).symm
    · exact .trans (by simp [mul_assoc, ht']) (key 0 0 0 0 1 1).symm
  have h2 (j : Fin 6) : s * ![1, t, s, t * s, s * t, t * s * t] j =
      ∑ l, twoDTwoFusion 2 j l • ![1, t, s, t * s, s * t, t * s * t] l := by
    fin_cases j
    · exact .trans (by simp) (key 0 0 1 0 0 0).symm
    · exact .trans (by simp) (key 0 0 0 0 1 0).symm
    · exact .trans (by simp [hs]) (key 1 0 1 0 0 0).symm
    · exact .trans (by simp [hts, mul_assoc]) (key 0 0 0 0 0 1).symm
    · exact .trans (by simp [hs']) (key 0 1 0 0 1 0).symm
    · exact .trans (by simp [hts, mul_assoc, hs']) (key 0 0 0 1 0 1).symm
  have h3 := mul_mul_eq h1 h2 (twoDTwoFusion 3) (by decide)
  have h0 : ∀ j l, twoDTwoFusion 0 j l = if j = l then 1 else 0 := by decide
  fin_cases i
  · exact (one_mul _).trans (by simp [h0])
  exacts [h1 j, h2 j, h3 j, mul_mul_eq h2 h1 _ (by decide) j, mul_mul_eq h3 h1 _ (by decide) j]

attribute [local instance] isoClassSemiring

/-- The four isomorphisms hold exactly when the classes of the six objects `1`, `T`, `S`, `TS`, `ST`
and `TST` multiply by the official table, and the generator is the direct sum of `1` and `TST`. -/
theorem rules_iff (G T S : C) : Rules G T S ↔
    (∀ i j, toSkeleton (![𝟙_ C, T, S, T ⊗ S, S ⊗ T, (T ⊗ S) ⊗ T] i) *
        toSkeleton (![𝟙_ C, T, S, T ⊗ S, S ⊗ T, (T ⊗ S) ⊗ T] j) =
      ∑ l, twoDTwoFusion i j l • toSkeleton (![𝟙_ C, T, S, T ⊗ S, S ⊗ T, (T ⊗ S) ⊗ T] l)) ∧
    Nonempty (G ≅ 𝟙_ C ⊞ (T ⊗ S) ⊗ T) := by
  have iso {X Y : C} : toSkeleton X = toSkeleton Y ↔ Nonempty (X ≅ Y) := Quotient.eq
  have mul (X Y : C) : toSkeleton (X ⊗ Y) = toSkeleton X * toSkeleton Y :=
    Skeleton.toSkeleton_tensorObj X Y
  have add (X Y : C) : toSkeleton (X ⊞ Y) = toSkeleton X + toSkeleton Y := rfl
  have one : toSkeleton (𝟙_ C) = 1 := rfl
  have vec (i : Fin 6) : toSkeleton (![𝟙_ C, T, S, T ⊗ S, S ⊗ T, (T ⊗ S) ⊗ T] i) =
      ![1, toSkeleton T, toSkeleton S, toSkeleton T * toSkeleton S, toSkeleton S * toSkeleton T,
        toSkeleton T * toSkeleton S * toSkeleton T] i := by
    fin_cases i
    exacts [one, rfl, rfl, mul _ _, mul _ _, (mul _ _).trans (congrArg (· * _) (mul _ _))]
  simp only [vec]
  refine ⟨fun h => ⟨mul_of_relations ?_ ?_ ?_, h.gen⟩, fun h => ⟨?_, ?_, ?_, h.2⟩⟩
  · rw [← mul, ← one, ← add, iso]
    exact h.sqT
  · rw [← mul, ← one, ← add, iso]
    exact h.sqS
  · rw [← mul, ← mul, ← mul, ← mul, iso]
    exact h.braid
  · rw [← iso, mul, add, one]
    exact (h.1 1 1).trans ((sum_eq _ _ 1 1 0 0 0 0).trans (by simp))
  · rw [← iso, mul, add, one]
    exact (h.1 2 2).trans ((sum_eq _ _ 1 0 1 0 0 0).trans (by simp))
  · rw [← iso, mul, mul, mul, mul, mul_assoc (toSkeleton S)]
    exact ((h.1 2 3).trans ((sum_eq _ _ 0 0 0 0 0 1).trans (by simp))).symm

end Published3.Links.TwoDTwo
