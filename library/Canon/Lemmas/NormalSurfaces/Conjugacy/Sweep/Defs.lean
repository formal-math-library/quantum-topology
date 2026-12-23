/-
Systems of curves with lengths, crossings and a group of mapping classes, abstractly.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Monotone.Basic

/-!
# Curves, markings and states

A group `A` acts on a set `Γ` of curves.  Its elements are also the markings: the length of a
curve in a marking is invariant under the group, and two markings are near when their quotient is
small.  A state of a tuple `φ` of the group with an invariant multicurve `C` is a marking which
every member of the tuple moves a little and in which `C` is short.

The structure `NormalSurfaces.Conjugacy.Toolkit` lists what is needed of a surface to show that two
states are joined by a chain of states with a bound that depends on their bound alone.  All bounds
are iterates of one function `f`.

## Main definitions

* `NormalSurfaces.Conjugacy.CurveData`: crossing numbers, lengths and small elements.
* `CurveData.Near`, `CurveData.Off`, `CurveData.Linked`, `CurveData.Fills`, `CurveData.IsSystem`,
  `CurveData.IsState`, `CurveData.Joined`.
* `NormalSurfaces.Conjugacy.Toolkit`: the properties.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces.Conjugacy

/-- Crossing numbers of curves, lengths of curves in markings, small group elements and a family
of curves attached to every marking. -/
structure CurveData (A Γ : Type*) [Group A] [MulAction A Γ] where
  /-- The crossing number of two curves. -/
  inter : Γ → Γ → ℕ
  /-- The length of a curve in a marking. -/
  len : A → Γ → ℕ
  /-- The elements which move the generators at most so far. -/
  small : ℕ → A → Prop
  /-- Sets of curves which are multicurves. -/
  IsMulti : Finset Γ → Prop
  /-- Curves whose crossings measure the length in a marking. -/
  family : A → Finset Γ

namespace CurveData

variable {A Γ : Type*} [Group A] [MulAction A Γ] (D : CurveData A Γ)

/-- The markings differ by a small element. -/
def Near (N : ℕ) (a b : A) : Prop :=
  D.small N (a⁻¹ * b)

/-- The crossings with the members of a family, added. -/
def weight (F : Finset Γ) (c : Γ) : ℕ :=
  ∑ x ∈ F, D.inter x c

/-- The curve is disjoint from the multicurve and none of its curves. -/
def Off (C : Finset Γ) (c : Γ) : Prop :=
  c ∉ C ∧ ∀ x ∈ C, D.inter x c = 0

/-- The curves lie in one piece off the multicurve: a chain of crossing curves off it joins
them. -/
def Linked (C : Finset Γ) : Γ → Γ → Prop :=
  ReflTransGen fun x y => D.Off C x ∧ D.Off C y ∧ D.inter x y ≠ 0

/-- Every curve off the multicurve crosses one of the family. -/
def Fills (C P : Finset Γ) : Prop :=
  ∀ c, D.Off C c → ∃ p ∈ P, D.inter p c ≠ 0

/-- The set is a multicurve that the tuple keeps. -/
def IsSystem {r : ℕ} (φ : Fin r → A) (C : Finset Γ) : Prop :=
  D.IsMulti C ∧ ∀ i, ∀ c ∈ C, φ i • c ∈ C

/-- A marking moved at most `N` by the tuple, in which the multicurve has lengths at most `N`. -/
def IsState {r : ℕ} (φ : Fin r → A) (N : ℕ) (C : Finset Γ) (a : A) : Prop :=
  (∀ i, D.Near N a (φ i * a)) ∧ ∀ c ∈ C, D.len a c ≤ N

/-- A chain of near states joins the markings. -/
def Joined {r : ℕ} (φ : Fin r → A) (N : ℕ) (C : Finset Γ) : A → A → Prop :=
  ReflTransGen fun a b => D.IsState φ N C a ∧ D.IsState φ N C b ∧ D.Near N a b

end CurveData

/-- The curves reached from the family by at most `j` steps of the tuple and its inverses. -/
def orbitBall {A Γ : Type*} [Group A] [MulAction A Γ] [DecidableEq Γ] {r : ℕ} (φ : Fin r → A)
    (P : Finset Γ) : ℕ → Finset Γ
  | 0 => P
  | j + 1 => orbitBall φ P j ∪ Finset.univ.biUnion fun i =>
      (orbitBall φ P j).image (φ i • ·) ∪ (orbitBall φ P j).image ((φ i)⁻¹ • ·)

section

variable {A Γ : Type*} [Group A] [MulAction A Γ]

namespace CurveData

variable {D : CurveData A Γ} {r : ℕ} {φ : Fin r → A} {C : Finset Γ}

/-- An element is moved from one curve of a crossing to the other. -/
theorem inter_smul_left (hsmul : ∀ (g : A) c d, D.inter (g • c) (g • d) = D.inter c d) (g : A)
    (c d : Γ) : D.inter (g • c) d = D.inter c (g⁻¹ • d) := by
  conv_lhs => rw [← smul_inv_smul g d, hsmul]

variable [DecidableEq Γ]

/-- The tuple permutes an invariant multicurve. -/
theorem image_smul_eq (hφ : D.IsSystem φ C) (i : Fin r) : C.image (φ i • ·) = C := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact hφ.2 i c hc
  · rw [Finset.card_image_of_injective _ (MulAction.injective (φ i))]

/-- The inverses of the tuple keep it too. -/
theorem inv_smul_mem_of_isSystem (hφ : D.IsSystem φ C) (i : Fin r) {c : Γ} (hc : c ∈ C) :
    (φ i)⁻¹ • c ∈ C := by
  rw [← image_smul_eq hφ i] at hc
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
  simpa using hb

/-- The tuple and its inverses keep the curves off it. -/
theorem off_smul (hsmul : ∀ (g : A) c d, D.inter (g • c) (g • d) = D.inter c d)
    (hφ : D.IsSystem φ C) (i : Fin r) {c : Γ} (hc : D.Off C c) :
    D.Off C (φ i • c) ∧ D.Off C ((φ i)⁻¹ • c) := by
  refine ⟨⟨fun h => hc.1 (by simpa using inv_smul_mem_of_isSystem hφ i h), fun x hx => ?_⟩,
    ⟨fun h => hc.1 (by simpa using hφ.2 i _ h), fun x hx => ?_⟩⟩
  · rw [← smul_inv_smul (φ i) x, hsmul]
    exact hc.2 _ (inv_smul_mem_of_isSystem hφ i hx)
  · rw [← inv_smul_smul (φ i) x, hsmul]
    exact hc.2 _ (hφ.2 i x hx)

end CurveData

variable [DecidableEq Γ] {r : ℕ} {φ : Fin r → A}

/-- A ball is in the next one. -/
theorem subset_orbitBall_succ (P : Finset Γ) (j : ℕ) :
    orbitBall φ P j ⊆ orbitBall φ P (j + 1) :=
  Finset.subset_union_left

/-- The balls grow. -/
theorem orbitBall_mono (φ : Fin r → A) (P : Finset Γ) : Monotone (orbitBall φ P) :=
  monotone_nat_of_le_succ (subset_orbitBall_succ P)

/-- The tuple and its inverses move a ball into the next one. -/
theorem smul_mem_orbitBall {P : Finset Γ} {j : ℕ} {c : Γ} (hc : c ∈ orbitBall φ P j) (i : Fin r) :
    φ i • c ∈ orbitBall φ P (j + 1) ∧ (φ i)⁻¹ • c ∈ orbitBall φ P (j + 1) :=
  ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)⟩),
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)⟩)⟩

end

/-- What is used of a surface to join states, with the bound `f` and the number `H`. -/
structure Toolkit (A Γ : Type*) [Group A] [MulAction A Γ] [DecidableEq Γ] (H : ℕ) (f : ℕ → ℕ)
    extends CurveData A Γ where
  /-- The bound grows. -/
  le_f : ∀ n, n ≤ f n
  /-- The bound is monotone. -/
  mono_f : Monotone f
  /-- The bound exceeds the elementary operations. -/
  op_le_f : ∀ {x y N}, x ≤ N → y ≤ N → x ^ y ≤ f N ∧ x * y ≤ f N ∧ x + y + 2 ≤ f N
  small_mono : ∀ {M N g}, small M g → M ≤ N → small N g
  small_inv : ∀ {N g}, small N g → small N g⁻¹
  len_smul : ∀ g a c, len (g * a) (g • c) = len a c
  one_le_len : ∀ a c, 1 ≤ len a c
  len_mul_le : ∀ {N g} a c, small N g → len (a * g) c ≤ N * len a c
  inter_comm : ∀ c d, inter c d = inter d c
  inter_smul : ∀ (g : A) c d, inter (g • c) (g • d) = inter c d
  isMulti_iff : ∀ C, IsMulti C ↔ ∀ x ∈ C, ∀ y ∈ C, inter x y = 0
  card_le : ∀ {C}, IsMulti C → C.card ≤ H
  weight_le : ∀ a c, toCurveData.weight (family a) c ≤ f H * len a c
  len_le_weight : ∀ a c, len a c ≤ f H * toCurveData.weight (family a) c
  /-- There are at most `H` pieces that carry curves. -/
  exists_pieces : ∀ {C}, IsMulti C → ∃ Q : Finset Γ, Q.card ≤ H ∧
    (∀ q ∈ Q, toCurveData.Off C q) ∧
      ∀ c, toCurveData.Off C c → ∃ q ∈ Q, toCurveData.Linked C q c
  /-- The segment lemma: two curves within `R` times the least weighted crossing with two
  families in their piece cross boundedly. -/
  inter_le_of_systole : ∀ {C c d} (F F' : Finset Γ) (u v σ : ℕ) {R N}, IsMulti C →
    toCurveData.Off C c → toCurveData.Linked C c d → 0 < σ →
    (∀ e, toCurveData.Linked C c e →
      σ ≤ u * toCurveData.weight F e + v * toCurveData.weight F' e) →
    u * toCurveData.weight F c + v * toCurveData.weight F' c ≤ R * σ →
    u * toCurveData.weight F d + v * toCurveData.weight F' d ≤ R * σ →
    R ≤ N → H ≤ N → inter c d ≤ f N
  /-- Every piece with a curve has a short one. -/
  exists_short : ∀ {r} {φ : Fin r → A} {N C a c}, H ≤ N → toCurveData.IsSystem φ C →
    toCurveData.IsState φ N C a → toCurveData.Off C c →
    ∃ e, toCurveData.Linked C c e ∧ len a e ≤ f N
  /-- The ball of a family with a curve in every piece fills or has an invariant multicurve next
  to it. -/
  fills_or_exists_system : ∀ {r} {φ : Fin r → A} {C} (P : Finset Γ),
    toCurveData.IsSystem φ C → (∀ p ∈ orbitBall φ P H, toCurveData.Off C p) →
    (∀ c, toCurveData.Off C c → ∃ p ∈ P, toCurveData.Linked C c p) →
    toCurveData.Fills C (orbitBall φ P H) ∨ ∃ C', toCurveData.IsSystem φ C' ∧ C ⊂ C' ∧
      (∀ x ∈ C', ∀ p ∈ orbitBall φ P H, inter x p = 0) ∧
      ∀ x ∈ C', x ∉ C → ∀ d, inter x d ≤
        f H * (toCurveData.weight C d + toCurveData.weight (orbitBall φ P H) d)
  /-- A filling family with small crossings is completed to a state by the twists of a marking
  which every member of the tuple moves a little. -/
  exists_complete : ∀ {r} {φ : Fin r → A} {N C a} (P : Finset Γ), H ≤ N →
    toCurveData.IsSystem φ C → (∀ i, toCurveData.Near N a (φ i * a)) →
    (∀ p ∈ P, toCurveData.Off C p) →
    toCurveData.Fills C P → P.card ≤ N → (∀ p ∈ P, ∀ q ∈ P, inter p q ≤ N) →
    (∀ i, ∀ p ∈ P, ∀ q ∈ P, inter p (φ i • q) ≤ N) →
    ∃ m, toCurveData.IsState φ (f N) C m ∧
      ∀ d, toCurveData.Off C d → (∀ p ∈ P, inter p d ≤ N) → len m d ≤ f N
  /-- States with one short filling family are joined: only twists are left. -/
  joined_of_fills : ∀ {r} {φ : Fin r → A} {N C a b} (P : Finset Γ), H ≤ N →
    toCurveData.IsSystem φ C → toCurveData.IsState φ N C a → toCurveData.IsState φ N C b →
    (∀ p ∈ P, toCurveData.Off C p) → toCurveData.Fills C P → P.card ≤ N →
    (∀ p ∈ P, len a p ≤ N ∧ len b p ≤ N) → toCurveData.Joined φ (f N) C a b

end NormalSurfaces.Conjugacy
