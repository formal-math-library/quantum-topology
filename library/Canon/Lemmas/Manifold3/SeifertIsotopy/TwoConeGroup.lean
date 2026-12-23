/-
The group of a Seifert exterior over the disc with two cone points.
-/
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Two-cone groups

The group with generators `x`, `y` and a central `h` and the relators `x ^ q h ^ a`, `y ^ r h ^ b`
is the group of the exterior of a fibre in a Seifert fibration over the sphere with three cone
points. Modulo `h` it is the free product of two cyclic groups, and `h` has infinite order, as
the group maps to `ℚ` with `h ↦ 1`.

## Main definitions

* `Manifold3.IsTwoConeGroup`: the presentation.
* `Manifold3.ConeFactor`: the factors of the quotient.

## Main results

* `Manifold3.IsTwoConeGroup.exists_proj`: the quotient by the fibre.
* `Manifold3.IsTwoConeGroup.exists_toRat`: the map to the rationals.
* `Manifold3.IsTwoConeGroup.mem_zpowers_of_mem_center`: the centre.

This file contains lemmas and auxiliary definitions only.
-/

universe u

namespace Manifold3

open Monoid

/-- The elements `x`, `y`, `h` present the group by `[x, h]`, `[y, h]`, `x ^ q h ^ a` and
`y ^ r h ^ b`. -/
structure IsTwoConeGroup {P : Type u} [Group P] (q r : ℕ) (a b : ℤ) (x y h : P) : Prop where
  /-- The elements generate. -/
  closure_eq : Subgroup.closure {x, y, h} = ⊤
  /-- The fibre commutes with the first cone. -/
  commute_left : Commute x h
  /-- The fibre commutes with the second cone. -/
  commute_right : Commute y h
  /-- The relation of the first cone. -/
  rel_left : x ^ q * h ^ a = 1
  /-- The relation of the second cone. -/
  rel_right : y ^ r * h ^ b = 1
  /-- There is no further relation. -/
  exists_hom : ∀ {G : Type} [Group G] (X Y H : G), Commute X H → Commute Y H →
    X ^ q * H ^ a = 1 → Y ^ r * H ^ b = 1 → ∃ ψ : P →* G, ψ x = X ∧ ψ y = Y ∧ ψ h = H

/-- The two cyclic factors of the orbifold group. -/
abbrev ConeFactor (q r : ℕ) (i : Bool) : Type := Multiplicative (ZMod (cond i r q))

/-- The generator of a factor. -/
def coneFactorGen (q r : ℕ) (i : Bool) : ConeFactor q r i := Multiplicative.ofAdd 1

/-- The cone elements of the free product. -/
def coneElem (q r : ℕ) (i : Bool) : CoprodI (ConeFactor q r) := CoprodI.of (coneFactorGen q r i)

namespace IsTwoConeGroup

variable {P : Type u} [Group P] {q r : ℕ} {a b : ℤ} {x y h : P}

theorem symm (hP : IsTwoConeGroup q r a b x y h) : IsTwoConeGroup r q b a y x h where
  closure_eq := by rw [Set.insert_comm]; exact hP.closure_eq
  commute_left := hP.commute_right
  commute_right := hP.commute_left
  rel_left := hP.rel_right
  rel_right := hP.rel_left
  exists_hom X Y H h₁ h₂ h₃ h₄ :=
    let ⟨ψ, e₁, e₂, e₃⟩ := hP.exists_hom Y X H h₂ h₁ h₄ h₃
    ⟨ψ, e₂, e₁, e₃⟩

/-- The fibre is central. -/
theorem commute_fibre (hP : IsTwoConeGroup q r a b x y h) (g : P) : Commute g h := by
  have : Subgroup.closure {x, y, h} ≤ Subgroup.centralizer {h} := by
    rw [Subgroup.closure_le]
    rintro z (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] <;>
      rintro _ rfl
    exacts [hP.commute_left.symm, hP.commute_right.symm, rfl]
  exact (Subgroup.mem_centralizer_iff.1 (this (hP.closure_eq ▸ Subgroup.mem_top g)) h rfl).symm

/-- The map to the rationals with `h ↦ 1`. -/
theorem exists_toRat (hP : IsTwoConeGroup q r a b x y h) (hq : q ≠ 0) (hr : r ≠ 0) :
    ∃ ψ : P →* Multiplicative ℚ, ψ x = Multiplicative.ofAdd (-(a : ℚ) / q) ∧
      ψ y = Multiplicative.ofAdd (-(b : ℚ) / r) ∧ ψ h = Multiplicative.ofAdd 1 := by
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  refine hP.exists_hom _ _ _ (Commute.all _ _) (Commute.all _ _) ?_ ?_ <;>
  · apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul,
      zsmul_eq_mul, mul_one]
    field_simp
    ring

/-- The fibre has infinite order. -/
theorem eq_zero_of_zpow_eq_one (hP : IsTwoConeGroup q r a b x y h) (hq : q ≠ 0) (hr : r ≠ 0)
    {n : ℤ} (hn : h ^ n = 1) : n = 0 := by
  obtain ⟨ψ, -, -, hh⟩ := hP.exists_toRat hq hr
  have := congrArg (fun g => Multiplicative.toAdd (ψ g)) hn
  simpa [map_zpow, hh] using this

/-- The quotient by the fibre is the free product of the two cyclic groups. -/
theorem exists_proj (hP : IsTwoConeGroup q r a b x y h) :
    ∃ π : P →* CoprodI (ConeFactor q r), π x = coneElem q r false ∧ π y = coneElem q r true ∧
      π h = 1 ∧ Function.Surjective π ∧ ∀ g, π g = 1 → g ∈ Subgroup.zpowers h := by
  have hpow : ∀ i, coneElem q r i ^ (cond i r q) = 1 := fun i => by
    rw [coneElem, ← map_pow, coneFactorGen, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self,
      ofAdd_zero, map_one]
  obtain ⟨π, hx, hy, hh⟩ := hP.exists_hom (coneElem q r false) (coneElem q r true) 1
    (Commute.one_right _) (Commute.one_right _)
    (by rw [one_zpow, mul_one]; exact hpow false) (by rw [one_zpow, mul_one]; exact hpow true)
  let N : Subgroup P := Subgroup.zpowers h
  have : N.Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [((hP.commute_fibre g).zpow_right k).eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers _ _⟩
  have hh0 : (QuotientGroup.mk h : P ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff h).2 (Subgroup.mem_zpowers h)
  have hgen : ∀ i, (QuotientGroup.mk (cond i y x) : P ⧸ N) ^ (cond i r q) = 1 := by
    intro i
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    cases i
    · rw [show cond false y x ^ cond false r q = h ^ (-a) by
        rw [zpow_neg]; exact mul_eq_one_iff_eq_inv.1 hP.rel_left]
      exact Subgroup.zpow_mem_zpowers _ _
    · rw [show cond true y x ^ cond true r q = h ^ (-b) by
        rw [zpow_neg]; exact mul_eq_one_iff_eq_inv.1 hP.rel_right]
      exact Subgroup.zpow_mem_zpowers _ _
  let f : ∀ i, ConeFactor q r i →* P ⧸ N := fun i =>
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift (cond i r q)
      ⟨zmultiplesHom (Additive (P ⧸ N)) (Additive.ofMul (QuotientGroup.mk (cond i y x))), by
        rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hgen, ofMul_one]⟩)
  have hf : ∀ i, f i (coneFactorGen q r i) = QuotientGroup.mk (cond i y x) := fun i => by
    simp [f, coneFactorGen, ← Int.cast_one (R := ZMod (cond i r q)), -Int.cast_one]
  have hback : (CoprodI.lift f).comp π = QuotientGroup.mk' N := by
    refine MonoidHom.eq_of_eqOn_dense hP.closure_eq ?_
    rintro z (rfl | rfl | rfl)
    · simp [hx, coneElem, hf]
    · simp [hy, coneElem, hf]
    · simp [hh, hh0]
  refine ⟨π, hx, hy, hh, ?_, fun g hg => ?_⟩
  · intro w
    induction w using CoprodI.induction_on with
    | one => exact ⟨1, map_one _⟩
    | of i m =>
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd m)
      refine ⟨cond i y x ^ k, ?_⟩
      have : m = coneFactorGen q r i ^ k := by
        rw [coneFactorGen, ← ofAdd_zsmul, zsmul_one, hk, ofAdd_toAdd]
      rw [map_zpow, this, map_zpow]
      cases i
      · simp [hx, coneElem]
      · simp [hy, coneElem]
    | mul u v hu hv =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      exact ⟨a * b, map_mul _ _ _⟩
  · refine (QuotientGroup.eq_one_iff g).1 ?_
    rw [← QuotientGroup.mk'_apply, ← hback, MonoidHom.comp_apply, hg, map_one]

/-- The centre is the group of the fibre. -/
theorem mem_zpowers_of_mem_center (hP : IsTwoConeGroup q r a b x y h) (hq : 2 ≤ q) (hr : 2 ≤ r)
    {g : P} (hg : g ∈ Subgroup.center P) : g ∈ Subgroup.zpowers h := by
  classical
  obtain ⟨π, -, -, -, hsurj, hker⟩ := hP.exists_proj
  have : ∀ i, Nontrivial (ConeFactor q r i) := fun i => by
    have : Fact (1 < cond i r q) := ⟨by cases i <;> simp <;> omega⟩
    exact inferInstance
  refine hker g (CoprodI.eq_one_of_mem_center (Subgroup.mem_center_iff.2 fun w => ?_))
  obtain ⟨v, rfl⟩ := hsurj w
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hg v]

end IsTwoConeGroup

end Manifold3
