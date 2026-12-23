/-
Laws of twists and band sums on systems of curves.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Order.Iterate
import Mathlib.Tactic

/-!
# Laws of twists and band sums

For a curve `c` two curves across it have a twist `d c x y`, additive up to a constant, bounded by
their crossings, and kept up to sign by the group; twists along a multicurve shift it.  A curve
has band sums along a multicurve: they cross other curves little more than it does, and together
with the twists they bound its crossings with every curve.  These laws give, in
`Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Complete` and
`Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Joined`, the two properties of the toolkit which
concern twists.

## Main definitions

* `NormalSurfaces.Conjugacy.TwistLaws`: the laws.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Conjugacy

variable {A Γ : Type*} [Group A] [MulAction A Γ]

/-- What is used of twists, band sums and markings. -/
structure TwistLaws (D : CurveData A Γ) (H : ℕ) (f : ℕ → ℕ) (d : Γ → Γ → Γ → ℤ) : Prop where
  /-- The bound grows. -/
  le_f : ∀ n, n ≤ f n
  /-- The bound is monotone. -/
  mono_f : Monotone f
  /-- The bound exceeds the elementary operations. -/
  op_le_f : ∀ {x y N}, x ≤ N → y ≤ N → x ^ y ≤ f N ∧ x * y ≤ f N ∧ x + y + 2 ≤ f N
  small_mono : ∀ {M N g}, D.small M g → M ≤ N → D.small N g
  small_inv : ∀ {N g}, D.small N g → D.small N g⁻¹
  len_smul : ∀ g a c, D.len (g * a) (g • c) = D.len a c
  one_le_len : ∀ a c, 1 ≤ D.len a c
  len_mul_le : ∀ {N g} a c, D.small N g → D.len (a * g) c ≤ N * D.len a c
  inter_comm : ∀ c x, D.inter c x = D.inter x c
  inter_self : ∀ c, D.inter c c = 0
  inter_smul : ∀ (g : A) c x, D.inter (g • c) (g • x) = D.inter c x
  isMulti_iff : ∀ C, D.IsMulti C ↔ ∀ x ∈ C, ∀ y ∈ C, D.inter x y = 0
  card_le : ∀ {C}, D.IsMulti C → C.card ≤ H
  card_family : ∀ a, (D.family a).card ≤ H
  len_family : ∀ a, ∀ x ∈ D.family a, D.len a x ≤ f H
  len_le_weight : ∀ a c, D.len a c ≤ f H * D.weight (D.family a) c
  inter_le : ∀ {N} a c x, D.len a c ≤ N → D.len a x ≤ N → D.inter c x ≤ f N
  /-- A marking is moved little when the images of its family are short in it. -/
  small_conj_of_len : ∀ {N g} a, (∀ x ∈ D.family a, D.len a (g • x) ≤ N) →
    D.small (f N) (a⁻¹ * g * a)
  /-- Two curves off a multicurve with small weights on a filling family cross little. -/
  inter_le_of_fills : ∀ {C c x P N}, D.IsMulti C → D.Off C c → D.Off C x → D.Fills C P →
    D.weight P c ≤ N → D.weight P x ≤ N → H ≤ N → D.inter c x ≤ f N
  abs_twist_le : ∀ {c x y}, D.inter c x ≠ 0 → D.inter c y ≠ 0 →
    (d c x y).natAbs ≤ H * (D.inter x y + 1)
  twist_add : ∀ {c x y z}, D.inter c x ≠ 0 → D.inter c y ≠ 0 → D.inter c z ≠ 0 →
    (d c x z - (d c x y + d c y z)).natAbs ≤ H
  /-- The group keeps twists up to sign. -/
  twist_smul : ∀ (g : A) {c x y}, D.inter c x ≠ 0 → D.inter c y ≠ 0 →
    (d (g • c) (g • x) (g • y)).natAbs ≤ (d c x y).natAbs + H
  /-- The twists along a multicurve. -/
  exists_twist : ∀ {C}, D.IsMulti C → ∀ s : Γ → ℤ, ∃ g : A,
    (∀ x, (∀ c ∈ C, D.inter c x = 0) → g • x = x) ∧
      ∀ c ∈ C, ∀ x y, D.inter c x ≠ 0 → D.inter c y ≠ 0 →
        (d c (g • x) y - (d c x y - s c)).natAbs ≤ H
  /-- The band sums of a curve along a multicurve. -/
  exists_bands : ∀ {C}, D.IsMulti C → ∀ y, ∃ Z : Finset Γ, Z.card ≤ H * (D.weight C y + 1) ∧
    (∀ z ∈ Z, z ∈ C ∨ D.Off C z) ∧
      (∀ q, ∀ z ∈ Z, D.inter q z ≤ H * (D.inter q y + D.weight C q)) ∧
        ∀ x, x ∉ C → D.inter x y ≤ H * ((D.weight C y + 1) * ∑ z ∈ Z, D.inter x z +
          ∑ c ∈ C, D.inter c x * D.inter c y * ((d c x y).natAbs + 1))
  /-- A multicurve off which there is no curve is short in some marking. -/
  exists_marking_of_maximal : ∀ {C}, D.IsMulti C → (∀ c, ¬ D.Off C c) →
    ∃ m, ∀ c ∈ C, D.len m c ≤ f H

namespace TwistLaws

variable {D : CurveData A Γ} {H : ℕ} {f : ℕ → ℕ} {d : Γ → Γ → Γ → ℤ} {C : Finset Γ} {M N : ℕ}

/-- An iterate of the bound grows. -/
theorem le_iterate (L : TwistLaws D H f d) (k N : ℕ) : N ≤ f^[k] N :=
  Function.id_le_iterate_of_id_le L.le_f k N

/-- Iterates of the bound are monotone in the exponent and the argument. -/
theorem iterate_le_iterate (L : TwistLaws D H f d) {k l M N : ℕ} (hkl : k ≤ l) (hMN : M ≤ N) :
    f^[k] M ≤ f^[l] N :=
  (Function.monotone_iterate_of_id_le L.le_f hkl M).trans (L.mono_f.iterate l hMN)

/-- A product costs one step of the bound. -/
theorem mul_le (L : TwistLaws D H f d) {x y k : ℕ} (hx : x ≤ f^[k] N) (hy : y ≤ f^[k] N) :
    x * y ≤ f^[k + 1] N := by
  rw [Function.iterate_succ_apply']
  exact (L.op_le_f hx hy).2.1

/-- A sum costs one step of the bound. -/
theorem add_le (L : TwistLaws D H f d) {x y k : ℕ} (hx : x ≤ f^[k] N) (hy : y ≤ f^[k] N) :
    x + y + 2 ≤ f^[k + 1] N := by
  rw [Function.iterate_succ_apply']
  exact (L.op_le_f hx hy).2.2

/-- Every curve has a curve of each family across it. -/
theorem exists_mem_family (L : TwistLaws D H f d) (a : A) (c : Γ) :
    ∃ x ∈ D.family a, D.inter c x ≠ 0 := by
  by_contra! h
  have h0 := (L.one_le_len a c).trans (L.len_le_weight a c)
  rw [show D.weight (D.family a) c = 0 from
    Finset.sum_eq_zero fun x hx => by rw [L.inter_comm]; exact h x hx, mul_zero] at h0
  exact absurd h0 (by decide)

/-- Weights are bounded by the cardinality times a bound of the crossings. -/
theorem weight_le {F : Finset Γ} {c : Γ} (h : ∀ x ∈ F, D.inter x c ≤ N) :
    D.weight F c ≤ F.card * N :=
  (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, smul_eq_mul])

/-- A curve off a multicurve has weight zero on it. -/
theorem weight_eq_zero_of_off {c : Γ} (h : D.Off C c) : D.weight C c = 0 :=
  Finset.sum_eq_zero fun x hx => h.2 x hx

/-- Lengths in near markings are comparable. -/
theorem len_le_of_near (L : TwistLaws D H f d) {a b : A} (h : D.Near N a b) (c : Γ) :
    D.len b c ≤ N * D.len a c ∧ D.len a c ≤ N * D.len b c := by
  constructor
  · have := L.len_mul_le a c h
    rwa [mul_inv_cancel_left] at this
  · have := L.len_mul_le b c (L.small_inv h)
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this

/-- A self twist is small. -/
theorem twist_self (L : TwistLaws D H f d) {c x : Γ} (hx : D.inter c x ≠ 0) :
    (d c x x).natAbs ≤ H := by
  simpa [L.inter_self] using L.abs_twist_le hx hx

/-- Twists are antisymmetric up to a constant. -/
theorem twist_swap (L : TwistLaws D H f d) {c x y : Γ} (hx : D.inter c x ≠ 0)
    (hy : D.inter c y ≠ 0) : (d c x y + d c y x).natAbs ≤ 2 * H := by
  have h₁ := L.twist_add hx hy hx
  have h₂ := L.twist_self hx
  omega

end TwistLaws

end NormalSurfaces.Conjugacy
