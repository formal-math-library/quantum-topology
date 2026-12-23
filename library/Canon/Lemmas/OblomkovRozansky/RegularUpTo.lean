/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.TriangularSequence
import Mathlib.Tactic.LinearCombination

/-!
# Elements regular up to powers of an element

An element is regular on a quotient up to powers of `D` if it is not a zero divisor there once `D`
is inverted. Two such elements may be exchanged in a sequence, and so an equation linear in a
variable is regular as soon as its coefficient is.

## Main definitions

* `OblomkovRozansky.IsRegularUpTo`: regular up to powers of `D`.

## Main results

* `OblomkovRozansky.IsRegularUpTo.swap`, `OblomkovRozansky.IsRegularUpTo.of_linear`.
* `OblomkovRozansky.IsRegularUpTo.map`: such an element is regular in the localisation.
-/

noncomputable section

open MvPolynomial

namespace OblomkovRozansky

variable {R : Type*} [CommRing R] {D a b g : R} {S : Set R}

/-- The element `g` is a nonzerodivisor modulo the ideal of `S`, up to powers of `D`. -/
def IsRegularUpTo (D : R) (S : Set R) (g : R) : Prop :=
  ∀ h, g * h ∈ Ideal.span S → ∃ n, D ^ n * h ∈ Ideal.span S

namespace IsRegularUpTo

/-- If `a` is regular and `b` is regular after `a`, then `a` is regular after `b`. -/
theorem swap (ha : IsRegularUpTo D S a) (hb : IsRegularUpTo D (insert a S) b) :
    IsRegularUpTo D (insert b S) a := fun h hh => by
  obtain ⟨y, s, hs, hys⟩ := Ideal.mem_span_insert.1 hh
  have hby : b * y = h * a + -s := by linear_combination -hys
  obtain ⟨n, hn⟩ := hb y (Ideal.mem_span_insert.2 ⟨h, -s, neg_mem hs, hby⟩)
  obtain ⟨y', s', hs', hy'⟩ := Ideal.mem_span_insert.1 hn
  obtain ⟨m, hm⟩ := ha (D ^ n * h - y' * b) (by
    rw [show a * (D ^ n * h - y' * b) = D ^ n * s + b * s' by
      linear_combination D ^ n * hys + b * hy']
    exact add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_left _ _ hs'))
  refine ⟨m + n, Ideal.mem_span_insert.2 ⟨D ^ m * y', D ^ m * (D ^ n * h - y' * b), hm, ?_⟩⟩
  ring

/-- Products of regular elements are regular. -/
theorem mul (ha : IsRegularUpTo D S a) (hb : IsRegularUpTo D S b) :
    IsRegularUpTo D S (a * b) := fun h hh => by
  obtain ⟨n, hn⟩ := ha (b * h) (by rwa [← mul_assoc])
  obtain ⟨m, hm⟩ := hb (D ^ n * h) (by rwa [mul_left_comm])
  exact ⟨m + n, by rwa [pow_add, mul_assoc]⟩

/-- Only the class modulo the ideal matters. -/
theorem congr (ha : IsRegularUpTo D S a) (h : b - a ∈ Ideal.span S) :
    IsRegularUpTo D S b := fun x hx => ha x (by
  rw [show a * x = b * x - (b - a) * x by ring]
  exact sub_mem hx (Ideal.mul_mem_right _ _ h))

/-- In the localisation at `D` such an element is regular. -/
theorem map (hg : IsRegularUpTo D S g) {T : Type*} [CommRing T] [Algebra R T]
    [IsLocalization.Away D T] {z : T}
    (hz : algebraMap R T g * z ∈ (Ideal.span S).map (algebraMap R T)) :
    z ∈ (Ideal.span S).map (algebraMap R T) := by
  obtain ⟨⟨x, ⟨_, l, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers D) z
  have hgx : algebraMap R T (g * x) ∈ (Ideal.span S).map (algebraMap R T) := by
    rw [map_mul, ← hx, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ hz
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers D) T _ _).1 hgx
  obtain ⟨n, hn⟩ := hg (D ^ m * x) (by rwa [mul_left_comm])
  have hu : IsUnit (algebraMap R T (D ^ l)) :=
    IsLocalization.map_units T (⟨_, l, rfl⟩ : Submonoid.powers D)
  rw [← Ideal.mul_unit_mem_iff_mem _ hu, hx]
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers D) T _ _).2
    ⟨_, ⟨n + m, rfl⟩, show D ^ (n + m) * x ∈ _ by rwa [pow_add, mul_assoc]⟩

end IsRegularUpTo

section Polynomial

variable {B σ : Type*} [CommRing B] {D c g : MvPolynomial σ B} {S : Set (MvPolynomial σ B)}
  {v : σ}

/-- A polynomial linear in a variable free of the ideal is regular if its coefficient is. -/
theorem IsRegularUpTo.of_linear (hS : S ⊆ (freeOf B v : Set (MvPolynomial σ B)))
    (hc : c ∈ freeOf B v) (hr : g - c * X v ∈ freeOf B v) (h : IsRegularUpTo D S c) :
    IsRegularUpTo D S g := fun f hf => by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_linear hS hc hr (add_sub_cancel _ _).symm hf
  clear hf hc hr hS
  induction n generalizing f with
  | zero => exact ⟨0, by simpa using hn⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := h (c ^ n * f) (by rwa [← mul_assoc, ← pow_succ'])
    obtain ⟨k, hk⟩ := ih (D ^ m * f) (by rwa [mul_left_comm])
    exact ⟨k + m, by rwa [pow_add, mul_assoc]⟩

/-- A polynomial linear in a variable free of the ideal with a unit coefficient is regular. -/
theorem isRegularUpTo_of_isUnit (hS : S ⊆ (freeOf B v : Set (MvPolynomial σ B))) (hcu : IsUnit c)
    (hc : c ∈ freeOf B v) (hr : g - c * X v ∈ freeOf B v) : IsRegularUpTo D S g :=
  .of_linear hS hc hr fun h hh => ⟨0, by
    rw [pow_zero, one_mul]
    exact (Ideal.unit_mul_mem_iff_mem _ hcu).1 hh⟩

/-- A variable free of the ideal is regular. -/
theorem isRegularUpTo_X (hS : S ⊆ (freeOf B v : Set (MvPolynomial σ B))) :
    IsRegularUpTo D S (X v) :=
  isRegularUpTo_of_isUnit hS isUnit_one (one_mem _) (by simp)

/-- A polynomial linear in variables free of the ideal, whose coefficients have `D` in their
radical, is regular. -/
theorem isRegularUpTo_of_family {κ : Type*} (v : κ → σ) (c : κ → MvPolynomial σ B)
    (hS : ∀ k, S ⊆ (freeOf B (v k) : Set (MvPolynomial σ B))) (hc : ∀ k, c k ∈ freeOf B (v k))
    (hr : ∀ k, g - c k * X (v k) ∈ freeOf B (v k))
    (hD : D ∈ (Ideal.span S ⊔ Ideal.span (Set.range c)).radical) : IsRegularUpTo D S g :=
  fun _ hh => exists_pow_mul_mem_of_linear_family v c hS hc hr hD hh

end Polynomial

end OblomkovRozansky
