/-
Products of the actions of the colours of stacked sheets.
-/
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Flips through stacked sheets

Sheets lie in layers over a point of three-space, listed from the bottom, each with the colour
that it has on the negative side of all sheets above it.  Moving to a nearby point whose position
relative to the sheets is given by a bit for each, true for the positive side, changes colours by
the product of the actions of the colours of the sheets with a true bit.  This product does not
depend on an intermediate point: passing first to a point on some of the sheets, and from there
with the colours that these sheets have there, gives the same product.

## Main results

* `Quandle.flipProduct`: the product;
* `Quandle.act'_flipProduct`: it acts by automorphisms;
* `Quandle.flipProduct_eq_mul`: passing through an intermediate point.
-/

open Quandles

namespace Quandle

variable {X : Type*} [Quandle X] {ι : Type*}

/-- The product of the actions of the colours of the sheets with a true bit, the bottom sheet of
the list acting first. -/
def flipProduct : List ι → (ι → Bool) → (ι → X) → Equiv.Perm X
  | [], _, _ => 1
  | i :: l, s, c => flipProduct l s c * if s i then Rack.act' (c i) else 1

/-- Without true bits the product is one. -/
theorem flipProduct_eq_one {l : List ι} {s : ι → Bool} {c : ι → X} (h : ∀ i ∈ l, s i = false) :
    flipProduct l s c = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [flipProduct, ih fun j hj => h j (List.mem_cons_of_mem _ hj), h i List.mem_cons_self]
    simp

/-- The product only sees the bits and colours of its sheets. -/
theorem flipProduct_congr {l : List ι} {s s' : ι → Bool} {c c' : ι → X}
    (h : ∀ i ∈ l, s i = s' i ∧ (s i = true → c i = c' i)) :
    flipProduct l s c = flipProduct l s' c' := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hs, hc⟩ := h i List.mem_cons_self
    rw [flipProduct, flipProduct, ih fun j hj => h j (List.mem_cons_of_mem _ hj), ← hs]
    cases hi : s i
    · rfl
    · rw [if_pos rfl, if_pos rfl, hc hi]

/-- The sheets may be named through another index type. -/
theorem flipProduct_map {κ : Type*} (f : κ → ι) (l : List κ) (s : ι → Bool) (c : ι → X) :
    flipProduct (l.map f) s c = flipProduct l (s ∘ f) (c ∘ f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, flipProduct, flipProduct, ih]; rfl

/-- A product of flips is an automorphism: it carries the action of an element to the action of
its image. -/
theorem act'_flipProduct (l : List ι) (s : ι → Bool) (c : ι → X) (y : X) :
    Rack.act' (flipProduct l s c y) =
      flipProduct l s c * Rack.act' y * (flipProduct l s c)⁻¹ := by
  induction l generalizing y with
  | nil => simp [flipProduct]
  | cons i l ih =>
    rw [flipProduct, Equiv.Perm.mul_apply, ih]
    cases s i
    · simp
    · rw [if_pos rfl, show Rack.act' (c i) y = c i ◃ y from rfl, Rack.ad_conj]
      simp only [mul_inv_rev, mul_assoc]

/-- The colour of the bottom sheet is fixed by its own flip. -/
theorem flipProduct_cons_apply_self (i : ι) (l : List ι) (s : ι → Bool) (c : ι → X) :
    flipProduct (i :: l) s c (c i) = flipProduct l s c (c i) := by
  rw [flipProduct, Equiv.Perm.mul_apply]
  cases s i
  · rfl
  · rw [if_pos rfl]
    exact congrArg _ Quandle.fix

/-- **Passing through an intermediate point.**  The intermediate point lies on the sheets with
`z` true and elsewhere has the bits `s`; there each of these sheets has its colour moved by the
flips of the sheets above it.  Then the product at the final point is that at the intermediate
point followed by that of the sheets through the intermediate point. -/
theorem flipProduct_eq_mul {l : List ι} {z s s' : ι → Bool} {c c' : ι → X}
    (hz : ∀ i ∈ l, z i = true → s i = false) (hs : ∀ i ∈ l, z i = false → s' i = s i)
    (hc : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → z i = true → c' i = flipProduct l₂ s c (c i)) :
    flipProduct l s' c = flipProduct (l.filter z) s' c' * flipProduct l s c := by
  induction l with
  | nil => simp [flipProduct]
  | cons i l ih =>
    have ih' := ih (fun j hj => hz j (List.mem_cons_of_mem _ hj))
      (fun j hj => hs j (List.mem_cons_of_mem _ hj))
      (fun l₁ j l₂ e => hc (i :: l₁) j l₂ (by rw [e]; rfl))
    cases hi : z i
    · rw [List.filter_cons_of_neg (by simp [hi]), flipProduct, flipProduct, ih',
        hs i List.mem_cons_self hi, mul_assoc]
    · rw [List.filter_cons_of_pos hi, flipProduct, flipProduct, flipProduct, ih',
        hz i List.mem_cons_self hi, hc [] i l rfl hi, act'_flipProduct]
      cases s' i <;> simp [mul_assoc]

end Quandle
