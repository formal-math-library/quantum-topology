import Canon.Lemmas.ModularExtension.EquivalentExtension
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Counting the classes of modular extensions by a numerical invariant

A set on which a function with values in a field is injective, takes values whose quotients
are `n`-th roots of unity, and takes with every value its product with a primitive `n`-th root
of unity, has exactly `n` elements.  For the classes of modular extensions of a braided category
and an invariant of extensions with these properties for `n = 16`, this gives sixteen classes.

## Main results

* `Nat.card_eq_of_injective_of_div_pow_eq_one`: the counting lemma.
* `TensorCat.Mext.card_eq_sixteen_of_charge`: if a complex invariant of the modular extensions
  of `B` is the same on equivalent extensions, separates the classes, has quotients that are
  sixteenth roots of unity, and can be multiplied by a primitive sixteenth root of unity, and
  if `B` has a modular extension, then `Mext B` has sixteen elements.
-/

universe v u

/-- A counting lemma: let `f` be an injective function from a nonempty type `X` to a field, and
`ζ` a primitive `n`-th root of unity, `n ≠ 0`.  If the quotient of any two values of `f` is an
`n`-th root of unity and `ζ` times a value of `f` is a value of `f`, then `X` has exactly `n`
elements. -/
theorem Nat.card_eq_of_injective_of_div_pow_eq_one {X K : Type*} [Field K] {n : ℕ} [NeZero n]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) {f : X → K} (hinj : Function.Injective f)
    (hX : Nonempty X) (hroot : ∀ x y, (f y / f x) ^ n = 1) (hmul : ∀ x, ∃ y, f y = ζ * f x) :
    Nat.card X = n := by
  obtain ⟨x₀⟩ := hX
  have ha : f x₀ ≠ 0 := by
    intro h0
    have h := hroot x₀ x₀
    rw [h0, div_zero, zero_pow (NeZero.ne n)] at h
    exact zero_ne_one h
  have hpow : ∀ i : ℕ, ∃ y, f y = ζ ^ i * f x₀ := by
    intro i
    induction i with
    | zero => exact ⟨x₀, by simp⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨y', hy'⟩ := hmul y
      exact ⟨y', by rw [hy', hy, pow_succ]; ring⟩
  have hrange : Set.range f =
      (fun z => z * f x₀) '' (Polynomial.nthRootsFinset n (1 : K) : Set K) := by
    ext w
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe,
      Polynomial.mem_nthRootsFinset (NeZero.pos n)]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨f y / f x₀, hroot x₀ y, div_mul_cancel₀ _ ha⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      exact hpow i
  rw [← Nat.card_range_of_injective hinj, Nat.card_coe_set_eq, hrange,
    Set.ncard_image_of_injective _ (mul_left_injective₀ ha), Set.ncard_coe_finset,
    hζ.card_nthRootsFinset]

namespace TensorCat

open CategoryTheory

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Sixteen classes from a numerical invariant.  Let `c` be a complex number attached to every
modular extension of `B`, the same for equivalent extensions, and `ζ` a primitive sixteenth
root of unity.  If every value of `c` times `ζ` is a value of `c`, the quotient of any two values
is a sixteenth root of unity, and two extensions with the same value have the same class, then
`Mext B` has exactly sixteen elements, provided `B` has a modular extension. -/
theorem Mext.card_eq_sixteen_of_charge (c : ModularExtension B → ℂ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 16)
    (h1 : ∀ E E' : ModularExtension B, IsEquivalentExtension E.ι E'.ι → c E = c E')
    (h2 : ∀ E : ModularExtension B, ∃ E' : ModularExtension B, c E' = ζ * c E)
    (h3 : ∀ E E' : ModularExtension B, (c E' / c E) ^ 16 = 1)
    (h4 : ∀ E E' : ModularExtension B, c E = c E' → Mext.mk E = Mext.mk E')
    (h : Nonempty (ModularExtension B)) : Nat.card (Mext B) = 16 := by
  have hc : ∀ E E' : ModularExtension B, E.Equivalent E' → c E = c E' := fun E E' hE =>
    h1 E E' hE.isEquivalentExtension
  obtain ⟨E₀⟩ := h
  refine Nat.card_eq_of_injective_of_div_pow_eq_one hζ (f := Quot.lift c hc) ?_ ⟨Mext.mk E₀⟩ ?_ ?_
  · rintro ⟨E⟩ ⟨E'⟩ hEE'
    exact h4 E E' hEE'
  · rintro ⟨E⟩ ⟨E'⟩
    exact h3 E E'
  · rintro ⟨E⟩
    obtain ⟨E', hE'⟩ := h2 E
    exact ⟨Mext.mk E', hE'⟩

end TensorCat
