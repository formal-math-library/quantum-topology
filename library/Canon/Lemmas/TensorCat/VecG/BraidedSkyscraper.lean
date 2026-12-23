/-
Braided skyscraper categories as categories of graded vector spaces.
-/
import Canon.CategoryTheory.Monoidal.Braided.TwistedSkyscraper
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.VecG.SingleBraiding

/-!
# Models of the braided skyscraper categories

For an abelian group `X` and an abelian 3-cocycle `(ω, c)` on it, the vector spaces graded by
`X` with finite support, with the associativity constraint `ω` and the braiding `c`, are a
braided skyscraper category whose ribbon function is `x ↦ c(x, x)`.

* `TwistedSkyscraper.BraidedSkyscraperCategory.ofAbelianCocycle`: this category.
* `TwistedSkyscraper.semionCocycle`, `TwistedSkyscraper.semionCocycle_braid_one`: the abelian
  3-cocycle on `ℤ / 2` with `c(1, 1) = i`.
-/

universe w

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TwistedSkyscraper

open TensorCat TensorCat.VecG

/-- The braided skyscraper category of an abelian 3-cocycle `(ω, c)` on an abelian group `X`:
the vector spaces graded by `X` with finite support, with the associativity constraint `ω` and
the braiding `c`.  Its ribbon function is `x ↦ c(x, x)`. -/
noncomputable def BraidedSkyscraperCategory.ofAbelianCocycle {X : Type w} [AddCommGroup X]
    (ζ : mulAbelianCocycles₃ (Multiplicative X) ℂˣ) (q : X → ℂ)
    (hq : ∀ x, (ζ.1.2 (Multiplicative.ofAdd x) (Multiplicative.ofAdd x) : ℂ) = q x) :
    BraidedSkyscraperCategory.{max 1 w, 0} X q where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)
  sky x := single ℂ (mulAbelianCocycles₃.toCocycle ζ) (Multiplicative.ofAdd x)
  finrank_endo x := by
    classical
    rw [finrank_single_hom_single, if_pos rfl]
  hom_eq_zero x y hxy f :=
    single_hom_eq_zero (fun h => hxy (Multiplicative.ofAdd.injective h)) f
  generates Y := by
    obtain ⟨n, c, B, ⟨hB⟩, ⟨e⟩⟩ := exists_bicone_single Y
    exact ⟨n, fun i => (c i).toAdd, ⟨e ≪≫ biproduct.uniqueUpToIso _ hB⟩⟩
  tensor x y := nonempty_single_tensor_single_iso _ _
  unit := nonempty_unit_iso_single
  selfBraiding x := (braiding_hom_single_self ζ _).trans (by rw [hq])

/-- The imaginary unit as a unit of the complex numbers. -/
noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The abelian 3-cocycle of the semion on `ℤ / 2`: `ω(1, 1, 1) = -1` and `c(1, 1) = i`. -/
noncomputable def semionCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  mulAbelianCocycles₃.cyclic unitI
    (Units.ext (by simp [unitI, Complex.I_pow_four]))
    (Units.ext (by simp [unitI, Complex.I_pow_four]))

/-- The braiding scalar of the semion at the point `1` is `i`. -/
theorem semionCocycle_braid_one :
    (semionCocycle.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂ) = Complex.I := by
  show ((unitI ^ ((1 : ZMod 2).val * (1 : ZMod 2).val) : ℂˣ) : ℂ) = Complex.I
  have h : (1 : ZMod 2).val = 1 := rfl
  rw [h, mul_one, pow_one]
  rfl

/-- The braiding scalar of the semion at the point `0` is `1`. -/
theorem semionCocycle_braid_zero :
    (semionCocycle.1.2 (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 0) : ℂ) = 1 := by
  show ((unitI ^ ((0 : ZMod 2).val * (0 : ZMod 2).val) : ℂˣ) : ℂ) = 1
  have h : (0 : ZMod 2).val = 0 := rfl
  rw [h, mul_zero, pow_zero, Units.val_one]

end TwistedSkyscraper
