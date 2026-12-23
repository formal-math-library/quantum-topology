import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Products with inverse lines

Let `χ 0` be the unit of a braided category and `χ (n + 1) ⊗ l` be `χ n` for all `n`.  A functor
that turns the product with `l` into an equivalence turns the products with all `χ n` into
equivalences.

## Main result

* `SatakeTheory.MainEquivalence.exists_tensorLeft_comp_iso`
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

/-- **Products with inverse lines.** -/
theorem exists_tensorLeft_comp_iso {𝒩 𝒮 : Type*} [Category* 𝒩] [Preadditive 𝒩] [Category* 𝒮]
    [MonoidalCategory 𝒮] [BraidedCategory 𝒮] {e : 𝒮 ⥤ 𝒩} {Λ : 𝒩 ⥤ 𝒩} [Λ.Additive]
    [Λ.IsEquivalence] {l : 𝒮} (t : tensorLeft l ⋙ e ≅ e ⋙ Λ) {χ : ℕ → 𝒮} (i : χ 0 ≅ 𝟙_ 𝒮)
    (p : ∀ n, χ (n + 1) ⊗ l ≅ χ n) (n : ℕ) : ∃ Λ₀ : 𝒩 ⥤ 𝒩, Λ₀.Additive ∧ Λ₀.IsEquivalence ∧
      Nonempty (tensorLeft (χ n) ⋙ e ≅ e ⋙ Λ₀) := by
  induction n with
  | zero => exact ⟨𝟭 𝒩, inferInstance, inferInstance,
      ⟨Functor.isoWhiskerRight ((tensoringLeft 𝒮).mapIso i ≪≫ leftUnitorNatIso 𝒮) e⟩⟩
  | succ n h =>
    obtain ⟨Λ₀, _, _, ⟨t₀⟩⟩ := h
    have : Λ.asEquivalence.functor.Additive := ‹Λ.Additive›
    have : Λ.inv.Additive := Λ.asEquivalence.inverse_additive
    refine ⟨Λ₀ ⋙ Λ.inv, inferInstance, inferInstance, ⟨?_⟩⟩
    let j : tensorLeft (χ (n + 1)) ⋙ tensorLeft l ≅ tensorLeft (χ n) :=
      (tensorLeftTensor l (χ (n + 1))).symm ≪≫ (tensoringLeft 𝒮).mapIso (β_ l (χ (n + 1)) ≪≫ p n)
    exact Functor.isoWhiskerLeft (tensorLeft (χ (n + 1)) ⋙ e) Λ.asEquivalence.unitIso ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (tensorLeft (χ (n + 1))) t.symm ≪≫
        Functor.isoWhiskerRight j e ≪≫ t₀) Λ.inv

end SatakeTheory.MainEquivalence
