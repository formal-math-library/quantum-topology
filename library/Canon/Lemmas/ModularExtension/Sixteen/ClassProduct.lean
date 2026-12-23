import Canon.Lemmas.ModularExtension.Sixteen.ProductLaws

/-!
# Classes of modular extensions of super vector spaces and their products

The class of a modular extension of the category `sVec` of super vector spaces in
`TensorCat.Mext` is determined by its braiding invariant `TensorCat.Sixteen.IsInvariant`, a
sixteenth root of unity, and every sixteenth root of unity `ξ` is the invariant of the standard
extension `TensorCat.Sixteen.std ξ`.  So the classes are those of the sixteen standard
extensions, each once, and every function of sixteenth roots of unity is a function of classes.
A product over `sVec` of two modular extensions (`TensorCat.IsProductOverSVec`) has the product
of their invariants: the classes of products are computed by multiplying roots of unity.
-/

namespace TensorCat

namespace Sixteen

open CategoryTheory

variable {E E' E₁ E₂ E₃ : ModularExtension SVec.1}

/-- Two modular extensions of `sVec` have the same class in `Mext(sVec)` exactly when their
braiding invariants are equal. -/
theorem mk_eq_mk_iff_of_isInvariant {ξ ξ' : ℂ} (h : IsInvariant E.ι ξ)
    (h' : IsInvariant E'.ι ξ') : Mext.mk E = Mext.mk E' ↔ ξ = ξ' := by
  constructor
  · intro e
    exact E'.isMinimalExtension.isInvariant_unique (h.of_mk_eq e) h'
  · rintro rfl
    exact mk_eq_mk_of_isInvariant h h'

/-- The braiding invariant of the standard modular extension `std ξ` is `ξ`. -/
theorem isInvariant_std (ξ : {ξ : ℂ // ξ ^ 16 = 1}) : IsInvariant (std ξ).ι ξ.1 :=
  (hasType_std ξ).isInvariant

/-- The standard modular extensions of different sixteenth roots of unity have different
classes in `Mext(sVec)`. -/
theorem mk_std_injective :
    Function.Injective fun ξ : {ξ : ℂ // ξ ^ 16 = 1} => Mext.mk (std ξ) := fun ξ ξ' e =>
  Subtype.ext ((mk_eq_mk_iff_of_isInvariant (isInvariant_std ξ) (isInvariant_std ξ')).1 e)

/-- Every class in `Mext(sVec)` is the class of a standard modular extension `std ξ`. -/
theorem exists_eq_mk_std (x : Mext SVec.1) : ∃ ξ : {ξ : ℂ // ξ ^ 16 = 1}, x = Mext.mk (std ξ) := by
  induction x using Quot.ind with
  | mk E =>
    obtain ⟨ξ, hξ⟩ := E.isMinimalExtension.exists_isInvariant
    exact ⟨⟨ξ, E.isMinimalExtension.pow_sixteen_of_isInvariant hξ⟩,
      (mk_eq_mk_iff_of_isInvariant hξ (isInvariant_std _)).2 rfl⟩

/-- A product over `sVec` of modular extensions of the classes of `std ξ₁` and `std ξ₂` has the
class of `std (ξ₁ ξ₂)`. -/
theorem mk_eq_mk_std_of_isProductOverSVec (h : IsProductOverSVec E₁ E₂ E₃)
    {ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}} (e₁ : Mext.mk E₁ = Mext.mk (std ξ₁))
    (e₂ : Mext.mk E₂ = Mext.mk (std ξ₂)) (h₃ : ξ₃.1 = ξ₁.1 * ξ₂.1) :
    Mext.mk E₃ = Mext.mk (std ξ₃) :=
  (mk_eq_mk_iff_of_isInvariant
    (isInvariant_mul_of_isProductOverSVec h ((isInvariant_std ξ₁).of_mk_eq e₁.symm)
      ((isInvariant_std ξ₂).of_mk_eq e₂.symm)) (isInvariant_std ξ₃)).2 h₃.symm

/-- Every function of two sixteenth roots of unity is a function of classes: some map of
`Mext(sVec)` sends the classes of `std ξ₁` and `std ξ₂` to the class of `std (φ ξ₁ ξ₂)`. -/
theorem exists_map_mk_std
    (φ : {ξ : ℂ // ξ ^ 16 = 1} → {ξ : ℂ // ξ ^ 16 = 1} → {ξ : ℂ // ξ ^ 16 = 1}) :
    ∃ m : Mext SVec.1 → Mext SVec.1 → Mext SVec.1,
      ∀ ξ₁ ξ₂, m (Mext.mk (std ξ₁)) (Mext.mk (std ξ₂)) = Mext.mk (std (φ ξ₁ ξ₂)) := by
  classical
  refine ⟨fun x y => Mext.mk (std (φ (exists_eq_mk_std x).choose (exists_eq_mk_std y).choose)),
    fun ξ₁ ξ₂ => ?_⟩
  have h₁ := mk_std_injective (exists_eq_mk_std (Mext.mk (std ξ₁))).choose_spec
  have h₂ := mk_std_injective (exists_eq_mk_std (Mext.mk (std ξ₂))).choose_spec
  change Mext.mk (std (φ _ _)) = _
  rw [← h₁, ← h₂]

end Sixteen

end TensorCat
