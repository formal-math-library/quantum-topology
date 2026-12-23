/-
A positive involution on the category of a quantum group at `exp(πi/(dκ))`.
-/
import Canon.Lemmas.TensorCat.PositiveStar
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron

/-!
# The positive forms on the morphisms of a quantum group category

At `q = exp(πi/(dκ))` the quantum dimensions of the simple objects of the category of a quantum
group are positive, so the category has a conjugate-linear involution reversing composition for
which the quantum trace gives Hermitian positive definite forms on the spaces of morphisms.

## Main results

* `Tilting.quantumGroupCategory.exists_positiveStar`: the involution and its forms.
-/

open QuantumGroup CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace Tilting

universe v

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The category of a quantum group at `q = exp(πi/(dκ))` has a conjugate-linear involution
reversing composition whose forms, the quantum traces of representatives, are Hermitian and
positive definite. -/
theorem quantumGroupCategory.exists_positiveStar (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    ∃ st : ∀ ⦃X Y : quantumGroupCategory C (s ^ C.index)⦄,
        (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X),
      (∀ ⦃X Y : quantumGroupCategory C (s ^ C.index)⦄ (f : X ⟶ Y), st (st f) = f) ∧
      (∀ ⦃X Y Z : quantumGroupCategory C (s ^ C.index)⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
        st (f ≫ g) = st g ≫ st f) ∧
      (∀ ⦃X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory⦄ (f h : X ⟶ Y)
          (f' h' : Y ⟶ X),
        (quantumGroupCategory.functor C (s ^ C.index)).map f' =
          st ((quantumGroupCategory.functor C (s ^ C.index)).map f) →
        (quantumGroupCategory.functor C (s ^ C.index)).map h' =
          st ((quantumGroupCategory.functor C (s ^ C.index)).map h) →
        conj (quantumGroupCategory.trace C (s ^ C.index) X (f ≫ h')) =
          quantumGroupCategory.trace C (s ^ C.index) X (h ≫ f')) ∧
      ∀ ⦃X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory⦄ (f : X ⟶ Y)
          (f' : Y ⟶ X),
        (quantumGroupCategory.functor C (s ^ C.index)).map f' =
          st ((quantumGroupCategory.functor C (s ^ C.index)).map f) →
        (quantumGroupCategory.functor C (s ^ C.index)).map f ≠ 0 →
        ∃ r : ℝ, 0 < r ∧ quantumGroupCategory.trace C (s ^ C.index) X (f ≫ f') = r := by
  obtain ⟨_, _, θ, hθ, hrib⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC.1 s
  obtain ⟨st, h1, h2, h3, h4⟩ :=
    (quantumGroupCategory.isPositiveTwist C hC hκ hs hθ hrib).exists_positiveStar
  have key : ∀ {X : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
      (g : X ⟶ X), TensorCat.endScalar ℂ (TensorCat.ribbonTrace θ
        ((quantumGroupCategory.functor C (s ^ C.index)).map g)) =
      quantumGroupCategory.trace C (s ^ C.index) X g := fun g => by
    rw [quantumGroupCategory.ribbonTrace_functor_map C s hθ,
      TensorCat.endScalar_smul_id ℂ (quantumGroupCategory.id_unit_ne_zero C (s ^ C.index))]
  refine ⟨st, h1, h2, fun X Y f h f' h' ef eh => ?_, fun X Y f f' ef hf => ?_⟩
  · have := h3 ((quantumGroupCategory.functor C (s ^ C.index)).map f)
      ((quantumGroupCategory.functor C (s ^ C.index)).map h)
    rwa [← eh, ← ef, ← Functor.map_comp, ← Functor.map_comp, key, key] at this
  · obtain ⟨r, hr, e⟩ := h4 _ hf
    rw [← ef, ← Functor.map_comp, key] at e
    exact ⟨r, hr, e⟩

end Tilting
