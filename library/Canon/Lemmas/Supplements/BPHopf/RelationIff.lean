/-
The relations of the free category on a BP Hopf algebra hold for the structure morphisms only.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer
import Canon.Lemmas.CategoryTheory.BPHopf.Universal

/-!
# The relations of the free category on a BP Hopf algebra

Morphisms between the tensor powers of an object satisfy the relations exactly when they are the
structure morphisms of a BP Hopf algebra on it.  So no axiom is missing among the relations, and
none is imposed that a BP Hopf algebra does not satisfy.

## Main results

* `Supplements.relation_iff_exists_opInterp`: the values of the generators that satisfy the
  relations.
-/

universe v u

open CategoryTheory MonoidalCategory PROB PROB.Presented FreeBPHopfCat BPHopfObj.Transfer
open scoped MonObj ComonObj HopfObj

namespace Supplements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- **Morphisms interpret the generators so that the relations hold exactly when they are the
structure morphisms of a BP Hopf algebra.** -/
theorem relation_iff_exists_opInterp (I : ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b)) :
    (∀ a b f g, Relation a b f g → Word.interp X I f = Word.interp X I g) ↔
      ∃ H : BPHopfObj X, I = H.opInterp := by
  refine ⟨fun h => ?_, fun ⟨H, hH⟩ => hH ▸ H.interp_relation⟩
  obtain ⟨H, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    exists_image (liftOfInterp h) bpHopfObj (show (liftOfInterp h).obj gen ≅ X from λ_ X)
  let := H.hopf
  have hS : I 1 1 .antipode = (λ_ X).hom ≫ 𝒮[X] ≫ (λ_ X).inv := by
    rw [h₅]
    change I 1 1 .antipode = (λ_ X).hom ≫ ((λ_ X).inv ≫ I 1 1 .antipode ≫ (λ_ X).hom) ≫
      (λ_ X).inv
    monoidal
  have hv : I 1 1 .ribbon = (λ_ X).hom ≫ H.ribbon.hom ≫ (λ_ X).inv := by
    rw [h₆]
    change I 1 1 .ribbon = (λ_ X).hom ≫ ((λ_ X).inv ≫ I 1 1 .ribbon ≫ (λ_ X).hom) ≫ (λ_ X).inv
    monoidal
  refine ⟨H, ?_⟩
  funext a b g
  cases g
  case mul =>
    change I 2 1 .mul = (λ_ X).hom ▷ X ≫ μ[X] ≫ (λ_ X).inv
    rw [h₁]
    change I 2 1 .mul = (λ_ X).hom ▷ X ≫ ((((λ_ X).inv ⊗ₘ (λ_ X).inv) ≫ (tpowAdd X 1 1).hom) ≫
      I 2 1 .mul ≫ (λ_ X).hom) ≫ (λ_ X).inv
    simp only [tpowAdd, tpow, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    monoidal
  case unit =>
    change I 0 1 .unit = η[X] ≫ (λ_ X).inv
    rw [h₂]
    change I 0 1 .unit = (𝟙 (𝟙_ C) ≫ I 0 1 .unit ≫ (λ_ X).hom) ≫ (λ_ X).inv
    monoidal
  case comul =>
    change I 1 2 .comul = (λ_ X).hom ≫ Δ[X] ≫ (λ_ X).inv ▷ X
    rw [h₃]
    change I 1 2 .comul = (λ_ X).hom ≫ ((λ_ X).inv ≫ I 1 2 .comul ≫ (tpowAdd X 1 1).inv ≫
      ((λ_ X).hom ⊗ₘ (λ_ X).hom)) ≫ (λ_ X).inv ▷ X
    simp only [tpowAdd, tpow, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
    monoidal
  case counit =>
    change I 1 0 .counit = (λ_ X).hom ≫ ε[X]
    rw [h₄]
    change I 1 0 .counit = (λ_ X).hom ≫ (λ_ X).inv ≫ I 1 0 .counit ≫ 𝟙 (𝟙_ C)
    monoidal
  case antipode => exact hS
  case antipodeInv =>
    change I 1 1 .antipodeInv = (λ_ X).hom ≫ H.antipodeInv ≫ (λ_ X).inv
    have e : I 1 1 .antipodeInv ≫ I 1 1 .antipode = 𝟙 _ := h 1 1 _ _ .antipodeInv_antipode
    calc I 1 1 .antipodeInv = I 1 1 .antipodeInv ≫ ((λ_ X).hom ≫ 𝒮[X] ≫ (λ_ X).inv) ≫
          (λ_ X).hom ≫ H.antipodeInv ≫ (λ_ X).inv := by
          simp [reassoc_of% H.antipode_antipodeInv]
      _ = _ := by rw [← hS, reassoc_of% e]
  case integral =>
    change I 1 0 .integral = (λ_ X).hom ≫ H.integral
    rw [h₇]
    change I 1 0 .integral = (λ_ X).hom ≫ (λ_ X).inv ≫ I 1 0 .integral ≫ 𝟙 (𝟙_ C)
    monoidal
  case cointegral =>
    change I 0 1 .cointegral = H.cointegral ≫ (λ_ X).inv
    rw [h₈]
    change I 0 1 .cointegral = (𝟙 (𝟙_ C) ≫ I 0 1 .cointegral ≫ (λ_ X).hom) ≫ (λ_ X).inv
    monoidal
  case ribbon => exact hv
  case ribbonInv =>
    change I 1 1 .ribbonInv = (λ_ X).hom ≫ H.ribbon.inv ≫ (λ_ X).inv
    have e : I 1 1 .ribbonInv ≫ I 1 1 .ribbon = 𝟙 _ := h 1 1 _ _ .ribbonInv_ribbon
    calc I 1 1 .ribbonInv = I 1 1 .ribbonInv ≫ ((λ_ X).hom ≫ H.ribbon.hom ≫ (λ_ X).inv) ≫
          (λ_ X).hom ≫ H.ribbon.inv ≫ (λ_ X).inv := by simp
      _ = _ := by rw [← hv, reassoc_of% e]
  case copairing =>
    change I 0 2 .copairing = H.copairing ≫ (λ_ X).inv ▷ X
    rw [h₉]
    change I 0 2 .copairing = (𝟙 (𝟙_ C) ≫ I 0 2 .copairing ≫ (tpowAdd X 1 1).inv ≫
      ((λ_ X).hom ⊗ₘ (λ_ X).hom)) ≫ (λ_ X).inv ▷ X
    simp only [tpowAdd, tpow, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
    monoidal

end Supplements
