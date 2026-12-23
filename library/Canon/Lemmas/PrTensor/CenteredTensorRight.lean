/-
Tensoring with an object of a braided tensor category as an endomorphism of the identity
centered bimodule category of its regular central algebra.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Centered

/-!
# Tensoring with a transparent object is a centered bimodule functor

Let `A` be a braided tensor category in the presentable setting. Tensoring on the right with
an object `w` is a bimodule functor from the regular bimodule category of `A` to itself,
`PrTensor.BimodCatB.tensorRightHom A w`: its right lineator braids the acting object past `w`.
With respect to the centered structure of the identity centered bimodule category of the
regular central algebra of `A`, whose central functor is `(a, b) ↦ (a, β_{a,-}) ⊗
(b, β_{-,b}⁻¹)`, this functor is centered exactly when the braiding of `a ⊗ b` with `w` is
the half-braiding of the central object, that is when `β_{b,w} = β_{w,b}⁻¹` for all `b`: the
object `w` is transparent.

## Main results

* `PrTensorLemmas.halfBraiding_whiskerRight_comp_braiding_iff`,
  `PrTensorLemmas.braiding_tensor_left_eq_iff`: the two steps of the calculation, in a
  braided category.
* `PrTensor.CenteredBimod.exists_hom_toHom_eq_tensorRightHom_iff`: tensoring with `w` is a
  morphism of centered bimodule categories if and only if `w` is transparent.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- For an object `X` of the Drinfeld centre of a braided category and objects `m`, `w`, the
half-braiding of `X` with `m ⊗ w` is the half-braiding with `m` followed by the braiding of
`X` with `w` exactly when, after tensoring with `m`, the braiding of `X` with `w` is the
half-braiding of `X` with `w`. -/
theorem halfBraiding_whiskerRight_comp_braiding_iff (X : Center C) (m w : C) :
    ((X.2.β m).hom ▷ w) ≫ (α_ m X.1 w).hom ≫ (m ◁ (β_ X.1 w).hom) ≫ (α_ m w X.1).inv =
        (α_ X.1 m w).hom ≫ (X.2.β (m ⊗ w)).hom ↔
      m ◁ (β_ X.1 w).hom = m ◁ (X.2.β w).hom := by
  rw [X.2.monoidal m w]
  constructor
  · intro h
    have h1 := congrArg (fun t => (α_ m X.1 w).inv ≫ ((X.2.β m).inv ▷ w) ≫ t ≫
      (α_ m w X.1).hom) h
    simpa using h1
  · intro h
    rw [h]
    simp

/-- In a braided category the braiding of `a ⊗ b` with `w` is the composite that braids `b`
past `w` by the inverse of the braiding of `w` with `b` and `a` past `w` by the braiding,
exactly when, after tensoring with `a`, the braiding of `b` with `w` is the inverse of the
braiding of `w` with `b`. -/
theorem braiding_tensor_left_eq_iff (a b w : C) :
    (β_ (a ⊗ b) w).hom = (α_ a b w).hom ≫ (a ◁ (β_ w b).inv) ≫ (α_ a w b).inv ≫
        ((β_ a w).hom ▷ b) ≫ (α_ w a b).hom ↔
      a ◁ (β_ b w).hom = a ◁ (β_ w b).inv := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  constructor
  · intro h
    have h1 := congrArg (fun t => (α_ a b w).inv ≫ t ≫ (α_ w a b).inv ≫
      ((β_ a w).inv ▷ b) ≫ (α_ a w b).hom) h
    simpa using h1
  · intro h
    rw [h]

end PrTensorLemmas

namespace PrTensor

open CategoryTheory MonoidalCategory PrTensorLemmas

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace CenteredBimod

/-- Tensoring on the right with an object `w` of a braided tensor category `A` is a
morphism of centered bimodules, from the identity centered bimodule of the regular central
algebra of `A` to itself, exactly when `w` is transparent: its double braiding with every
object of `A` is the identity. -/
theorem exists_hom_toHom_eq_tensorRightHom_iff (A : BrTensCat k) (w : A.carrier) :
    (∃ F : regular (regularCentralAlg A) ⟶ regular (regularCentralAlg A),
        F.toHom = BimodCatB.tensorRightHom A w) ↔
      ∀ b : A.carrier, (β_ b w).hom ≫ (β_ w b).hom = 𝟙 (b ⊗ w) := by
  constructor
  · rintro ⟨⟨T, hT⟩, rfl⟩ b
    have h := hT ((𝟙_ A.carrier, b) : A.carrier × A.bop.carrier) (𝟙_ A.carrier)
    have h1 := (halfBraiding_whiskerRight_comp_braiding_iff (C := A.carrier)
      ((regularFunctor A.carrier).obj (𝟙_ A.carrier, b)) (𝟙_ A.carrier) w).1 h
    have h2 : (β_ (𝟙_ A.carrier ⊗ b) w).hom = (α_ (𝟙_ A.carrier) b w).hom ≫
        ((𝟙_ A.carrier) ◁ (β_ w b).inv) ≫ (α_ (𝟙_ A.carrier) w b).inv ≫
          ((β_ (𝟙_ A.carrier) w).hom ▷ b) ≫ (α_ w (𝟙_ A.carrier) b).hom :=
      (MonoidalCategory.whiskerLeft_iff _ _).1 h1
    have h3 : (β_ b w).hom = (β_ w b).inv :=
      (MonoidalCategory.whiskerLeft_iff _ _).1
        ((braiding_tensor_left_eq_iff (𝟙_ A.carrier) b w).1 h2)
    rw [h3, Iso.inv_hom_id]
  · intro h
    have key : ∀ a b m : A.carrier,
        ((((regularFunctor A.carrier).obj (a, b)).2.β m).hom ▷ w) ≫
            (α_ m ((regularFunctor A.carrier).obj (a, b)).1 w).hom ≫
              (m ◁ (β_ ((regularFunctor A.carrier).obj (a, b)).1 w).hom) ≫
                (α_ m w ((regularFunctor A.carrier).obj (a, b)).1).inv =
          (α_ ((regularFunctor A.carrier).obj (a, b)).1 m w).hom ≫
            (((regularFunctor A.carrier).obj (a, b)).2.β (m ⊗ w)).hom := by
      intro a b m
      have h3 : (β_ b w).hom = (β_ w b).inv := by
        rw [← cancel_mono (β_ w b).hom, Iso.inv_hom_id]
        exact h b
      have h2 : (β_ (a ⊗ b) w).hom = (α_ a b w).hom ≫ (a ◁ (β_ w b).inv) ≫ (α_ a w b).inv ≫
          ((β_ a w).hom ▷ b) ≫ (α_ w a b).hom :=
        (braiding_tensor_left_eq_iff a b w).2 (congrArg (fun t => a ◁ t) h3)
      exact (halfBraiding_whiskerRight_comp_braiding_iff
        ((regularFunctor A.carrier).obj (a, b)) m w).2 (congrArg (fun t => m ◁ t) h2)
    exact ⟨⟨BimodCatB.tensorRightHom A w, fun p m => key p.1 p.2 m⟩, rfl⟩

end CenteredBimod

end PrTensor
