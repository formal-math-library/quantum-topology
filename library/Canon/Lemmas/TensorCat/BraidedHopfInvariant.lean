/-
Invariant elements of Hopf algebras and of their sub-bialgebras in a braided tensor category.
-/
import Canon.Lemmas.TensorCat.BraidedHopfIntegral
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Invariant elements of braided Hopf algebras

For a module `V` of a Hopf algebra `H` the map `x ⊗ v ↦ x₁ ⊗ x₂ v` on `H ⊗ V` has a left inverse,
so in a finite tensor category it is invertible.  It turns the free module into the diagonal one,
and the coevaluation is invariant in `H ⊗ H*`, so `H` receives a nonzero morphism `M` with
`x M = ε(x) M`.  With `V = H` the same map shows that a subobject closed under the product and the
coproduct is closed under the antipode.  If `Λ` is a two-sided integral element and `l` a right
integral with `l(Λ) = 1`, then an invariant `y` is `l(y) S(Λ)`.

## Main results

* `TensorCat.galois_leftInverse`: the left inverse.
* `TensorCat.exists_invariant`: the invariant morphism of a Hopf algebra.
* `TensorCat.exists_invariant_of_mono`: that of a sub-bialgebra.
* `TensorCat.invariant_eq_comp_antipode`: invariants are multiples of `S(Λ)`.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {H V : C}
  {m : H ⊗ H ⟶ H} {e : 𝟙_ C ⟶ H} {Δ' : H ⟶ H ⊗ H} {ε' : H ⟶ 𝟙_ C} {S : H ⟶ H}

/-- `x ⊗ v ↦ x₁ ⊗ x₂ v` is undone by `x ⊗ v ↦ x₁ ⊗ S(x₂) v`. -/
theorem galois_leftInverse (hcoassoc : Δ' ≫ Δ' ▷ H ≫ (α_ H H H).hom = Δ' ≫ H ◁ Δ')
    (hcounit' : Δ' ≫ H ◁ ε' ≫ (ρ_ H).hom = 𝟙 H) (hS : Δ' ≫ S ▷ H ≫ m = ε' ≫ e)
    (a : H ⊗ V ⟶ V) (ha : m ▷ V ≫ a = (α_ H H V).hom ≫ H ◁ a ≫ a)
    (ha1 : e ▷ V ≫ a = (λ_ V).hom) :
    (Δ' ▷ V ≫ (α_ _ _ _).hom ≫ H ◁ a) ≫
      Δ' ▷ V ≫ (α_ _ _ _).hom ≫ H ◁ (S ▷ V ≫ a) = 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ Δ' ▷ V ⊗≫ (H ◁ a ≫ Δ' ▷ V) ⊗≫ H ◁ S ▷ V ⊗≫ H ◁ a ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ≫ Δ' ▷ H ≫ (α_ H H H).hom) ▷ V ⊗≫
          H ◁ ((H ◁ a ≫ S ▷ V) ≫ a) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ≫ H ◁ Δ') ▷ V ⊗≫
          H ◁ (S ▷ (H ⊗ V) ≫ (α_ H H V).inv ≫ ((α_ H H V).hom ≫ H ◁ a ≫ a)) ⊗≫ 𝟙 _ := by
        rw [hcoassoc, whisker_exchange]; simp
    _ = 𝟙 _ ⊗≫ Δ' ▷ V ⊗≫ H ◁ ((Δ' ≫ S ▷ H ≫ m) ▷ V ≫ a) ⊗≫ 𝟙 _ := by
        rw [← ha]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ≫ H ◁ ε') ▷ V ⊗≫ H ◁ (e ▷ V ≫ a) ⊗≫ 𝟙 _ := by
        rw [hS]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ≫ H ◁ ε' ≫ (ρ_ H).hom) ▷ V ⊗≫ 𝟙 _ := by
        rw [ha1]; monoidal
    _ = _ := by rw [hcounit']; monoidal

/-- Morphisms into a dual are determined by their pairings. -/
theorem hom_ext_rightDual [HasRightDual H] {M : C} {f g : M ⟶ (Hᘁ : C)}
    (h : f ▷ H ≫ ε_ H (Hᘁ : C) = g ▷ H ≫ ε_ H (Hᘁ : C)) : f = g := by
  have key : ∀ f : M ⟶ (Hᘁ : C), f = (ρ_ M).inv ≫ M ◁ η_ H (Hᘁ : C) ≫ (α_ _ _ _).inv ≫
      (f ▷ H ≫ ε_ H (Hᘁ : C)) ▷ (Hᘁ : C) ≫ (λ_ _).hom := fun f => by
    symm
    calc _ = 𝟙 _ ⊗≫ (M ◁ η_ H (Hᘁ : C) ≫ f ▷ (H ⊗ (Hᘁ : C))) ⊗≫
          ε_ H (Hᘁ : C) ▷ (Hᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = f ⊗≫ ((Hᘁ : C) ◁ η_ H (Hᘁ : C) ⊗≫ ε_ H (Hᘁ : C) ▷ (Hᘁ : C)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key f, key g, h]

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {H : C}
  {m : H ⊗ H ⟶ H} {e : 𝟙_ C ⟶ H} {Δ' : H ⟶ H ⊗ H} {ε' : H ⟶ 𝟙_ C} {S : H ⟶ H}

/-- `S(x₁) l(x₂ z) = z₁ l(x z₂)` for a right integral `l`. -/
theorem antipode_mul_integral (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ' ≫ Δ' ▷ H ≫ (α_ H H H).hom = Δ' ≫ H ◁ Δ')
    (hcounit : Δ' ≫ ε' ▷ H ≫ (λ_ H).hom = 𝟙 H) (hS : Δ' ≫ S ▷ H ≫ m = ε' ≫ e)
    (hmul : m ≫ Δ' = (Δ' ⊗ₘ Δ') ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    {l : H ⟶ 𝟙_ C} (hl : Δ' ≫ H ◁ l ≫ (ρ_ H).hom = l ≫ e) :
    Δ' ▷ H ≫ S ▷ H ▷ H ≫ (α_ H H H).hom ≫ H ◁ (m ≫ l) ≫ (ρ_ H).hom =
      H ◁ Δ' ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ (m ≫ l) ≫
        (ρ_ H).hom := by
  have h1 : H ◁ (m ≫ l) ≫ (ρ_ H).hom = H ◁ (m ≫ Δ' ≫ H ◁ l ≫ (ρ_ H).hom) ≫ m := by
    rw [hl]
    calc H ◁ (m ≫ l) ≫ (ρ_ H).hom = H ◁ (m ≫ l) ≫ (H ◁ e ≫ m) := by rw [hone']
      _ = _ := by simp
  rw [h1]
  calc _ = 𝟙 _ ⊗≫ Δ' ▷ H ⊗≫ S ▷ H ▷ H ⊗≫ H ◁ ((Δ' ⊗ₘ Δ') ≫ tensorμ H H H H ≫ (m ⊗ₘ m)) ⊗≫
        H ◁ H ◁ l ⊗≫ m ⊗≫ 𝟙 _ := by
        rw [← hmul]; monoidal
    _ = 𝟙 _ ⊗≫ Δ' ▷ H ⊗≫ (S ▷ (H ⊗ H) ≫ H ◁ (Δ' ▷ H)) ⊗≫ (H ⊗ (H ⊗ H)) ◁ Δ' ⊗≫
          (H ⊗ H) ◁ (β_ H H).hom ▷ H ⊗≫ H ◁ m ▷ (H ⊗ H) ⊗≫
          ((H ⊗ H) ◁ (m ≫ l) ≫ m ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def, tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ≫ H ◁ Δ') ▷ H ⊗≫ S ▷ (H ⊗ H ⊗ H) ⊗≫ H ◁ ((H ⊗ H) ◁ Δ') ⊗≫
          (H ⊗ H) ◁ (β_ H H).hom ▷ H ⊗≫ ((α_ H H H).hom ≫ H ◁ m ≫ m) ▷ (H ⊗ H) ⊗≫
          H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange S (Δ' ▷ H), whisker_exchange m (m ≫ l)]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ≫ Δ' ▷ H ≫ (α_ H H H).hom) ▷ H ⊗≫ S ▷ (H ⊗ H ⊗ H) ⊗≫
          ((H ⊗ H) ⊗ H) ◁ Δ' ⊗≫ (H ⊗ H) ◁ (β_ H H).hom ▷ H ⊗≫
          m ▷ H ▷ (H ⊗ H) ⊗≫ m ▷ (H ⊗ H) ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
        rw [hcoassoc, ← hassoc]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ▷ H) ⊗≫ (Δ' ≫ S ▷ H) ▷ (H ⊗ H) ⊗≫
          ((H ⊗ H) ⊗ H) ◁ Δ' ⊗≫ ((H ⊗ H) ◁ (β_ H H).hom ▷ H ≫ m ▷ ((H ⊗ H) ⊗ H)) ⊗≫
          m ▷ (H ⊗ H) ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ▷ H) ⊗≫ (Δ' ≫ S ▷ H) ▷ (H ⊗ H) ⊗≫
          (((H ⊗ H) ⊗ H) ◁ Δ' ≫ (m ▷ H) ▷ (H ⊗ H)) ⊗≫ H ◁ (β_ H H).hom ▷ H ⊗≫
          m ▷ (H ⊗ H) ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ▷ H) ⊗≫ (Δ' ≫ S ▷ H ≫ m) ▷ (H ⊗ H) ⊗≫ (H ⊗ H) ◁ Δ' ⊗≫
          H ◁ (β_ H H).hom ▷ H ⊗≫ m ▷ (H ⊗ H) ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ▷ H) ⊗≫ ε' ▷ (H ⊗ H) ⊗≫
          (e ▷ (H ⊗ H) ≫ H ◁ (H ◁ Δ')) ⊗≫ H ◁ (β_ H H).hom ▷ H ⊗≫
          m ▷ (H ⊗ H) ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
        rw [hS]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ' ≫ ε' ▷ H ≫ (λ_ H).hom) ▷ H ⊗≫ H ◁ Δ' ⊗≫
          (e ▷ ((H ⊗ H) ⊗ H) ≫ H ◁ ((β_ H H).hom ▷ H)) ⊗≫
          m ▷ (H ⊗ H) ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange e]; monoidal
    _ = 𝟙 _ ⊗≫ H ◁ Δ' ⊗≫ (β_ H H).hom ▷ H ⊗≫ (e ▷ H ≫ m) ▷ (H ⊗ H) ⊗≫
          H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, hcounit]; monoidal
    _ = _ := by
        rw [hone, h1.symm]; monoidal

/-- An element `y` with `x y = ε(x) y` is `l(y) S(Λ)` when `Λ x = ε(x) Λ` and `l(Λ) = 1`. -/
theorem invariant_eq_comp_antipode (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ' ≫ Δ' ▷ H ≫ (α_ H H H).hom = Δ' ≫ H ◁ Δ')
    (hcounit : Δ' ≫ ε' ▷ H ≫ (λ_ H).hom = 𝟙 H) (hcounit' : Δ' ≫ H ◁ ε' ≫ (ρ_ H).hom = 𝟙 H)
    (hS : Δ' ≫ S ▷ H ≫ m = ε' ≫ e)
    (hmul : m ≫ Δ' = (Δ' ⊗ₘ Δ') ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    {l : H ⟶ 𝟙_ C} (hl : Δ' ≫ H ◁ l ≫ (ρ_ H).hom = l ≫ e)
    {Λ : 𝟙_ C ⟶ H} (hΛ : (λ_ H).inv ≫ Λ ▷ H ≫ m = ε' ≫ Λ) (hΛl : Λ ≫ l = 𝟙 _)
    {J : C} {y : J ⟶ H} (hy : H ◁ y ≫ m = ε' ▷ J ≫ (λ_ J).hom ≫ y) :
    y = y ≫ l ≫ Λ ≫ S := by
  have h := congrArg (fun t => (λ_ J).inv ≫ (Λ ▷ J ≫ H ◁ y) ≫ t)
    (antipode_mul_integral hassoc hone hone' hcoassoc hcounit hS hmul hl)
  have hlhs : (λ_ J).inv ≫ (Λ ▷ J ≫ H ◁ y) ≫
      (Δ' ▷ H ≫ S ▷ H ▷ H ≫ (α_ H H H).hom ≫ H ◁ (m ≫ l) ≫ (ρ_ H).hom) =
      y ≫ l ≫ Λ ≫ S := by
    calc _ = 𝟙 _ ⊗≫ Λ ▷ J ⊗≫ (H ◁ y ≫ (Δ' ≫ S ▷ H) ▷ H) ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Λ ▷ J ⊗≫ Δ' ▷ J ⊗≫ S ▷ H ▷ J ⊗≫ H ◁ ((H ◁ y ≫ m) ≫ l) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ Λ ▷ J ⊗≫ Δ' ▷ J ⊗≫ (S ▷ H ≫ H ◁ ε') ▷ J ⊗≫ H ◁ (y ≫ l) ⊗≫ 𝟙 _ := by
          rw [hy]; monoidal
      _ = 𝟙 _ ⊗≫ Λ ▷ J ⊗≫ (Δ' ≫ H ◁ ε' ≫ (ρ_ H).hom) ▷ J ⊗≫
            (S ▷ J ≫ H ◁ (y ≫ l)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange S]; monoidal
      _ = 𝟙 _ ⊗≫ ((Λ ≫ S) ▷ J ≫ H ◁ (y ≫ l)) ⊗≫ 𝟙 _ := by
          rw [hcounit']; monoidal
      _ = _ := by
          rw [← whisker_exchange]; monoidal
  have hrhs : (λ_ J).inv ≫ (Λ ▷ J ≫ H ◁ y) ≫ (H ◁ Δ' ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫
      (α_ H H H).hom ≫ H ◁ (m ≫ l) ≫ (ρ_ H).hom) = y := by
    calc _ = 𝟙 _ ⊗≫ (Λ ▷ J ≫ H ◁ (y ≫ Δ')) ⊗≫ (β_ H H).hom ▷ H ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ y ⊗≫ Δ' ⊗≫ (Λ ▷ H ≫ (β_ H H).hom) ▷ H ⊗≫ H ◁ (m ≫ l) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ y ⊗≫ Δ' ⊗≫ H ◁ (((λ_ H).inv ≫ Λ ▷ H ≫ m) ≫ l) ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_left, braiding_tensorUnit_left]; monoidal
      _ = 𝟙 _ ⊗≫ y ⊗≫ (Δ' ≫ H ◁ ε' ≫ (ρ_ H).hom) ⊗≫ 𝟙 _ := by
          rw [hΛ, Category.assoc, hΛl]; monoidal
      _ = _ := by rw [hcounit']; monoidal
  rw [hlhs, hrhs] at h
  exact h.symm

/-- The coevaluation pulled through the twisted action gives an invariant morphism of `H`. -/
theorem exists_invariant_of_isIso [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
    [HopfObj H] (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hiso : ∀ {V : C} (a : H ⊗ V ⟶ V), μ[H] ▷ V ≫ a = (α_ H H V).hom ≫ H ◁ a ≫ a →
      η[H] ▷ V ≫ a = (λ_ V).hom → IsIso (Δ[H] ▷ V ≫ (α_ _ _ _).hom ≫ H ◁ a)) :
    ∃ M : H ⟶ H, M ≠ 0 ∧ H ◁ M ≫ μ[H] = ε[H] ▷ H ≫ (λ_ H).hom ≫ M := by
  obtain ⟨P, hP⟩ : ∃ P : (H ⊗ (Hᘁ : C)) ⊗ H ⟶ 𝟙_ C, P = (β_ H (Hᘁ : C)).hom ▷ H ≫
      (α_ _ _ _).hom ≫ (Hᘁ : C) ◁ (𝒮[H] ▷ H ≫ μ[H]) ≫ ε_ H (Hᘁ : C) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : H ⊗ (Hᘁ : C) ⟶ (Hᘁ : C), a ▷ H ≫ ε_ H (Hᘁ : C) = P := by
    refine ⟨(ρ_ _).inv ≫ (H ⊗ (Hᘁ : C)) ◁ η_ H (Hᘁ : C) ≫ (α_ _ _ _).inv ≫ P ▷ (Hᘁ : C) ≫
      (λ_ _).hom, ?_⟩
    calc _ = 𝟙 _ ⊗≫ (H ⊗ (Hᘁ : C)) ◁ (η_ H (Hᘁ : C) ▷ H) ⊗≫
          (P ▷ ((Hᘁ : C) ⊗ H) ≫ 𝟙_ C ◁ ε_ H (Hᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (H ⊗ (Hᘁ : C)) ◁ (η_ H (Hᘁ : C) ▷ H ⊗≫ H ◁ ε_ H (Hᘁ : C)) ⊗≫ P := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hassoc : μ[H] ▷ (Hᘁ : C) ≫ a = (α_ H H (Hᘁ : C)).hom ≫ H ◁ a ≫ a := by
    refine hom_ext_rightDual ?_
    calc (μ[H] ▷ (Hᘁ : C) ≫ a) ▷ H ≫ ε_ H (Hᘁ : C)
        = (μ[H] ▷ (Hᘁ : C)) ▷ H ≫ P := by rw [comp_whiskerRight, Category.assoc, ha]
      _ = 𝟙 _ ⊗≫ (β_ (H ⊗ H) (Hᘁ : C)).hom ▷ H ⊗≫
            (Hᘁ : C) ◁ ((μ[H] ≫ 𝒮[H]) ▷ H ≫ μ[H]) ≫ ε_ H (Hᘁ : C) := by
          rw [hP, ← comp_whiskerRight_assoc, braiding_naturality_left]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ (H ⊗ H) (Hᘁ : C)).hom ≫ (Hᘁ : C) ◁ (β_ H H).hom) ▷ H ⊗≫
            (Hᘁ : C) ◁ ((𝒮[H] ⊗ₘ 𝒮[H]) ▷ H ≫
              (α_ H H H).hom ≫ H ◁ μ[H] ≫ μ[H]) ≫ ε_ H (Hᘁ : C) := by
          rw [HopfObj.mul_antipode, ← MonObj.mul_assoc, braiding_naturality_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ H H).hom ▷ (Hᘁ : C) ≫ (β_ (H ⊗ H) (Hᘁ : C)).hom) ▷ H ⊗≫
            ((Hᘁ : C) ⊗ H) ◁ (𝒮[H] ▷ H ≫ μ[H]) ⊗≫
            (Hᘁ : C) ◁ (𝒮[H] ▷ H ≫ μ[H]) ≫ ε_ H (Hᘁ : C) := by
          rw [braiding_naturality_left, MonoidalCategory.tensorHom_def']
          calc _ = 𝟙 _ ⊗≫ ((β_ (H ⊗ H) (Hᘁ : C)).hom ≫ (Hᘁ : C) ◁ (β_ H H).hom) ▷ H ⊗≫
                ((Hᘁ : C) ⊗ H) ◁ (𝒮[H] ▷ H) ⊗≫
                (Hᘁ : C) ◁ (𝒮[H] ▷ (H ⊗ H) ≫ H ◁ μ[H]) ⊗≫
                (Hᘁ : C) ◁ μ[H] ≫ ε_ H (Hᘁ : C) := by monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ H (H ⊗ (Hᘁ : C))).hom ▷ H ⊗≫
            ((H ⊗ (Hᘁ : C)) ◁ (𝒮[H] ▷ H ≫ μ[H]) ≫ (β_ H (Hᘁ : C)).hom ▷ H) ⊗≫
            (Hᘁ : C) ◁ (𝒮[H] ▷ H ≫ μ[H]) ≫ ε_ H (Hᘁ : C) := by
          rw [whisker_exchange, braiding_tensor_left_hom, braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ H (H ⊗ (Hᘁ : C))).hom ▷ H ⊗≫
            (H ⊗ (Hᘁ : C)) ◁ (𝒮[H] ▷ H ≫ μ[H]) ⊗≫ P := by
          rw [hP]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ H (H ⊗ (Hᘁ : C))).hom ▷ H ⊗≫
            ((H ⊗ (Hᘁ : C)) ◁ (𝒮[H] ▷ H ≫ μ[H]) ≫ a ▷ H) ⊗≫ ε_ H (Hᘁ : C) := by
          rw [← ha]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ H (H ⊗ (Hᘁ : C))).hom ≫ a ▷ H) ▷ H ⊗≫
            (Hᘁ : C) ◁ (𝒮[H] ▷ H ≫ μ[H]) ≫ ε_ H (Hᘁ : C) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [← braiding_naturality_right]
          simp only [comp_whiskerRight, Category.assoc]
          rw [ha, hP]
          monoidal
  have hunit : η[H] ▷ (Hᘁ : C) ≫ a = (λ_ _).hom := by
    refine hom_ext_rightDual ?_
    calc _ = (η[H] ▷ (Hᘁ : C)) ▷ H ≫ P := by rw [comp_whiskerRight, Category.assoc, ha]
      _ = 𝟙 _ ⊗≫ (β_ (𝟙_ C) (Hᘁ : C)).hom ▷ H ⊗≫
            (Hᘁ : C) ◁ (η[H] ▷ H ≫ μ[H]) ≫ ε_ H (Hᘁ : C) := by
          rw [hP, ← comp_whiskerRight_assoc, braiding_naturality_left]
          calc _ = 𝟙 _ ⊗≫ (β_ (𝟙_ C) (Hᘁ : C)).hom ▷ H ⊗≫
                (Hᘁ : C) ◁ ((η[H] ≫ 𝒮[H]) ▷ H ≫ μ[H]) ≫ ε_ H (Hᘁ : C) := by monoidal
            _ = _ := by rw [HopfObj.one_antipode]
      _ = _ := by
          rw [MonObj.one_mul, braiding_tensorUnit_left]; monoidal
  let G := Δ[H] ▷ (Hᘁ : C) ≫ (α_ _ _ _).hom ≫ H ◁ a
  have : IsIso G := hiso a hassoc hunit
  obtain ⟨d, hd⟩ : ∃ d : H ⊗ H ⊗ (Hᘁ : C) ⟶ H ⊗ (Hᘁ : C),
      d = Δ[H] ▷ (H ⊗ (Hᘁ : C)) ≫ tensorμ H H H (Hᘁ : C) ≫ (μ[H] ⊗ₘ a) := ⟨_, rfl⟩
  have hη : H ◁ η_ H (Hᘁ : C) ≫ d = (ρ_ H).hom ≫ ε[H] ≫ η_ H (Hᘁ : C) := by
    refine (tensorLeftHomEquiv _ H (Hᘁ : C) _).symm.injective (hom_ext_rightDual ?_)
    have key : ∀ f : H ⊗ 𝟙_ C ⟶ H ⊗ (Hᘁ : C),
        ((tensorLeftHomEquiv _ H (Hᘁ : C) _).symm f) ▷ H ≫ ε_ H (Hᘁ : C) =
          (α_ _ _ _).hom ≫ (Hᘁ : C) ◁ (f ▷ H ≫ (α_ _ _ _).hom ≫ H ◁ ε_ H (Hᘁ : C) ≫ (ρ_ H).hom) ≫
            ε_ H (Hᘁ : C) := fun f => by
      simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
      calc _ = 𝟙 _ ⊗≫ (Hᘁ : C) ◁ (f ▷ H) ⊗≫
            (ε_ H (Hᘁ : C) ▷ ((Hᘁ : C) ⊗ H) ≫ 𝟙_ C ◁ ε_ H (Hᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    rw [key, key]
    congr 3
    calc (H ◁ η_ H (Hᘁ : C) ≫ d) ▷ H ≫ (α_ _ _ _).hom ≫ H ◁ ε_ H (Hᘁ : C) ≫ (ρ_ H).hom
        = 𝟙 _ ⊗≫ (H ◁ η_ H (Hᘁ : C) ≫ Δ[H] ▷ (H ⊗ (Hᘁ : C))) ▷ H ⊗≫
            (H ◁ (β_ H H).hom) ▷ ((Hᘁ : C) ⊗ H) ⊗≫
            (μ[H] ▷ ((H ⊗ (Hᘁ : C)) ⊗ H) ≫ H ◁ (a ▷ H ≫ ε_ H (Hᘁ : C))) ⊗≫ 𝟙 _ := by
          rw [hd]; simp only [MonoidalCategory.tensorHom_def, tensorμ]; monoidal
      _ = 𝟙 _ ⊗≫ (Δ[H] ▷ 𝟙_ C ≫ (H ⊗ H) ◁ η_ H (Hᘁ : C)) ▷ H ⊗≫
            H ◁ ((β_ H H).hom ▷ (Hᘁ : C) ≫ (α_ _ _ _).hom ≫ H ◁ (β_ H (Hᘁ : C)).hom) ▷ H ⊗≫
            (H ⊗ H ⊗ (Hᘁ : C)) ◁ (𝒮[H] ▷ H ≫ μ[H]) ⊗≫
            (H ⊗ H) ◁ ε_ H (Hᘁ : C) ⊗≫ μ[H] ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange μ[H], whisker_exchange, ha, hP]; monoidal
      _ = 𝟙 _ ⊗≫ Δ[H] ▷ H ⊗≫
            H ◁ (H ◁ η_ H (Hᘁ : C) ≫ (β_ H (H ⊗ (Hᘁ : C))).hom) ▷ H ⊗≫
            (H ⊗ H ⊗ (Hᘁ : C)) ◁ (𝒮[H] ▷ H ≫ μ[H]) ⊗≫
            (H ⊗ H) ◁ ε_ H (Hᘁ : C) ⊗≫ μ[H] ⊗≫ 𝟙 _ := by
          rw [braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ Δ[H] ▷ H ⊗≫
            H ◁ (η_ H (Hᘁ : C) ▷ (H ⊗ H) ≫
              (H ⊗ (Hᘁ : C)) ◁ (𝒮[H] ▷ H ≫ μ[H])) ⊗≫
            (H ⊗ H) ◁ ε_ H (Hᘁ : C) ⊗≫ μ[H] ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_right, braiding_tensorUnit_right]; monoidal
      _ = 𝟙 _ ⊗≫ Δ[H] ▷ H ⊗≫ H ◁ (𝒮[H] ▷ H ≫ μ[H]) ⊗≫
            H ◁ (η_ H (Hᘁ : C) ▷ H ⊗≫ H ◁ ε_ H (Hᘁ : C)) ⊗≫ μ[H] ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Δ[H] ≫ H ◁ 𝒮[H]) ▷ H ⊗≫
            ((α_ H H H).hom ≫ H ◁ μ[H] ≫ μ[H]) ⊗≫ 𝟙 _ := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (Δ[H] ≫ H ◁ 𝒮[H] ≫ μ[H]) ▷ H ⊗≫ μ[H] ⊗≫ 𝟙 _ := by
          rw [← MonObj.mul_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ ε[H] ▷ H ⊗≫ (η[H] ▷ H ≫ μ[H]) ⊗≫ 𝟙 _ := by
          rw [HopfObj.antipode_right]; monoidal
      _ = 𝟙 _ ⊗≫ ε[H] ▷ H ⊗≫
            (η_ H (Hᘁ : C) ▷ H ⊗≫ H ◁ ε_ H (Hᘁ : C)) ⊗≫ 𝟙 _ := by
          rw [MonObj.one_mul, ExactPairing.evaluation_coevaluation'']; monoidal
      _ = _ := by monoidal
  have hG : H ◁ G ≫ d = (α_ _ _ _).inv ≫ μ[H] ▷ (Hᘁ : C) ≫ G := by
    calc H ◁ G ≫ d = 𝟙 _ ⊗≫ (H ◁ (Δ[H] ▷ (Hᘁ : C) ≫ (α_ _ _ _).hom ≫ H ◁ a) ≫
          Δ[H] ▷ (H ⊗ (Hᘁ : C))) ⊗≫ H ◁ (β_ H H).hom ▷ (Hᘁ : C) ⊗≫
          (μ[H] ⊗ₘ a) := by
          rw [hd]; simp only [G, tensorμ]; monoidal
      _ = 𝟙 _ ⊗≫ (Δ[H] ⊗ₘ Δ[H]) ▷ (Hᘁ : C) ⊗≫
            ((H ⊗ H ⊗ H) ◁ a ≫ (H ◁ (β_ H H).hom) ▷ (Hᘁ : C)) ⊗≫ (μ[H] ⊗ₘ a) := by
          rw [whisker_exchange, MonoidalCategory.tensorHom_def Δ[H] Δ[H]]; monoidal
      _ = 𝟙 _ ⊗≫ ((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ μ[H] ▷ (H ⊗ H)) ▷ (Hᘁ : C) ⊗≫
            H ◁ ((α_ H H (Hᘁ : C)).hom ≫ H ◁ a ≫ a) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, MonoidalCategory.tensorHom_def μ[H] a]
          simp only [tensorμ]
          calc _ = 𝟙 _ ⊗≫ (Δ[H] ⊗ₘ Δ[H]) ▷ (Hᘁ : C) ⊗≫ (H ◁ (β_ H H).hom) ▷ (H ⊗ (Hᘁ : C)) ⊗≫
                ((H ⊗ H) ◁ (H ◁ a) ≫ μ[H] ▷ (H ⊗ (Hᘁ : C))) ⊗≫ H ◁ a ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ (μ[H] ⊗ₘ μ[H])) ▷ (Hᘁ : C) ⊗≫
            H ◁ a ⊗≫ 𝟙 _ := by
          rw [← hassoc, MonoidalCategory.tensorHom_def μ[H] μ[H]]; monoidal
      _ = _ := by
          rw [← BimonObj.mul_comul]; simp only [G]; monoidal
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : 𝟙_ C ⟶ H ⊗ (Hᘁ : C), Γ ≫ G = η_ H (Hᘁ : C) :=
    ⟨η_ H (Hᘁ : C) ≫ inv G, by simp⟩
  have hΓ' : H ◁ Γ ≫ (α_ _ _ _).inv ≫ μ[H] ▷ (Hᘁ : C) = (ρ_ H).hom ≫ ε[H] ≫ Γ := by
    rw [← cancel_mono G]
    simp only [Category.assoc]
    rw [hΓ, ← hG, ← MonoidalCategory.whiskerLeft_comp_assoc, hΓ, hη]
  refine ⟨(λ_ H).inv ≫ Γ ▷ H ≫ (α_ _ _ _).hom ≫ H ◁ ε_ H (Hᘁ : C) ≫ (ρ_ H).hom,
    fun h0 => ?_, ?_⟩
  · have hΓ0 : Γ = η_ H (Hᘁ : C) ≫ ((λ_ H).inv ≫ Γ ▷ H ≫ (α_ _ _ _).hom ≫
        H ◁ ε_ H (Hᘁ : C) ≫ (ρ_ H).hom) ▷ (Hᘁ : C) := by
      symm
      calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ H (Hᘁ : C) ≫ Γ ▷ (H ⊗ (Hᘁ : C))) ⊗≫
            H ◁ (ε_ H (Hᘁ : C) ▷ (Hᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
        _ = Γ ⊗≫ H ◁ ((Hᘁ : C) ◁ η_ H (Hᘁ : C) ⊗≫ ε_ H (Hᘁ : C) ▷ (Hᘁ : C)) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; monoidal
        _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
    rw [h0, MonoidalPreadditive.zero_whiskerRight, comp_zero] at hΓ0
    rw [hΓ0, zero_comp] at hΓ
    have hid := ExactPairing.evaluation_coevaluation'' H (Hᘁ : C)
    rw [← hΓ, MonoidalPreadditive.zero_whiskerRight] at hid
    refine h1 ?_
    rw [← BimonObj.one_counit H, ← Category.comp_id η[H]]
    have h2 : 𝟙 H = (0 : H ⟶ H) := by
      have h3 := congrArg (fun t => (λ_ H).inv ≫ t ≫ (ρ_ H).hom) hid
      simpa [monoidalComp] using h3.symm
    rw [h2, comp_zero, zero_comp]
  · calc _ = 𝟙 _ ⊗≫ H ◁ (Γ ▷ H) ⊗≫ ((H ⊗ H) ◁ ε_ H (Hᘁ : C) ≫ μ[H] ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (H ◁ Γ ≫ (α_ _ _ _).inv ≫ μ[H] ▷ (Hᘁ : C)) ▷ H ⊗≫
            H ◁ ε_ H (Hᘁ : C) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [hΓ']; monoidal

end Braided

section Finite

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

include k in
/-- A monomorphism from an object to itself is invertible. -/
theorem isIso_of_mono_self [IsFiniteAbelian k C] {X : C} (f : X ⟶ X) [Mono f] : IsIso f := by
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  have hfin : ∀ A B : C, FiniteDimensional k (A ⟶ B) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k)
  obtain ⟨a, ha⟩ : ∃ a, a ≫ f = Projective.π X :=
    LinearMap.surjective_of_injective (f := Linear.rightComp k (Projective.over X) f)
      (fun a b h => (cancel_mono f).1 h) (Projective.π X)
  have : Epi (a ≫ f) := ha ▸ inferInstance
  have : Epi f := epi_of_epi a f
  exact isIso_of_mono_of_epi f

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteTensorCategory k C] [BraidedCategory C] [RightRigidCategory C] [Simple (𝟙_ C)]

include k in
/-- A Hopf algebra has a nonzero morphism `M` into itself with `x M = ε(x) M`. -/
theorem exists_invariant (H : C) [HopfObj H] :
    ∃ M : H ⟶ H, M ≠ 0 ∧ H ◁ M ≫ μ[H] = ε[H] ▷ H ≫ (λ_ H).hom ≫ M := by
  refine exists_invariant_of_isIso (id_nonzero _) fun {V} a ha ha1 => ?_
  have : Mono (Δ[H] ▷ V ≫ (α_ _ _ _).hom ≫ H ◁ a) := by
    have h := galois_leftInverse (ComonObj.comul_assoc H).symm (by simp)
      (HopfObj.antipode_left H) a ha ha1
    exact SplitMono.mono ⟨_, h⟩
  exact isIso_of_mono_self k _

variable {H B : C} {m : H ⊗ H ⟶ H} {e : 𝟙_ C ⟶ H} {Δ' : H ⟶ H ⊗ H} {ε' : H ⟶ 𝟙_ C} {S : H ⟶ H}

include k in
/-- A subobject of a Hopf algebra that is closed under the unit, the product and the coproduct has
a nonzero morphism `M` into itself with `x M = ε(x) M`. -/
theorem exists_invariant_of_mono
    (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ' ≫ Δ' ▷ H ≫ (α_ H H H).hom = Δ' ≫ H ◁ Δ')
    (hcounit : Δ' ≫ ε' ▷ H ≫ (λ_ H).hom = 𝟙 H) (hcounit' : Δ' ≫ H ◁ ε' ≫ (ρ_ H).hom = 𝟙 H)
    (hS : Δ' ≫ S ▷ H ≫ m = ε' ≫ e)
    (hmul : m ≫ Δ' = (Δ' ⊗ₘ Δ') ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    (hΔe : e ≫ Δ' = (λ_ _).inv ≫ (e ⊗ₘ e)) (hεe : e ≫ ε' = 𝟙 _)
    (hεm : m ≫ ε' = (ε' ⊗ₘ ε') ≫ (λ_ _).hom)
    (ι : B ⟶ H) [Mono ι] {e₁ : 𝟙_ C ⟶ B} (he : e₁ ≫ ι = e)
    {m₁ : B ⊗ B ⟶ B} (hm : m₁ ≫ ι = (ι ⊗ₘ ι) ≫ m)
    {Δ₁ : B ⟶ B ⊗ B} (hΔ : Δ₁ ≫ (ι ⊗ₘ ι) = ι ≫ Δ') :
    ∃ M : B ⟶ B, M ≠ 0 ∧
      B ◁ (M ≫ ι) ≫ ι ▷ H ≫ m = (ι ≫ ε') ▷ B ≫ (λ_ B).hom ≫ M ≫ ι := by
  have hmono : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'), Mono f → Mono g → Mono (f ⊗ₘ g) :=
    fun {X Y X' Y'} f g hf hg => by
      have := (IsFiniteTensorCategory.mono_epi_whiskerRight k f X').1 hf
      have := (IsFiniteTensorCategory.mono_epi_whiskerLeft k Y g).1 hg
      rw [MonoidalCategory.tensorHom_def]
      exact mono_comp _ _
  have : Mono (ι ⊗ₘ ι) := hmono _ _ inferInstance inferInstance
  have : Mono (ι ⊗ₘ (ι ⊗ₘ ι)) := hmono _ _ inferInstance inferInstance
  let G : B ⊗ B ⟶ B ⊗ B := Δ₁ ▷ B ≫ (α_ _ _ _).hom ≫ B ◁ m₁
  let G' : H ⊗ H ⟶ H ⊗ H := Δ' ▷ H ≫ (α_ _ _ _).hom ≫ H ◁ m
  let K : H ⊗ H ⟶ H ⊗ H := Δ' ▷ H ≫ (α_ _ _ _).hom ≫ H ◁ (S ▷ H ≫ m)
  have hK : G' ≫ K = 𝟙 _ := galois_leftInverse hcoassoc hcounit' hS m hassoc hone
  have hG : G ≫ (ι ⊗ₘ ι) = (ι ⊗ₘ ι) ≫ G' := by
    calc G ≫ (ι ⊗ₘ ι) = Δ₁ ▷ B ≫ (α_ _ _ _).hom ≫ (ι ⊗ₘ (m₁ ≫ ι)) := by
          simp only [G, Category.assoc, whiskerLeft_comp_tensorHom]
      _ = (Δ₁ ▷ B ≫ ((ι ⊗ₘ ι) ⊗ₘ ι)) ≫ (α_ _ _ _).hom ≫ H ◁ m := by
          rw [hm, Category.assoc, associator_naturality_assoc, ← id_tensorHom H m,
            tensorHom_comp_tensorHom, Category.comp_id]
      _ = _ := by
          rw [whiskerRight_comp_tensorHom, hΔ]
          simp only [G', ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have : Mono G' := SplitMono.mono ⟨K, hK⟩
  have : Mono (G ≫ (ι ⊗ₘ ι)) := hG ▸ mono_comp _ _
  have : Mono G := mono_of_mono G (ι ⊗ₘ ι)
  have : IsIso G := isIso_of_mono_self k G
  let S₁ : B ⟶ B := (ρ_ B).inv ≫ B ◁ e₁ ≫ inv G ≫ (ι ≫ ε') ▷ B ≫ (λ_ B).hom
  have hS₁ : S₁ ≫ ι = ι ≫ S := by
    have h1 : inv G ≫ (ι ⊗ₘ ι) = (ι ⊗ₘ ι) ≫ K := by
      rw [IsIso.inv_comp_eq, reassoc_of% hG, hK, Category.comp_id]
    have h2 : (ι ≫ ε') ▷ B ≫ (λ_ B).hom ≫ ι = (ι ⊗ₘ ι) ≫ ε' ▷ H ≫ (λ_ H).hom := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc]; simp
    calc S₁ ≫ ι = (ρ_ B).inv ≫ B ◁ e₁ ≫ (ι ⊗ₘ ι) ≫ K ≫ ε' ▷ H ≫ (λ_ H).hom := by
          simp only [S₁, Category.assoc]; rw [h2, reassoc_of% h1]
      _ = ι ≫ (ρ_ H).inv ≫ H ◁ e ≫ K ≫ ε' ▷ H ≫ (λ_ H).hom := by
          rw [whiskerLeft_comp_tensorHom_assoc, he, MonoidalCategory.tensorHom_def,
            Category.assoc, rightUnitor_inv_naturality_assoc]
      _ = ι ≫ 𝟙 _ ⊗≫ (H ◁ e ≫ Δ' ▷ H) ⊗≫ (H ◁ (S ▷ H ≫ m) ≫ ε' ▷ H) ⊗≫ 𝟙 _ := by
          simp only [K]; monoidal
      _ = ι ≫ 𝟙 _ ⊗≫ (Δ' ≫ ε' ▷ H ≫ (λ_ H).hom) ⊗≫ (H ◁ e ≫ S ▷ H) ⊗≫ m ⊗≫ 𝟙 _ := by
          rw [whisker_exchange Δ' e, whisker_exchange ε' (S ▷ H ≫ m)]
          calc _ = ι ≫ 𝟙 _ ⊗≫ Δ' ⊗≫ (H ◁ (H ◁ e) ≫ ε' ▷ (H ⊗ H)) ⊗≫ S ▷ H ⊗≫ m ⊗≫ 𝟙 _ := by
                monoidal
            _ = _ := by rw [whisker_exchange]; monoidal
      _ = ι ≫ 𝟙 _ ⊗≫ S ⊗≫ (H ◁ e ≫ m) ⊗≫ 𝟙 _ := by
          rw [hcounit, whisker_exchange]; monoidal
      _ = _ := by rw [hone']; monoidal
  -- the structure of `B`
  let : MonObj B :=
    { one := e₁
      mul := m₁
      one_mul := by
        rw [← cancel_mono ι, Category.assoc, hm, whiskerRight_comp_tensorHom_assoc, he,
          MonoidalCategory.tensorHom_def', Category.assoc, hone, leftUnitor_naturality]
      mul_one := by
        rw [← cancel_mono ι, Category.assoc, hm, whiskerLeft_comp_tensorHom_assoc, he,
          MonoidalCategory.tensorHom_def, Category.assoc, hone', rightUnitor_naturality]
      mul_assoc := by
        rw [← cancel_mono ι]
        simp only [Category.assoc, hm]
        rw [whiskerRight_comp_tensorHom_assoc, hm, whiskerLeft_comp_tensorHom_assoc, hm]
        calc ((ι ⊗ₘ ι) ≫ m ⊗ₘ ι) ≫ m = ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ m ▷ H ≫ m := by
              rw [← tensorHom_id m H, tensorHom_comp_tensorHom_assoc, Category.comp_id]
          _ = (α_ B B B).hom ≫ (ι ⊗ₘ (ι ⊗ₘ ι)) ≫ H ◁ m ≫ m := by
              rw [hassoc, associator_naturality_assoc]
          _ = _ := by
              rw [← id_tensorHom H m, tensorHom_comp_tensorHom_assoc, Category.comp_id] }
  let : ComonObj B :=
    { counit := ι ≫ ε'
      comul := Δ₁
      counit_comul := by
        have h : (ι ≫ ε') ▷ B ≫ (λ_ B).hom ≫ ι = (ι ⊗ₘ ι) ≫ ε' ▷ H ≫ (λ_ H).hom := by
          rw [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc]; simp
        rw [← cancel_mono (λ_ B).hom, ← cancel_mono ι]
        simp only [Category.assoc]
        rw [h, reassoc_of% hΔ, hcounit]
        simp
      comul_counit := by
        have h : B ◁ (ι ≫ ε') ≫ (ρ_ B).hom ≫ ι = (ι ⊗ₘ ι) ≫ H ◁ ε' ≫ (ρ_ H).hom := by
          rw [MonoidalCategory.tensorHom_def', Category.assoc, ← whisker_exchange_assoc]; simp
        rw [← cancel_mono (ρ_ B).hom, ← cancel_mono ι]
        simp only [Category.assoc]
        rw [h, reassoc_of% hΔ, hcounit']
        simp
      comul_assoc := by
        rw [← cancel_mono (ι ⊗ₘ (ι ⊗ₘ ι))]
        simp only [Category.assoc]
        rw [whiskerLeft_comp_tensorHom, hΔ, ← associator_naturality,
          whiskerRight_comp_tensorHom_assoc, hΔ, ← Category.comp_id ι, ← tensorHom_comp_tensorHom,
          ← tensorHom_comp_tensorHom_assoc, Category.comp_id, id_tensorHom, tensorHom_id,
          reassoc_of% hΔ, reassoc_of% hΔ, hcoassoc] }
  let bim : BimonObj B :=
    { mul_comul := by
        rw [← cancel_mono (ι ⊗ₘ ι)]
        change (m₁ ≫ Δ₁) ≫ _ = ((Δ₁ ⊗ₘ Δ₁) ≫ tensorμ B B B B ≫ (m₁ ⊗ₘ m₁)) ≫ _
        simp only [Category.assoc, hΔ, reassoc_of% hm, hmul, tensorHom_comp_tensorHom, hm]
        rw [← tensorHom_comp_tensorHom, ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, hΔ]
      one_comul := by
        rw [← cancel_mono (ι ⊗ₘ ι), MonObj.tensorObj.one_def]
        change (e₁ ≫ Δ₁) ≫ _ = ((λ_ _).inv ≫ (e₁ ⊗ₘ e₁)) ≫ _
        simp only [Category.assoc, hΔ, reassoc_of% he, hΔe, tensorHom_comp_tensorHom, he]
      mul_counit := by
        change m₁ ≫ ι ≫ ε' = ((ι ≫ ε') ⊗ₘ (ι ≫ ε')) ≫ (λ_ _).hom
        rw [reassoc_of% hm, hεm, tensorHom_comp_tensorHom_assoc]
      one_counit := by
        change e₁ ≫ ι ≫ ε' = 𝟙 _
        rw [reassoc_of% he, hεe] }
  have hl : Δ₁ ≫ S₁ ▷ B ≫ m₁ = (ι ≫ ε') ≫ e₁ := by
    rw [← cancel_mono ι]
    simp only [Category.assoc, hm, he]
    rw [whiskerRight_comp_tensorHom_assoc, hS₁, ← Category.comp_id ι,
      ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id, Category.assoc,
      reassoc_of% hΔ, hS]
  -- a left inverse of the identity for convolution is an inverse
  have hfin : ∀ A A' : C, FiniteDimensional k (A ⟶ A') :=
    IsFiniteAbelian.finiteDimensional_hom (k := k)
  let T : (B ⟶ B) →ₗ[k] (B ⟶ B) :=
    { toFun := fun f => Δ₁ ≫ B ◁ f ≫ m₁
      map_add' := fun f g => by
        simp [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, Preadditive.add_comp]
      map_smul' := fun c f => by
        simp [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp] }
  have hT : ∀ f : Conv B B, (T f : Conv B B) = (show Conv B B from 𝟙 B) * f := fun f => by
    rw [Conv.mul_eq]; simp [T]; rfl
  have hl' : (show Conv B B from S₁) * (show Conv B B from 𝟙 B) = 1 := by
    rw [Conv.mul_eq, Conv.one_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact hl
  have hinj : Function.Injective T := fun f g h => by
    have h' : (show Conv B B from 𝟙 B) * (show Conv B B from f) =
        (show Conv B B from 𝟙 B) * (show Conv B B from g) := by rw [← hT, ← hT]; exact h
    have h'' := congrArg ((show Conv B B from S₁) * ·) h'
    rwa [← mul_assoc, ← mul_assoc, hl', one_mul, one_mul] at h''
  obtain ⟨S₂, hS₂⟩ := LinearMap.surjective_of_injective hinj ((ι ≫ ε') ≫ e₁)
  have hr : Δ₁ ≫ B ◁ S₁ ≫ m₁ = (ι ≫ ε') ≫ e₁ := by
    have h2 : (show Conv B B from 𝟙 B) * (show Conv B B from S₂) = 1 := (hT S₂).symm.trans hS₂
    have heq : S₁ = S₂ := left_inv_eq_right_inv (M := Conv B B) hl' h2
    rw [heq]; exact hS₂
  let : HopfObj B := { bim with antipode := S₁, antipode_left := hl, antipode_right := hr }
  obtain ⟨M, hM0, hM⟩ := exists_invariant k B
  refine ⟨M, hM0, ?_⟩
  calc B ◁ (M ≫ ι) ≫ ι ▷ H ≫ m = (B ◁ M ≫ m₁) ≫ ι := by
        rw [Category.assoc, hm, MonoidalCategory.tensorHom_def', Category.assoc,
          MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by
        rw [show B ◁ M ≫ m₁ = (ι ≫ ε') ▷ B ≫ (λ_ B).hom ≫ M from hM]
        simp

end Finite

end TensorCat
