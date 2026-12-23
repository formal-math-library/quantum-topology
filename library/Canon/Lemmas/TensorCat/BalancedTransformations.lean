/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.DegenerateMonoidal
import Canon.Lemmas.TensorCat.ParityLinear
import Canon.TensorCat.BalancedCategory
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Balanced transformations from endomorphisms of the identity functor

Let a monoidal category `C` act on `N` from the left. The action `(c, n) ↦ c ⊙ₗ n`, with the
associator as balancing, is a balanced functor on `C × N`. A natural endomorphism `θ` of the
identity functor of `N` gives a balanced transformation of this functor to itself, with
component `θ (c ⊙ₗ n)` at `(c, n)`.

For `N = C` and a monoidal `θ` this component is `θ c ⊗ θ n`. So the monoidal automorphisms of
the identity functor give balanced automorphisms of the tensor product. The elements of a
commutative monoid are examples: they act on the representations of the monoid. For the group of
order two the balanced automorphism of `-1` is not the identity, and its square is.

## Main results

* `TensorCat.BalancedFunctor.exists_hom_app_eq`: the balanced transformation of `θ`.
* `TensorCat.BalancedFunctor.exists_hom_app_eq_tensorHom`: its components for a monoidal `θ`.
* `TensorCat.BalancedFunctor.exists_hom_fdRep`: the action of an element of a commutative monoid
  on both factors.
* `TensorCat.BalancedFunctor.exists_hom_fdRep_intUnits`: the balanced automorphism of order two.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Representations

variable (K : Type u) [Field K] {G : Type v} [CommMonoid G]

/-- The action of an element of a commutative monoid on the representations of the monoid is a
monoidal endomorphism of the identity functor. -/
theorem isMonoidal_fdRepActionCenter (g : G) :
    NatTrans.IsMonoidal (F₁ := 𝟭 (FDRep K G)) (F₂ := 𝟭 (FDRep K G)) (fdRepActionCenter K g) where
  unit := (Category.id_comp _).trans (fdRepActionEnd_unit g)
  tensor X Y := (Category.id_comp _).trans
    ((fdRepActionEnd_tensor X Y g).trans (Category.comp_id _).symm)

variable {K} in
/-- If a character takes a value other than `1` at `g`, then the action of `g` on both factors is
not the identity of the tensor product. -/
theorem exists_tensorHom_fdRepActionEnd_ne_id {χ : G →* K} {g : G} (hg : χ g ≠ 1) :
    ∃ X Y : FDRep K G, fdRepActionEnd X g ⊗ₘ fdRepActionEnd Y g ≠ 𝟙 (X ⊗ Y) := by
  refine ⟨𝟙_ _, characterLine χ, fun h => ?_⟩
  have hs := characterLine_simple χ
  rw [fdRepActionEnd_unit, fdRepActionEnd_characterLine, id_tensorHom,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id] at h
  have h1 := congrArg (fun f => (λ_ (characterLine χ)).inv ≫ f ≫ (λ_ (characterLine χ)).hom) h
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] at h1
  have h2 : (χ g - 1) • 𝟙 (characterLine χ) = 0 := by
    rw [sub_smul, h1, one_smul, sub_self]
  exact (smul_eq_zero.1 h2).elim (fun h3 => hg (sub_eq_zero.1 h3)) (id_nonzero _)

end Representations

namespace BalancedFunctor

section Action

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- A natural endomorphism `θ` of the identity functor of a left module category gives a balanced
transformation of the action to itself, with component `θ (c ⊙ₗ n)` at `(c, n)`. -/
theorem exists_hom_app_eq {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N))
    (θ : 𝟭 N ⟶ 𝟭 N) :
    ∃ η : Hom (ofLeftAction k C N h) (ofLeftAction k C N h),
      ∀ (c : C) (n : N), (η.natTrans.app c).app n = θ.app (c ⊙ₗ n) :=
  ⟨{ natTrans :=
      { app := fun c =>
          { app := fun n => θ.app (c ⊙ₗ n)
            naturality := fun _ _ f => θ.naturality (c ⊴ₗ f) }
        naturality := fun c c' f => by
          ext n
          exact θ.naturality (f ⊵ₗ n) }
     comm := fun c c' n => θ.naturality (αₗ c c' n).hom }, fun _ _ => rfl⟩

/-- A monoidal endomorphism `θ` of the identity functor of `C` gives a balanced transformation of
the tensor product of `C` to itself, with component `θ X ⊗ θ Y` at `(X, Y)`. -/
theorem exists_hom_app_eq_tensorHom
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C C)) (θ : 𝟭 C ⟶ 𝟭 C)
    [NatTrans.IsMonoidal θ] :
    ∃ η : Hom (ofLeftAction k C C h) (ofLeftAction k C C h),
      ∀ X Y : C, (η.natTrans.app X).app Y = θ.app X ⊗ₘ θ.app Y := by
  obtain ⟨η, hη⟩ := exists_hom_app_eq h θ
  have e (X Y : C) : θ.app (X ⊗ Y) = θ.app X ⊗ₘ θ.app Y := by
    simpa using NatTrans.IsMonoidal.tensor (τ := θ) X Y
  exact ⟨η, fun X Y => (hη X Y).trans (e X Y)⟩

end Action

section Example

variable (K : Type u) [Field K] {G : Type v} [CommMonoid G]

/-- Letting an element `g` of a commutative monoid act on both factors is a balanced
transformation of the tensor product of representations to itself. -/
theorem exists_hom_fdRep (g : G) :
    ∃ η : Hom
        (ofLeftAction K (FDRep K G) (FDRep K G) (isRightExactBilinear_curriedTensor_fdRep K G))
        (ofLeftAction K (FDRep K G) (FDRep K G) (isRightExactBilinear_curriedTensor_fdRep K G)),
      ∀ X Y : FDRep K G, (η.natTrans.app X).app Y = fdRepActionEnd X g ⊗ₘ fdRepActionEnd Y g :=
  have := isMonoidal_fdRepActionCenter K g
  exists_hom_app_eq_tensorHom (isRightExactBilinear_curriedTensor_fdRep K G)
    (fdRepActionCenter K g)

/-- The tensor product of representations of the group of order two, over a field in which
`2 ≠ 0`, has a balanced automorphism of order two: the element `-1` acts on both factors. -/
theorem exists_hom_fdRep_intUnits (h2 : (2 : K) ≠ 0) :
    ∃ η : ofLeftAction K (FDRep K ℤˣ) (FDRep K ℤˣ)
          (isRightExactBilinear_curriedTensor_fdRep K ℤˣ) ⟶
        ofLeftAction K (FDRep K ℤˣ) (FDRep K ℤˣ)
          (isRightExactBilinear_curriedTensor_fdRep K ℤˣ),
      (∀ X Y : FDRep K ℤˣ,
        (η.natTrans.app X).app Y = fdRepActionEnd X (-1) ⊗ₘ fdRepActionEnd Y (-1)) ∧
      η ≠ 𝟙 _ ∧ η ≫ η = 𝟙 _ := by
  obtain ⟨η, hη⟩ := exists_hom_fdRep K (-1 : ℤˣ)
  refine ⟨η, hη, fun h => ?_, ?_⟩
  · have hs : intUnitsSign K (-1) ≠ 1 := by
      rw [intUnitsSign_neg_one]
      intro h1
      exact h2 (by linear_combination -h1)
    obtain ⟨X, Y, hXY⟩ := exists_tensorHom_fdRepActionEnd_ne_id hs
    exact hXY ((hη X Y).symm.trans (congrArg (fun t => (Hom.natTrans t).app X |>.app Y) h))
  · have hX (X : FDRep K ℤˣ) : fdRepActionEnd X (-1) ≫ fdRepActionEnd X (-1) = 𝟙 X :=
      congrArg (fun t => t.app X) (fdRepActionCenter_mul_self (K := K) (g := (-1 : ℤˣ)) (by simp))
    apply Hom.ext
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext Y
    change (η.natTrans.app X).app Y ≫ (η.natTrans.app X).app Y = 𝟙 (X ⊗ Y)
    rw [hη]
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (by rw [hX, hX, id_tensorHom_id])

end Example

end BalancedFunctor

end TensorCat
