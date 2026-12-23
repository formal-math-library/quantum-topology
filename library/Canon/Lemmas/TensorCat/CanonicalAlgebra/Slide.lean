import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.Rotation
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Rotations, mates and braidings

Identities of morphisms of a braided monoidal category that compare the two ways of turning a
morphism `inc : S ⟶ U ⊗ T` into a morphism `U' ⟶ S' ⊗ T`, for duals `U'`, `S'`, `T'` of `U`,
`S`, `T`.  They are the planar part of the proof that the coend `⨁ᵢ E (X' i, X i)` of
`Canon.Lemmas.TensorCat.CanonicalAlgebra.Coend` is a separable algebra.

* `rightMate_rotateOut`: the mate of the rotation `T' ⟶ S' ⊗ U` of `inc` is `inc` with its
  strand `U` bent down.
* `coevaluation_rightMate_eq_coevaluation_tensorLeftHomEquiv`: the two morphisms
  `U' ⟶ S' ⊗ T` agree when the left duals are the right duals made left duals by the braiding.
-/

open CategoryTheory MonoidalCategory Pivotal

universe v u

namespace TensorCat

namespace CanonicalAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The mate of the rotation `T' ⟶ S' ⊗ U` of a morphism `inc : S ⟶ U ⊗ T`, with respect to the
left duals `S'` of `S` and `T'` of `T` and a right dual `U'` of `U`, is the morphism
`U' ⊗ S ⟶ T` obtained from `inc` by bending its strand `U` down. -/
theorem rightMate_rotateOut (S S' T T' U U' : C) [ExactPairing S' S] [ExactPairing T' T]
    [ExactPairing U U'] (inc : S ⟶ U ⊗ T) :
    rightMate T' T (S' ⊗ U) (U' ⊗ S) (rotateOut S S' T T' U inc) =
      (tensorLeftHomEquiv S U U' T).symm inc := by
  symm
  apply CenterInduction.eq_rightMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation]
  dsimp only [rotateOut, Equiv.trans_apply, tensorLeftHomEquiv, tensorRightHomEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  calc
    _ = η_ S' S ⊗≫ S' ◁ (η_ U U' ▷ S ≫ (U ⊗ U') ◁ inc) ⊗≫ (S' ⊗ U) ◁ ε_ U U' ▷ T ⊗≫ 𝟙 _ := by
      monoidal
    _ = η_ S' S ⊗≫ S' ◁ (𝟙_ C ◁ inc ≫ η_ U U' ▷ (U ⊗ T)) ⊗≫ (S' ⊗ U) ◁ ε_ U U' ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = η_ S' S ≫ S' ◁ inc ⊗≫ S' ◁ (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ▷ T ⊗≫ 𝟙 _ := by
      monoidal
    _ = η_ S' S ≫ S' ◁ inc ⊗≫ (S' ⊗ U) ◁ (T ◁ η_ T' T ⊗≫ ε_ T' T ▷ T) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal
    _ = η_ S' S ⊗≫ S' ◁ (inc ▷ 𝟙_ C ≫ (U ⊗ T) ◁ η_ T' T) ⊗≫ (S' ⊗ U) ◁ ε_ T' T ▷ T ⊗≫ 𝟙 _ := by
      monoidal
    _ = η_ S' S ⊗≫ S' ◁ (S ◁ η_ T' T ≫ inc ▷ (T' ⊗ T)) ⊗≫ (S' ⊗ U) ◁ ε_ T' T ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ S' S ▷ 𝟙_ C ≫ (S' ⊗ S) ◁ η_ T' T) ⊗≫ S' ◁ inc ▷ (T' ⊗ T) ⊗≫
          (S' ⊗ U) ◁ ε_ T' T ▷ T ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ T' T ≫ η_ S' S ▷ (T' ⊗ T)) ⊗≫ S' ◁ inc ▷ (T' ⊗ T) ⊗≫
          (S' ⊗ U) ◁ ε_ T' T ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by
      monoidal

variable [BraidedCategory C]

/-- Let `S'`, `T'` be right duals of `S`, `T` which are also left duals, the pairings
`(S', S)` and `(T', T)` being those given by the braiding.  For `inc : S ⟶ U ⊗ T` and a right
dual `U'` of `U`, the following morphisms `U' ⟶ S' ⊗ T` agree: the coevaluation of `(T', T)`
followed by the braiding of `U'` and `T'` and the mate `T' ⊗ U' ⟶ S'` of `inc`; and the
coevaluation of `(S', S)` followed by the braiding of `S` and `U'` and the morphism
`U' ⊗ S ⟶ T` that is `inc` with its strand `U` bent down. -/
theorem coevaluation_rightMate_eq_coevaluation_tensorLeftHomEquiv (S S' T T' U U' : C)
    [ExactPairing S S'] [ExactPairing S' S] [ExactPairing T T'] [ExactPairing T' T]
    [ExactPairing U U'] (hS : η_ S' S = η_ S S' ≫ (β_ S' S).inv)
    (hT : ε_ T' T = (β_ T T').hom ≫ ε_ T T') (inc : S ⟶ U ⊗ T) :
    (ρ_ U').inv ≫ U' ◁ η_ T' T ≫ (α_ U' T' T).inv ≫
        ((β_ U' T').hom ≫ rightMate S S' (U ⊗ T) (T' ⊗ U') inc) ▷ T =
      (λ_ U').inv ≫ η_ S' S ▷ U' ≫ (α_ S' S U').hom ≫
        S' ◁ ((β_ S U').hom ≫ (tensorLeftHomEquiv S U U' T).symm inc) := by
  set incb : U' ⊗ S ⟶ T := (tensorLeftHomEquiv S U U' T).symm inc with hincb
  set K : U' ⟶ T ⊗ S' := (ρ_ U').inv ≫ U' ◁ η_ S S' ≫ (α_ U' S S').inv ≫ incb ▷ S' with hK
  -- the right-hand side is `K` followed by the inverse braiding
  have hR : (λ_ U').inv ≫ η_ S' S ▷ U' ≫ (α_ S' S U').hom ≫ S' ◁ ((β_ S U').hom ≫ incb) =
      K ≫ (β_ S' T).inv := by
    have n := BraidedCategory.braiding_naturality_left (η_ S' S) U'
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
    simp only [Category.assoc] at n
    have N1 : (ρ_ U').inv ≫ U' ◁ η_ S' S ≫ (α_ U' S' S).inv ≫ (β_ S' U').inv ▷ S =
        (λ_ U').inv ≫ η_ S' S ▷ U' ≫ (α_ S' S U').hom ≫ S' ◁ (β_ S U').hom ≫
          (α_ S' U' S).inv := by
      have e : (ρ_ U').inv ≫ U' ◁ η_ S' S = (λ_ U').inv ≫ η_ S' S ▷ U' ≫ (α_ S' S U').hom ≫
          S' ◁ (β_ S U').hom ≫ (α_ S' U' S).inv ≫ (β_ S' U').hom ▷ S ≫ (α_ U' S' S).hom := by
        rw [n, Iso.inv_hom_id_assoc]
      rw [reassoc_of% e]
      simp
    rw [hK, Category.assoc, Category.assoc, Category.assoc,
      BraidedCategory.braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hS, reassoc_of% N1, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_comp]
  -- the mate of `inc` in terms of `K`
  have hm : rightMate S S' (U ⊗ T) (T' ⊗ U') inc =
      T' ◁ K ≫ (α_ T' T S').inv ≫ ε_ T T' ▷ S' ≫ (λ_ S').hom := by
    rw [hK, hincb]
    dsimp only [rightMate, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
    rw [ExactPairing.tensor_evaluation]
    monoidal
  have hL : (ρ_ U').inv ≫ U' ◁ η_ T' T ≫ (α_ U' T' T).inv ≫
      ((β_ U' T').hom ≫ rightMate S S' (U ⊗ T) (T' ⊗ U') inc) ▷ T = K ≫ (β_ S' T).inv := by
    have n1 := BraidedCategory.braiding_naturality_left K T'
    rw [BraidedCategory.braiding_tensor_left_hom] at n1
    have n2 := BraidedCategory.braiding_naturality_right S' (η_ T' T)
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n2
    simp only [Category.assoc] at n2
    have N2 : S' ◁ η_ T' T ≫ (α_ S' T' T).inv ≫ (β_ S' T').hom ▷ T =
        (ρ_ S').hom ≫ (λ_ S').inv ≫ η_ T' T ▷ S' ≫ (α_ T' T S').hom ≫ T' ◁ (β_ S' T).inv ≫
          (α_ T' S' T).inv := by
      rw [← reassoc_of% n2]
      simp
    have h1 : (β_ U' T').hom ≫ rightMate S S' (U ⊗ T) (T' ⊗ U') inc =
        K ▷ T' ≫ (α_ T S' T').hom ≫ T ◁ (β_ S' T').hom ≫ (α_ T T' S').inv ≫
          ε_ T' T ▷ S' ≫ (λ_ S').hom := by
      rw [hm, ← reassoc_of% n1, hT]
      simp
    rw [h1]
    calc
      _ = 𝟙 _ ⊗≫ (U' ◁ η_ T' T ≫ K ▷ (T' ⊗ T)) ⊗≫ T ◁ (β_ S' T').hom ▷ T ⊗≫
            ε_ T' T ▷ S' ▷ T ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (K ▷ 𝟙_ C ≫ (T ⊗ S') ◁ η_ T' T) ⊗≫ T ◁ (β_ S' T').hom ▷ T ⊗≫
            ε_ T' T ▷ S' ▷ T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = K ⊗≫ T ◁ (S' ◁ η_ T' T ≫ (α_ S' T' T).inv ≫ (β_ S' T').hom ▷ T) ⊗≫
            ε_ T' T ▷ S' ▷ T ⊗≫ 𝟙 _ := by
        monoidal
      _ = K ⊗≫ T ◁ η_ T' T ▷ S' ⊗≫ ((T ⊗ T') ◁ (β_ S' T).inv ≫ ε_ T' T ▷ (S' ⊗ T)) ⊗≫ 𝟙 _ := by
        rw [N2]
        monoidal
      _ = K ⊗≫ T ◁ η_ T' T ▷ S' ⊗≫ (ε_ T' T ▷ (T ⊗ S') ≫ 𝟙_ C ◁ (β_ S' T).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = K ⊗≫ (T ◁ η_ T' T ⊗≫ ε_ T' T ▷ T) ▷ S' ⊗≫ (β_ S' T).inv := by
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
  rw [hL, hR]

end CanonicalAlgebra

end TensorCat
