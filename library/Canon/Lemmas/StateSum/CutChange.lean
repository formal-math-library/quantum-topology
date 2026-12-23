/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Center.HalfBraiding
import Canon.Lemmas.StateSum.TriangleAction

/-!
# Moving a cut across two triangles

A cut from one end of a slit is moved to the other pole through two triangles.  The side through
which the cut leaves becomes the dual of the mate of the two triangles; by dinaturality of the
inclusions into an induced object the two cuts give the same morphism.

## Main results

* `StateSum.EdgeObjects.IsEquivariant.rightMate_fst`: the mate of a state is the reversed state.
* `StateSum.EdgeObjects.IsEquivariant.rightMate_two`: the mate of two triangles.
* `StateSum.EdgeObjects.IsEquivariant.fst_two_eq`: two triangles seen from the reversed side.
* `StateSum.pushR_iotaOf`: a cut moved across a morphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Pivotal
open CenterInduction

universe u u₁ v₁ w

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

namespace EdgeObjects

variable {V : Type w} {O : EdgeObjects tr V}
  {T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z} (hT : O.IsEquivariant T)

include hT

/-- **The mate of a state** is the covector of the reversed order. -/
theorem IsEquivariant.rightMate_fst {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    letI := (O.dual x z hxz).exactPairing
    letI := (O.dual y z hyz).exactPairing
    letI := (O.dual x y hxy).exactPairing
    rightMate (O.obj x z) (O.obj z x) (O.obj y z ⊗ O.obj x y) (O.obj y x ⊗ O.obj z y)
        (T x y z hxy hxz hyz).1 = (T z y x hyz.symm hxz.symm hxy.symm).2 := by
  let _ := (O.dual x z hxz).exactPairing
  let _ := (O.dual y z hyz).exactPairing
  let _ := (O.dual x y hxy).exactPairing
  symm
  apply eq_rightMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation, ← hT.last z y x hyz.symm hxz.symm hxy.symm,
    ← hT.first z x y hxz.symm hyz.symm hxy, ← hT.last x z y hxz hxy hyz.symm]
  have h := coevaluation_transpose (O.dual z x hxz.symm) (O.dual y x hxy.symm) (O.dual z y hyz.symm)
    (T x y z hxy hxz hyz).1
  simp only [swapLast, swapFirst, O.dual_symm x z hxz, O.dual_symm x y hxy,
    O.dual_symm y z hyz] at h ⊢
  change (O.dual y z hyz).η ⊗≫ O.obj y z ◁ (O.dual x y hxy).η ▷ O.obj z y ⊗≫ _ =
    (O.dual x z hxz).η ⊗≫ (T x y z hxy hxz hyz).1 ▷ O.obj z x ⊗≫ 𝟙 _ at h
  calc _ = ((O.dual y z hyz).η ⊗≫ O.obj y z ◁ (O.dual x y hxy).η ▷ O.obj z y ⊗≫
        (O.obj y z ⊗ O.obj x y) ◁ _) := by monoidal
    _ = _ := h
    _ = _ := by monoidal

/-- **The mate of two triangles**, the second on the first side of the first. -/
theorem IsEquivariant.rightMate_two {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hyw : y ≠ w) (hwz : w ≠ z) :
    letI := (O.dual x z hxz).exactPairing
    letI := (O.dual y z hyz).exactPairing
    letI := (O.dual x y hxy).exactPairing
    letI := (O.dual w z hwz).exactPairing
    letI := (O.dual y w hyw).exactPairing
    rightMate (O.obj x z) (O.obj z x) (O.obj w z ⊗ (O.obj y w ⊗ O.obj x y))
        ((O.obj y x ⊗ O.obj w y) ⊗ O.obj z w)
        ((T x y z hxy hxz hyz).1 ≫ (T y w z hyw hyz hwz).1 ▷ O.obj x y ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫ O.obj y x ◁ (T z w y hwz.symm hyz.symm hyw.symm).2 ≫
        (T z y x hyz.symm hxz.symm hxy.symm).2 := by
  let _ := (O.dual x z hxz).exactPairing
  let _ := (O.dual y z hyz).exactPairing
  let _ := (O.dual x y hxy).exactPairing
  let _ := (O.dual w z hwz).exactPairing
  let _ := (O.dual y w hyw).exactPairing
  rw [rightMate_comp (Y' := O.obj y x ⊗ O.obj z y),
    rightMate_comp (Y' := O.obj y x ⊗ (O.obj w y ⊗ O.obj z w)), hT.rightMate_fst hxy hxz hyz,
    rightMate_whiskerRight, hT.rightMate_fst hyw hyz hwz, rightMate_associator_hom,
    Category.assoc]

/-- **Two triangles seen from the reversed side**: the coevaluation of the product of the two
outer sides, then the mate. -/
theorem IsEquivariant.fst_two_eq {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hyw : y ≠ w) (hwz : w ≠ z) :
    (T z y w hyz.symm hwz.symm hyw).1 ≫ O.obj y w ◁ (T z x y hxz.symm hyz.symm hxy).1 ≫
        (α_ _ _ _).inv =
      letI := (O.dual y w hyw).exactPairing
      letI := (O.dual x y hxy).exactPairing
      (λ_ _).inv ≫ η_ (O.obj y w ⊗ O.obj x y) (O.obj y x ⊗ O.obj w y) ▷ O.obj z w ≫
        (α_ _ _ _).hom ≫ (O.obj y w ⊗ O.obj x y) ◁ ((α_ _ _ _).hom ≫
          O.obj y x ◁ (T z w y hwz.symm hyz.symm hyw.symm).2 ≫
            (T z y x hyz.symm hxz.symm hxy.symm).2) := by
  let _ := (O.dual y w hyw).exactPairing
  let _ := (O.dual x y hxy).exactPairing
  rw [← hT.last z y w hyz.symm hwz.symm hyw, ← hT.last z x y hxz.symm hyz.symm hxy,
    ExactPairing.tensor_coevaluation]
  simp only [swapLast, TraceDual.unbendL]
  calc _ = 𝟙 _ ⊗≫ (O.dual y w hyw).η ▷ O.obj z w ⊗≫
        O.obj y w ◁ (𝟙_ C ◁ (T z w y hwz.symm hyz.symm hyw.symm).2 ≫
          (O.dual x y hxy).η ▷ O.obj z y) ⊗≫
        (O.obj y w ⊗ O.obj x y) ◁ (T z y x hyz.symm hxz.symm hxy.symm).2 := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

end EdgeObjects

section Cut

variable [MonoidalPreadditive C] [MonoidalLinear k C] {ι : Type*} {S : ι → C}
  (S' : ι → C) [∀ i, ExactPairing (S i) (S' i)] (V : C) [HasBiproduct (summand S S' V)]

/-- **A cut moved across a morphism** `R : U ⟶ W ⊗ Z`: pushing `Z` out of the block with outer
sides `W'` and `W` gives the block with outer sides `U'` and `U`, the mate of `R` on the left. -/
theorem pushR_iotaOf (o : HomOrthogonal S) (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    {U U' W W' Z Z' : C} [ExactPairing U U'] [ExactPairing W W'] [ExactPairing Z Z']
    (D : Decomposition S (W ⊗ Z)) (E : Decomposition S U) (R : U ⟶ W ⊗ Z) :
    W' ◁ V ◁ R ⊗≫ pushR V Z Z' W' W Z ≫ Z ◁ iotaOf S' V D (Z' ⊗ W') =
      ((λ_ W').inv ≫ η_ Z Z' ▷ W' ≫ (α_ Z Z' W').hom ≫
          Z ◁ rightMate U U' (W ⊗ Z) (Z' ⊗ W') R) ▷ (V ⊗ U) ≫
        (α_ Z U' (V ⊗ U)).hom ≫ Z ◁ iotaOf S' V E U' := by
  have key := iotaOf_dinatural S' V o hs E D U' (Z' ⊗ W') R
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (W' ◁ V ◁ R) ≫ η_ Z Z' ▷ (W' ⊗ V ⊗ (W ⊗ Z))) ⊗≫
        Z ◁ iotaOf S' V D (Z' ⊗ W') := by
        simp only [pushR]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ Z Z' ▷ (W' ⊗ V ⊗ U) ⊗≫
        Z ◁ (dmap V (𝟙 (Z' ⊗ W')) R ≫ iotaOf S' V D (Z' ⊗ W')) := by
        rw [whisker_exchange, dmap]
        monoidal
    _ = _ := by
        rw [← key, dmap]
        monoidal

end Cut

end StateSum
