/-
The normalised transpositions of the legs of a germ.
-/
import Canon.Lemmas.TensorCat.PivotalRotation
import Canon.Lemmas.TensorCat.Shadow.Legs
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# The normalised transpositions

When the twist of every colour is the square of its root, the normalised transpositions of the legs
are involutions and satisfy the braid relation.  Their product in one order turns the vector in
the plane, and the reversal of the three legs is the half twist times the product of the three
roots.  For the pairing each transposition is adjoint to the other.

## Main definitions

* `TensorCat.Shadow.halfTwist`: the three crossings that reverse three legs.

## Main results

* `TensorCat.Shadow.swapFirst_swapFirst`, `TensorCat.Shadow.swapLast_swapLast`,
  `TensorCat.Shadow.swap_braid`: the relations of the symmetric group.
* `TensorCat.Shadow.swapLast_swapFirst`: the product turns the vector.
* `TensorCat.Shadow.swapFirst_swapLast_swapFirst`: the reversal is the half twist.
* `TensorCat.Shadow.multiplicityPairing_swapFirst`,
  `TensorCat.Shadow.multiplicityPairing_swapLast`: adjointness for the pairing.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The positive half twist of three legs, the third arriving first. -/
def halfTwist {X Y Z : C} (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) : 𝟙_ C ⟶ Z ⊗ (Y ⊗ X) :=
  f ≫ (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
    (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The twist passes between the two factors of a vector. -/
theorem comp_twist_slide (hθ : IsRibbon θ) {A Z : C} (f : 𝟙_ C ⟶ A ⊗ Z) :
    f ≫ θ.hom.app A ▷ Z = f ≫ A ◁ θ.hom.app Z := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Aᘁ : C)) f
  have h : η_ A (Aᘁ : C) ≫ θ.hom.app A ▷ (Aᘁ : C) =
      η_ A (Aᘁ : C) ≫ A ◁ θ.hom.app (Aᘁ : C) := by
    rw [← hθ.2 A]
    exact (coevaluation_comp_rightAdjointMate (θ.hom.app A)).symm
  have hn := θ.hom.naturality g
  dsimp only [Functor.id_obj, Functor.id_map] at h hn ⊢
  rw [Category.assoc, whisker_exchange, ← Category.assoc, h, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← hn, MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The double braiding of the first two of three legs, for scalar twists. -/
theorem monodromy_left (hθ : IsRibbon θ) {X Y Z : C} {a b c : k}
    (ha : θ.hom.app X = a • 𝟙 X) (hb : θ.hom.app Y = b • 𝟙 Y) (hc : θ.hom.app Z = c • 𝟙 Z)
    (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    (a * b) • (f ≫ (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (β_ Y X).hom ▷ Z ≫ (α_ X Y Z).hom) =
      c • f := by
  have h := congrArg (· ≫ (α_ X Y Z).hom) (comp_twist_slide hθ (f ≫ (α_ X Y Z).inv))
  dsimp only [Functor.id_obj] at h
  rw [hθ.1 X Y, ha, hb, hc] at h
  simpa [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    Linear.smul_comp, tensorHom_def, mul_comm, smul_smul] using h

/-- The double braiding of the last two of three legs, for scalar twists. -/
theorem monodromy_right (hθ : IsRibbon θ) {X Y Z : C} {a b c : k}
    (ha : θ.hom.app X = a • 𝟙 X) (hb : θ.hom.app Y = b • 𝟙 Y) (hc : θ.hom.app Z = c • 𝟙 Z)
    (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    (b * c) • (f ≫ X ◁ (β_ Y Z).hom ≫ X ◁ (β_ Z Y).hom) = a • f := by
  have h := (comp_twist_slide hθ f).symm
  dsimp only [Functor.id_obj] at h
  rw [hθ.1 Y Z, ha, hb, hc] at h
  simpa [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    Linear.smul_comp, tensorHom_def, mul_comm, smul_smul] using h

variable {ι : Type*} (V : ι → C) (r : ι → k)

/-- A leg has the twist of its colour, in either direction. -/
theorem twist_legObj (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
    (x : ι × Bool) : θ.hom.app (legObj V x) = r x.1 ^ 2 • 𝟙 (legObj V x) := by
  obtain ⟨i, _ | _⟩ := x
  · have e := hθ.2 (V i)
    dsimp only [Functor.id_obj] at e
    show θ.hom.app ((V i)ᘁ : C) = r i ^ 2 • 𝟙 ((V i)ᘁ : C)
    rw [← e, h i, rightAdjointMate_smul_id]
  · exact h i

variable {V r} {x y z : ι × Bool}

/-- The transposition of the first two legs is an involution. -/
theorem swapFirst_swapFirst (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
    (f : multiplicitySpace V x y z) : swapFirst k V r (swapFirst k V r f) = f := by
  have m := monodromy_left hθ (twist_legObj V r hθ h x) (twist_legObj V r hθ h y)
    (twist_legObj V r hθ h z) f
  calc
    _ = (r z.1 ^ 2)⁻¹ • ((r x.1 ^ 2 * r y.1 ^ 2) • (f ≫ (α_ _ _ _).inv ≫
          (β_ (legObj V x) (legObj V y)).hom ▷ legObj V z ≫
          (β_ (legObj V y) (legObj V x)).hom ▷ legObj V z ≫ (α_ _ _ _).hom)) := by
      simp only [swapFirst, Linear.smul_comp, smul_smul, Category.assoc, Iso.hom_inv_id_assoc]
      congr 1
      field_simp
    _ = f := by
      rw [m, inv_smul_smul₀ (pow_ne_zero _ (hr _))]

/-- The transposition of the last two legs is an involution. -/
theorem swapLast_swapLast (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
    (f : multiplicitySpace V x y z) : swapLast k V r (swapLast k V r f) = f := by
  have m := monodromy_right hθ (twist_legObj V r hθ h x) (twist_legObj V r hθ h y)
    (twist_legObj V r hθ h z) f
  calc
    _ = (r x.1 ^ 2)⁻¹ • ((r y.1 ^ 2 * r z.1 ^ 2) • (f ≫
          legObj V x ◁ (β_ (legObj V y) (legObj V z)).hom ≫
          legObj V x ◁ (β_ (legObj V z) (legObj V y)).hom)) := by
      simp only [swapLast, Linear.smul_comp, smul_smul, Category.assoc]
      congr 1
      field_simp
    _ = f := by
      rw [m, inv_smul_smul₀ (pow_ne_zero _ (hr _))]

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The reversal of three objects by the other triple of crossings. -/
theorem halfTwist_eq {X Y Z : C} (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    halfTwist f = f ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
      (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom := by
  rw [halfTwist, BraidedCategory.yang_baxter]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The reversal by transpositions is the half twist times the three roots. -/
theorem swapFirst_swapLast_swapFirst (hr : ∀ i, r i ≠ 0) (f : multiplicitySpace V x y z) :
    swapFirst k V r (swapLast k V r (swapFirst k V r f)) =
      (r x.1 * r y.1 * r z.1) • halfTwist f := by
  simp only [swapFirst, swapLast, halfTwist, Linear.smul_comp, smul_smul, Category.assoc]
  congr 1
  have := hr x.1; have := hr y.1; have := hr z.1
  field_simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The braid relation. -/
theorem swap_braid (hr : ∀ i, r i ≠ 0) (f : multiplicitySpace V x y z) :
    swapFirst k V r (swapLast k V r (swapFirst k V r f)) =
      swapLast k V r (swapFirst k V r (swapLast k V r f)) := by
  rw [swapFirst_swapLast_swapFirst hr, halfTwist_eq]
  simp only [swapFirst, swapLast, Linear.smul_comp, smul_smul, Category.assoc]
  congr 1
  have := hr x.1; have := hr y.1; have := hr z.1
  field_simp

/-- The product of the two transpositions turns the vector in the plane. -/
theorem swapLast_swapFirst (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
    (f : multiplicitySpace V x y z) :
    swapLast k V r (swapFirst k V r f) =
      turn θ f ≫ (α_ (legObj V y) (legObj V z) (legObj V x)).hom := by
  have e := twist_legObj V r hθ h x
  dsimp only [Functor.id_obj] at e
  simp only [swapFirst, swapLast, turn, Linear.smul_comp, smul_smul, Category.assoc]
  dsimp only [Functor.id_obj]
  simp only [e, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc,
    BraidedCategory.braiding_tensor_right_hom, Iso.inv_hom_id, Category.comp_id]
  congr 1
  have := hr x.1; have := hr y.1; have := hr z.1
  field_simp

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A crossing of the outer two of three nested caps. -/
theorem crossing_tripleCap_outer {X X' Y Y' Z Z' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cY : Y ⊗ Y' ⟶ 𝟙_ C)
    (cZ : Z ⊗ Z' ⟶ 𝟙_ C) :
    (X ⊗ (Y ⊗ Z)) ◁ (Z' ◁ (β_ X' Y').hom) ≫ tripleCap cX cY cZ =
      ((α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom) ▷ (Z' ⊗ (X' ⊗ Y')) ≫
        tripleCap cY cX cZ := by
  have e : ∀ {P P' Q Q' R R' : C} (c₁ : P ⊗ P' ⟶ 𝟙_ C) (c₂ : Q ⊗ Q' ⟶ 𝟙_ C)
      (c₃ : R ⊗ R' ⟶ 𝟙_ C), tripleCap c₁ c₂ c₃ =
        𝟙 _ ⊗≫ (P ⊗ Q) ◁ c₃ ▷ (Q' ⊗ P') ⊗≫ nestCap c₁ c₂ := by
    intros
    simp only [tripleCap, nestCap]
    monoidal
  rw [e, e]
  calc
    _ = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ ((Z ⊗ Z') ◁ (β_ X' Y').hom ≫ cZ ▷ (Y' ⊗ X')) ⊗≫ nestCap cX cY := by
      monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ cZ ▷ (X' ⊗ Y') ⊗≫ ((X ⊗ Y) ◁ (β_ X' Y').hom ≫ nestCap cX cY) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ Y) ◁ cZ ≫ (β_ X Y).hom ▷ 𝟙_ C) ▷ (X' ⊗ Y') ⊗≫ nestCap cY cX := by
      rw [crossing_nestCap]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A crossing of the inner two of three nested caps. -/
theorem crossing_tripleCap_inner {X X' Y Y' Z Z' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cY : Y ⊗ Y' ⟶ 𝟙_ C)
    (cZ : Z ⊗ Z' ⟶ 𝟙_ C) :
    (X ⊗ (Y ⊗ Z)) ◁ ((α_ Y' Z' X').inv ≫ (β_ Y' Z').hom ▷ X' ≫ (α_ Z' Y' X').hom) ≫
        tripleCap cX cY cZ =
      (X ◁ (β_ Y Z).hom) ▷ (Y' ⊗ (Z' ⊗ X')) ≫ tripleCap cX cZ cY := by
  have e : ∀ {P P' Q Q' R R' : C} (c₁ : P ⊗ P' ⟶ 𝟙_ C) (c₂ : Q ⊗ Q' ⟶ 𝟙_ C)
      (c₃ : R ⊗ R' ⟶ 𝟙_ C), tripleCap c₁ c₂ c₃ =
        𝟙 _ ⊗≫ P ◁ nestCap c₂ c₃ ▷ P' ⊗≫ c₁ := by
    intros
    simp only [tripleCap, nestCap]
    monoidal
  rw [e, e]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ Z) ◁ (β_ Y' Z').hom ≫ nestCap cY cZ) ▷ X' ⊗≫ cX := by monoidal
    _ = _ := by
      rw [crossing_nestCap]; monoidal

omit [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The pairing is linear in the first vector. -/
theorem pairVectors_smul_left {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (a : k) (f : 𝟙_ C ⟶ A)
    (g : 𝟙_ C ⟶ B) : pairVectors c (a • f) g = a • pairVectors c f g := by
  simp [pairVectors, tensorHom_def]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The pairing is linear in the second vector. -/
theorem pairVectors_smul_right {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (a : k) (f : 𝟙_ C ⟶ A)
    (g : 𝟙_ C ⟶ B) : pairVectors c f (a • g) = a • pairVectors c f g := by
  simp [pairVectors, tensorHom_def, MonoidalLinear.whiskerLeft_smul]

/-- For the pairing the transposition of the first two legs is adjoint to that of the last two. -/
theorem multiplicityPairing_swapFirst (θ : 𝟭 C ≅ 𝟭 C) (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg x) (negLeg y)) :
    multiplicityPairing k θ V (swapFirst k V r f) g =
      multiplicityPairing k θ V f (swapLast k V r g) := by
  rw [multiplicityPairing_eq_pairVectors, multiplicityPairing_eq_pairVectors, swapFirst, swapLast,
    pairVectors_smul_left, pairVectors_smul_right]
  congr 2
  conv_lhs => rw [← Category.comp_id g]
  conv_rhs => rw [← Category.comp_id f]
  rw [← pairVectors_comp, ← pairVectors_comp, tensorHom_id, id_tensorHom]
  congr 1
  exact (crossing_tripleCap_outer _ _ _).symm

/-- For the pairing the transposition of the last two legs is adjoint to that of the first two. -/
theorem multiplicityPairing_swapLast (θ : 𝟭 C ≅ 𝟭 C) (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg y) (negLeg z) (negLeg x)) :
    multiplicityPairing k θ V (swapLast k V r f) g =
      multiplicityPairing k θ V f (swapFirst k V r g) := by
  rw [multiplicityPairing_eq_pairVectors, multiplicityPairing_eq_pairVectors, swapFirst, swapLast,
    pairVectors_smul_left, pairVectors_smul_right]
  congr 2
  conv_lhs => rw [← Category.comp_id g]
  conv_rhs => rw [← Category.comp_id f]
  rw [← pairVectors_comp, ← pairVectors_comp, tensorHom_id, id_tensorHom]
  congr 1
  exact (crossing_tripleCap_inner _ _ _).symm

end TensorCat.Shadow
