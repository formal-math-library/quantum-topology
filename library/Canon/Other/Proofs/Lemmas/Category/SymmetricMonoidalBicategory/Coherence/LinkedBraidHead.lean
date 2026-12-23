import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LinkedSlide

/-!
# The pick of the first letter in a braid move

A braid move links at the pick of its first letter: along either side the letter is pushed to the
right end by two cells replacing an exchange, and the squares left agree by the naturality of the
braiding at the exchange of the other two letters.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u o

/-- A composite ending in the cancellation of an endomorphism on the right may be replaced, with a
further 1-morphism behind, by one equal to it. -/
theorem whiskerRight_cancel_unit {B : Type u} [Bicategory.{w, v} B] {p q r : B}
    {F R' u₀ F' : p ⟶ q} {j j' : q ⟶ q} {l : q ⟶ r} {Z : p ⟶ r} {P : F ⟶ F'} {C : F' ⟶ u₀ ≫ j}
    {U₁ : j ⟶ j'}
    {U₂ : j' ⟶ 𝟙 q} {R : F ⟶ R'} {S : R' ⟶ u₀}
    (h : P ≫ C ≫ u₀ ◁ (U₁ ≫ U₂) ≫ (ρ_ u₀).hom = R ≫ S) (X : u₀ ≫ l ⟶ Z) :
    P ▷ l ≫ C ▷ l ≫ (α_ u₀ j l).hom ≫ u₀ ◁ U₁ ▷ l ≫ u₀ ◁ U₂ ▷ l ≫ u₀ ◁ (λ_ l).hom ≫ X =
      R ▷ l ≫ S ▷ l ≫ X := by
  rw [← comp_whiskerRight_assoc R S, ← h]
  simp

namespace SymmetricMonoidalBicategoryData.SwapWord

open SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A triangle behind a letter, read as a square of an empty word, is a triangle. -/
theorem tensor_paste_triangle (a : M) {x b b' c : M} {u : b ⟶ tensorObj c x}
    {v : b' ⟶ tensorObj c x} {f : b ⟶ b'} (φ : f ≫ v ≅ u) :
    BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.changeSides (Iso.refl f) (tensorId c x).symm
            (φ ≪≫ (ρ_ u).symm : BicatSquare u v f (𝟙 _))))
        (associatorInvNat (𝟙 a) (𝟙 c) (𝟙 x)) =
      BicatSquare.changeSides (Iso.refl _)
        ((tensorId (tensorObj a c) x).symm ≪≫ tensorIso (tensorId a c).symm (Iso.refl _))
        (((α_ _ _ _).symm ≪≫
            whiskerRightIso (compTensorLeft a f v ≪≫ tensorIso (Iso.refl _) φ) _) ≪≫
            (ρ_ _).symm :
          BicatSquare (tensorHom (𝟙 a) u ≫ (associator a c x).inv)
            (tensorHom (𝟙 a) v ≫ (associator a c x).inv) (tensorHom (𝟙 a) f) (𝟙 _)) := by
  have e : associatorInvNat (𝟙 a) (𝟙 c) (𝟙 x) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId c x) ≪≫ tensorId a (tensorObj c x)).symm
        (tensorIso (tensorId a c) (Iso.refl _) ≪≫ tensorId (tensorObj a c) x).symm
        (BicatSquare.idSides (associator a c x).inv) := by
    simp only [associatorInvNat]
    rw [isTransformation.associatorNat_id' a c x, BicatSquare.mate_changeSides,
      BicatSquare.mate_idSides]
  rw [e, BicatSquare.id_id a]
  ext
  simp [unitors_equal]
  have hk : tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) ((ρ_ u).inv ≫ u ◁ (tensorId c x).inv) ≫
      (tensor.mapComp (Prod.mkHom (𝟙 a) u) (Prod.mkHom (𝟙 a) (tensorHom (𝟙 c) (𝟙 x)))).hom ≫
      tensorHom (𝟙 a) u ◁ (tensorHom₂ (𝟙 (𝟙 a)) (tensorId c x).hom ≫
        (tensorId a (tensorObj c x)).hom) ≫ (ρ_ _).hom =
      tensorHom₂ (ρ_ (𝟙 a)).hom (𝟙 u) := by
    have h := tensor.map₂_right_unitor
      (Prod.mkHom (𝟙 a) u : (a, b) ⟶ (a, tensorObj c x))
    have n := tensor.map₂_whisker_left (Prod.mkHom (𝟙 a) u : (a, b) ⟶ (a, tensorObj c x))
      (Prod.mkHom (𝟙 (𝟙 a)) (tensorId c x).inv :
        (Prod.mkHom (𝟙 a) (𝟙 (tensorObj c x)) : (a, tensorObj c x) ⟶ (a, tensorObj c x)) ⟶
          Prod.mkHom (𝟙 a) (tensorHom (𝟙 c) (𝟙 x)))
    change tensorHom₂ (𝟙 a ◁ 𝟙 (𝟙 a)) (u ◁ (tensorId c x).inv) = _ at n
    rw [Bicategory.whiskerLeft_id] at n
    have e : tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) ((ρ_ u).inv ≫ u ◁ (tensorId c x).inv) =
        tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) (ρ_ u).inv ≫
          tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) (u ◁ (tensorId c x).inv) := by
      rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
    rw [e, n]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc, ← tensor.map₂_comp_assoc]
    simp
    erw [tensor.map₂_id, Bicategory.whiskerLeft_id, Category.id_comp, ← h, ← tensor.map₂_comp]
    simp
  have e₂ : tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) (φ.hom ≫ (ρ_ u).inv ≫ u ◁ (tensorId c x).inv) =
      tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) φ.hom ≫
        tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) ((ρ_ u).inv ≫ u ◁ (tensorId c x).inv) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have e₃ : tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) φ.hom ≫ tensorHom₂ (ρ_ (𝟙 a)).hom (𝟙 u) =
      tensorHom₂ (ρ_ (𝟙 a)).hom (𝟙 (f ≫ v)) ≫ tensorHom₂ (𝟙 (𝟙 a)) φ.hom := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  have k : tensorHom₂ (𝟙 (𝟙 a ≫ 𝟙 a)) (φ.hom ≫ (ρ_ u).inv ≫ u ◁ (tensorId c x).inv) ≫
      (tensor.mapComp (Prod.mkHom (𝟙 a) u) (Prod.mkHom (𝟙 a) (tensorHom (𝟙 c) (𝟙 x)))).hom ≫
      tensorHom (𝟙 a) u ◁ (tensorHom₂ (𝟙 (𝟙 a)) (tensorId c x).hom ≫
        (tensorId a (tensorObj c x)).hom) ≫ (ρ_ _).hom =
      tensorHom₂ (ρ_ (𝟙 a)).hom (𝟙 (f ≫ v)) ≫ tensorHom₂ (𝟙 (𝟙 a)) φ.hom := by
    rw [e₂, Category.assoc, hk, e₃]
  exact congrArg ((tensor.mapComp (Prod.mkHom (𝟙 a) f) (Prod.mkHom (𝟙 a) v)).inv ▷
    (associator a c x).inv ≫ ·) (whiskerRight_cancel_unit k _)

variable {O : Type o} {obj : O → M} (x y z : O) (L : List O)

/-- The two sides of the braid move, followed by pushing the first letter to the right end, agree
along the square of one braiding. -/
theorem isCompatible_braidFace_squarePast :
    BicatSquare.IsCompatible
      (BicatSquare.paste (braidFace (obj x) (obj y) (obj z) (nest obj L))
        (squarePast obj y z (Pick.head (x := x) L)))
      (braidingNat (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L)))
      (toEndTwice (obj x) (obj y) (obj z) (nest obj L))
      (toEndTwice (obj x) (obj z) (obj y) (nest obj L)) := by
  rw [toEndTwice_eq, toEndTwice_eq]
  exact ((isCompatible_squarePast y z (Pick.head (x := x) L)).symm.pasteLeft _).trans
    (isCompatible_braidFace_chart (obj x) (obj y) (obj z) (nest obj L))

/-- The squares of the first letter along the two sides of the braid move are natural along it. -/
theorem isNatural_braid_head :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (swapHeadToEnd (obj x) (obj y) (nest obj (z :: L)) ≪≫ (ρ_ _).symm :
          BicatSquare ((Pick.head (x := x) (y :: z :: L)).eval obj)
            ((Pick.tail y (Pick.head (x := x) (z :: L))).eval obj)
            (swapHead (obj x) (obj y) (nest obj (z :: L))) (𝟙 _))
        (BicatSquare.comp
          (liftToEnd (obj x) (obj y) (obj z) (nest obj L) ≪≫ (ρ_ _).symm :
            BicatSquare ((Pick.tail y (Pick.head (x := x) (z :: L))).eval obj)
              ((Pick.tail y (Pick.tail z (Pick.head (x := x) L))).eval obj)
              (tensorHom (𝟙 (obj y)) (swapHead (obj x) (obj z) (nest obj L))) (𝟙 _))
          (squarePast obj y z (Pick.head (x := x) L))))
      (BicatSquare.comp (braidingNat (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L)))
        (BicatSquare.comp
          (swapHeadToEnd (obj x) (obj z) (nest obj (y :: L)) ≪≫ (ρ_ _).symm :
            BicatSquare ((Pick.head (x := x) (z :: y :: L)).eval obj)
              ((Pick.tail z (Pick.head (x := x) (y :: L))).eval obj)
              (swapHead (obj x) (obj z) (nest obj (y :: L))) (𝟙 _))
          (liftToEnd (obj x) (obj z) (obj y) (nest obj L) ≪≫ (ρ_ _).symm :
            BicatSquare ((Pick.tail z (Pick.head (x := x) (y :: L))).eval obj)
              ((Pick.tail z (Pick.tail y (Pick.head (x := x) L))).eval obj)
              (tensorHom (𝟙 (obj z)) (swapHead (obj x) (obj y) (nest obj L))) (𝟙 _))))
      (swapHeadBraid (obj x) (obj y) (obj z) (nest obj L)).hom
      ((λ_ _).hom ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ _ ◁ (λ_ (𝟙 _)).inv) := by
  have h := isCompatible_braidFace_squarePast (obj := obj) x y z L
  simp only [BicatSquare.IsCompatible] at h
  simp only [BicatSquare.IsNatural]
  dsimp only [BicatSquare.paste, BicatSquare.comp, braidFace, toEndTwice, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at h ⊢
  generalize swapHeadBraid (obj x) (obj y) (obj z) (nest obj L) = θ at h ⊢
  generalize squarePast obj y z (Pick.head (x := x) L) = t at h ⊢
  generalize braidingNat (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L)) = β at h ⊢
  generalize liftToEnd (obj x) (obj y) (obj z) (nest obj L) = φ₂ at h ⊢
  generalize liftToEnd (obj x) (obj z) (obj y) (nest obj L) = ψ₂ at h ⊢
  generalize swapHeadToEnd (obj x) (obj y) (nest obj (z :: L)) = φ₁ at h ⊢
  generalize swapHeadToEnd (obj x) (obj z) (nest obj (y :: L)) = ψ₁ at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  let P := (Pick.tail z (Pick.tail y (Pick.head (x := x) L))).eval obj
  calc
    _ = 𝟙 _ ⊗≫ θ.hom ▷ P ⊗≫
          (tensorHom (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L)) ◁
            ((α_ _ _ _).hom ≫ swapHead (obj x) (obj z) (nest obj (y :: L)) ◁ ψ₂.hom ≫ ψ₁.hom) ≫
            β.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (θ.hom ≫ θ.inv) ▷ P ⊗≫
          swapHead (obj x) (obj y) (nest obj (z :: L)) ◁
            tensorHom (𝟙 (obj y)) (swapHead (obj x) (obj z) (nest obj L)) ◁ t.hom ⊗≫
          (swapHead (obj x) (obj y) (nest obj (z :: L)) ◁ φ₂.hom ⊗≫ φ₁.hom) ▷
            tensorHom (swapHead (obj y) (obj z) (nest obj L)) (𝟙 (obj x)) ⊗≫ 𝟙 _ := by
      rw [h]; simp only [P]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; simp only [P]; bicategory

/-- The pick of the first letter carried back through the side of the braid move which exchanges
it first. -/
theorem pull_braid_head_left :
    pull obj (.comp (.swap x y (z :: L)) (.comp (.lift y (.swap x z L)) (.swap y z (x :: L))))
        (Pick.tail z (Pick.tail y (Pick.head (x := x) L))) =
      ⟨_, Pick.head (y :: z :: L), .comp (.id _) (.comp (.lift y (.id _)) (.swap y z L)),
        BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
          (BicatSquare.comp (squareFst obj x y (z :: L))
            (BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
              (BicatSquare.comp
                (BicatSquare.paste
                  (BicatSquare.tensor (BicatSquare.id (𝟙 (obj y))) (squareFst obj x z L))
                  (associatorInvNat (𝟙 (obj y)) (𝟙 (nest obj (z :: L))) (𝟙 (obj x))))
                (squarePast obj y z (Pick.head (x := x) L)))))⟩ := by
  rw [pull.eq_2, pull.eq_2, pull.eq_7]
  dsimp only
  rw [pull.eq_4, pull.eq_6]
  dsimp only
  rw [pull.eq_6]

/-- The pick of the first letter carried back through the side of the braid move which exchanges
the other letters first. -/
theorem pull_braid_head_right :
    pull obj (.comp (.lift x (.swap y z L)) (.comp (.swap x z (y :: L)) (.lift z (.swap x y L))))
        (Pick.tail z (Pick.tail y (Pick.head (x := x) L))) =
      ⟨_, Pick.head (y :: z :: L), .comp (.swap y z L) (.comp (.id _) (.lift z (.id _))),
        BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
          (BicatSquare.comp (braidingNat (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L)))
            (BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
              (BicatSquare.comp (squareFst obj x z (y :: L))
                (BicatSquare.paste
                  (BicatSquare.tensor (BicatSquare.id (𝟙 (obj z))) (squareFst obj x y L))
                  (associatorInvNat (𝟙 (obj z)) (𝟙 (nest obj (y :: L))) (𝟙 (obj x)))))))⟩ := by
  rw [pull.eq_2, pull.eq_2, pull.eq_4]
  dsimp only
  rw [pull.eq_6]
  dsimp only
  rw [pull.eq_6]
  dsimp only
  rw [pull.eq_3]

/-- The braid move links at the pick of its first letter. -/
theorem braid_head_linked :
    Pulled.Linked obj ((SwapMove.braid x y z L).eval obj)
      (pull obj (.comp (.swap x y (z :: L)) (.comp (.lift y (.swap x z L)) (.swap y z (x :: L))))
        (Pick.tail z (Pick.tail y (Pick.head (x := x) L))))
      (pull obj (.comp (.lift x (.swap y z L)) (.comp (.swap x z (y :: L)) (.lift z (.swap x y L))))
        (Pick.tail z (Pick.tail y (Pick.head (x := x) L)))) := by
  rw [pull_braid_head_left, pull_braid_head_right]
  refine .mk (((SwapMove.leftUnit _).trans ((SwapMove.whiskerRight (.liftId y _) _).trans
    (.leftUnit _))).trans ((SwapMove.rightUnit _).symm.trans (.whiskerLeft _
      ((SwapMove.liftId z _).symm.trans (SwapMove.leftUnit _).symm)))) ?_
  simp only [squareFst]
  rw [tensor_paste_triangle, tensor_paste_triangle]
  simp only [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides]
  refine (isNatural_braid_head x y z L).changeSides ?_ ?_
  · simp [SwapMove.eval]
  · have h := map₂_units (SymmetricMonoidalHomomorphism.rightTensoring (obj x))
      (swapHead (obj y) (obj z) (nest obj L)) (tensorId (obj y) (nest obj (z :: L)))
      (tensorId (obj z) (nest obj (y :: L)))
    rw [rightTensoring_mapId, rightTensoring_mapId] at h
    simp only [SymmetricMonoidalHomomorphism.compTensorRight_eq]
    exact h

end SymmetricMonoidalBicategoryData.SwapWord

end Canon
