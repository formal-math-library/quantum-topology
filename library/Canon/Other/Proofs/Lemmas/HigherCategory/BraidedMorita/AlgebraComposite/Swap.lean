import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Factor

/-!
# Balancings in the two slots of a tensor product commute

Moving an object of the middle category across a pair from the left factor of a tensor product
and another one from the right factor can be done in either order: the two orders differ by the
braiding of the middle category, which its images in the two centres respect with opposite
orientations.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- Two balancings can be exchanged along a morphism of the balancing category. -/
theorem BalancedFunctor.balance_swap {k : Type w} [CommRing k]
    {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
    {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
    {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L]
    (U : BalancedFunctor k B M N L) (X : M) {b b' : B} (σ : b ⊗ b' ⟶ b' ⊗ b) (Y : N) :
    (U.toFunctor.map ((αᵣ X b b').inv ≫ X ⊴ᵣ σ ≫ (αᵣ X b' b).hom)).app Y ≫
        (U.balance (X ⊙ᵣ b') b Y).hom ≫ (U.balance X b' (b ⊙ₗ Y)).hom =
      (U.balance (X ⊙ᵣ b) b' Y).hom ≫ (U.balance X b (b' ⊙ₗ Y)).hom ≫
        (U.toFunctor.obj X).map ((αₗ b b' Y).inv ≫ σ ⊵ₗ Y ≫ (αₗ b' b Y).hom) := by
  rw [Functor.map_comp, NatTrans.comp_app, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    Category.assoc, ← U.pentagon X b' b Y, reassoc_of% U.balance_naturality_middle X σ Y,
    ← cancel_epi ((U.toFunctor.map (αᵣ X b b').hom).app Y), ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, ← reassoc_of% U.pentagon X b b' Y]
  simp [← Functor.map_comp]

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A composite crossing of pairs, written in two orders, for an object crossing backwards. -/
private theorem swap_left {X X' : C} (h : HalfBraiding X) (c m : C) :
    ((α_ (c ⊗ X) m X').inv ≫ ((α_ c X m).hom ≫ c ◁ (h.β m).hom ≫ (α_ c m X).inv) ▷ X') ≫
        (α_ (c ⊗ m) X X').hom ≫ (c ⊗ m) ◁ (h.β X').hom ≫ (α_ (c ⊗ m) X' X).inv =
      ((α_ c X (m ⊗ X')).hom ≫ c ◁ (h.β (m ⊗ X')).hom ≫ (α_ c (m ⊗ X') X).inv) ≫
        (α_ c m X').inv ▷ X := by
  rw [h.monoidal]
  monoidal

/-- A composite crossing of pairs, written in two orders, for an object crossing forwards. -/
private theorem swap_right {Y Y' : C} (h : HalfBraiding Y') (d n : C) :
    ((α_ Y Y' (d ⊗ n)).inv ≫ (h.β Y).inv ▷ (d ⊗ n) ≫ (α_ Y' Y (d ⊗ n)).hom) ≫
        Y' ◁ (α_ Y d n).inv ≫ (α_ Y' (Y ⊗ d) n).inv ≫ (h.β (Y ⊗ d)).hom ▷ n ≫
          (α_ (Y ⊗ d) Y' n).hom =
      Y ◁ ((α_ Y' d n).inv ≫ (h.β d).hom ▷ n ≫ (α_ d Y' n).hom) ≫ (α_ Y d (Y' ⊗ n)).inv := by
  rw [h.monoidal]
  calc _ = 𝟙 _ ⊗≫ ((h.β Y).inv ≫ (h.β Y).hom) ▷ (d ⊗ n) ⊗≫
        (Y ◁ (h.β d).hom) ▷ n ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- Whiskered morphisms between two morphisms compose inside the whiskering. -/
private theorem whiskerLeft_comp_mid {V₁ V₂ W₁ W₂ W₃ W₄ : C} (Z : C) (p : V₁ ⟶ Z ⊗ W₁)
    (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) (h : W₃ ⟶ W₄) (q : Z ⊗ W₄ ⟶ V₂) :
    (p ≫ Z ◁ f) ≫ Z ◁ g ≫ Z ◁ h ≫ q = p ≫ Z ◁ (f ≫ g ≫ h) ≫ q := by
  simp

/-- Whiskered morphisms between two morphisms compose inside the whiskering. -/
private theorem whiskerRight_comp_mid {V₁ V₂ W₁ W₂ W₃ W₄ : C} (Z : C) (p : V₁ ⟶ W₁ ⊗ Z)
    (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) (h : W₃ ⟶ W₄) (q : W₄ ⊗ Z ⟶ V₂) :
    (p ≫ f ▷ Z) ≫ g ▷ Z ≫ h ▷ Z ≫ q = p ≫ (f ≫ g ≫ h) ▷ Z ≫ q := by
  simp

end

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace AlgebraComposite

attribute [local instance] rightAction leftAction tensorLeftLinearC tensorRightLinearC
  tensorLeftLinearD tensorRightLinearD

variable {C : CentralAlgebra A B} {D : CentralAlgebra B E}
  {P : PresentableLinearCategory.{w, v, u} k}
  (U : BalancedFunctor k B.carrier C.carrier D.carrier P.carrier)

/-- In the first algebra the inverse braiding acts as the half-braiding of the middle category. -/
theorem rightFunctor_braiding (b b' : B.carrier) :
    μ C.rightFunctor b b' ≫ C.rightFunctor.map (β_ b' b).inv ≫ δ C.rightFunctor b' b =
      ((C.central.right.obj b).2.β (C.central.right.obj b').1).hom := by
  have h := congrArg (fun t ↦ t.f) (C.central.right_braided b b')
  have e₁ : μ C.rightFunctor b b' = (μ C.central.right b b').f := Category.id_comp _
  have e₂ : δ C.rightFunctor b' b = (δ C.central.right b' b).f := Category.comp_id _
  have e₃ : (μ C.central.right b' b).f ≫ (δ C.central.right b' b).f = 𝟙 _ :=
    congrArg (fun t ↦ t.f) (Functor.Monoidal.μ_δ C.central.right b' b)
  rw [e₁, e₂]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e₃).trans (Category.comp_id _)))

/-- In the second algebra the inverse braiding acts as the inverse half-braiding. -/
theorem leftFunctor_braiding (b b' : B.carrier) :
    μ D.leftFunctor b b' ≫ D.leftFunctor.map (β_ b' b).inv ≫ δ D.leftFunctor b' b =
      ((D.central.left.obj b').2.β (D.central.left.obj b).1).inv := by
  have h : μ D.central.left b b' ≫ D.central.left.map (β_ b' b).inv =
      (β_ (D.central.left.obj b') (D.central.left.obj b)).inv ≫ μ D.central.left b' b := by
    rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← D.central.left.map_comp,
      Iso.hom_inv_id, D.central.left.map_id, Category.comp_id]
  have e₁ : μ D.leftFunctor b b' = (μ D.central.left b b').f := Category.id_comp _
  have e₂ : δ D.leftFunctor b' b = (δ D.central.left b' b).f := Category.comp_id _
  have e₃ : (μ D.central.left b' b).f ≫ (δ D.central.left b' b).f = 𝟙 _ :=
    congrArg (fun t ↦ t.f) (Functor.Monoidal.μ_δ D.central.left b' b)
  rw [e₁, e₂]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((congrArg (· ≫ _) (congrArg (fun t ↦ t.f) h)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e₃).trans (Category.comp_id _)))).trans ?_
  refine (cancel_epi ((D.central.left.obj b').2.β (D.central.left.obj b).1).hom).1 ?_
  exact (congrArg (fun t ↦ t.f)
    (β_ (D.central.left.obj b') (D.central.left.obj b)).hom_inv_id).trans (Iso.hom_inv_id _).symm

/-- Two balancings composed with morphisms commute if the morphisms around them do. -/
theorem balance_comm_aux {C₁ C₂ C₃ Z : C.carrier} {D₂ D₃ D₄ Y₀ : D.carrier} {b b' : B.carrier}
    (f₁ : C₁ ⟶ C₂ ⊙ᵣ b') (f₂ : C₂ ⟶ Z ⊙ᵣ b) (g₁ : b' ⊙ₗ Y₀ ⟶ D₂) (g₂ : b ⊙ₗ D₂ ⟶ D₄)
    (f₁' : C₁ ⟶ C₃ ⊙ᵣ b) (f₂' : C₃ ⟶ Z ⊙ᵣ b') (g₁' : b ⊙ₗ Y₀ ⟶ D₃) (g₂' : b' ⊙ₗ D₃ ⟶ D₄)
    (s : (Z ⊙ᵣ b) ⊙ᵣ b' ⟶ (Z ⊙ᵣ b') ⊙ᵣ b) (t : b ⊙ₗ b' ⊙ₗ Y₀ ⟶ b' ⊙ₗ b ⊙ₗ Y₀)
    (hs : (U.toFunctor.map s).app Y₀ ≫ (U.balance (Z ⊙ᵣ b') b Y₀).hom ≫
        (U.balance Z b' (b ⊙ₗ Y₀)).hom =
      (U.balance (Z ⊙ᵣ b) b' Y₀).hom ≫ (U.balance Z b (b' ⊙ₗ Y₀)).hom ≫
        (U.toFunctor.obj Z).map t)
    (hC : (f₁ ≫ f₂ ⊵ᵣ b') ≫ s = f₁' ≫ f₂' ⊵ᵣ b) (hD : t ≫ b' ⊴ₗ g₁' ≫ g₂' = b ⊴ₗ g₁ ≫ g₂) :
    ((U.toFunctor.map f₁).app Y₀ ≫ (U.balance C₂ b' Y₀).hom ≫ (U.toFunctor.obj C₂).map g₁) ≫
        (U.toFunctor.map f₂).app D₂ ≫ (U.balance Z b D₂).hom ≫ (U.toFunctor.obj Z).map g₂ =
      ((U.toFunctor.map f₁').app Y₀ ≫ (U.balance C₃ b Y₀).hom ≫ (U.toFunctor.obj C₃).map g₁') ≫
        (U.toFunctor.map f₂').app D₃ ≫ (U.balance Z b' D₃).hom ≫
          (U.toFunctor.obj Z).map g₂' := by
  simp only [Category.assoc, NatTrans.naturality_assoc]
  rw [← reassoc_of% U.balance_naturality_left f₂, ← reassoc_of% U.balance_naturality_left f₂',
    reassoc_of% U.balance_naturality_right Z b g₁,
    reassoc_of% U.balance_naturality_right Z b' g₁']
  simp only [← Functor.map_comp, ← hD, ← NatTrans.comp_app_assoc, ← hC]
  rw [Functor.map_comp (U.toFunctor.obj Z) t, Functor.map_comp U.toFunctor _ s,
    NatTrans.comp_app_assoc, reassoc_of% hs]

/-- The balancings in the two slots of a tensor product commute. -/
theorem balance_comm (c m : C.carrier) (b b' : B.carrier) (d n : D.carrier) :
    ((leftTensor U (c ⊙ᵣ b, d)).balance m b' n).hom ≫
        ((rightTensor U (m, b' ⊙ₗ n)).balance c b d).hom =
      ((rightTensor U (m ⊙ᵣ b', n)).balance c b d).hom ≫
        ((leftTensor U (c, b ⊙ₗ d)).balance m b' n).hom := by
  let X := C.central.right.obj b
  let X' := C.central.right.obj b'
  let Y := D.central.left.obj b
  let Y' := D.central.left.obj b'
  let f₁ : (c ⊗ X.1) ⊗ (m ⊗ X'.1) ⟶ ((c ⊗ X.1) ⊗ m) ⊗ X'.1 := (α_ (c ⊗ X.1) m X'.1).inv
  let f₂ : (c ⊗ X.1) ⊗ m ⟶ (c ⊗ m) ⊗ X.1 :=
    (α_ c X.1 m).hom ≫ c ◁ (X.2.β m).hom ≫ (α_ c m X.1).inv
  let g₁ : Y'.1 ⊗ (d ⊗ n) ⟶ d ⊗ (Y'.1 ⊗ n) :=
    (α_ Y'.1 d n).inv ≫ (Y'.2.β d).hom ▷ n ≫ (α_ d Y'.1 n).hom
  let g₂ : Y.1 ⊗ (d ⊗ (Y'.1 ⊗ n)) ⟶ (Y.1 ⊗ d) ⊗ (Y'.1 ⊗ n) := (α_ Y.1 d (Y'.1 ⊗ n)).inv
  let f₁' : (c ⊗ X.1) ⊗ (m ⊗ X'.1) ⟶ (c ⊗ (m ⊗ X'.1)) ⊗ X.1 :=
    (α_ c X.1 _).hom ≫ c ◁ (X.2.β (m ⊗ X'.1)).hom ≫ (α_ c (m ⊗ X'.1) X.1).inv
  let f₂' : c ⊗ (m ⊗ X'.1) ⟶ (c ⊗ m) ⊗ X'.1 := (α_ c m X'.1).inv
  let g₁' : Y.1 ⊗ (d ⊗ n) ⟶ (Y.1 ⊗ d) ⊗ n := (α_ Y.1 d n).inv
  let g₂' : Y'.1 ⊗ ((Y.1 ⊗ d) ⊗ n) ⟶ (Y.1 ⊗ d) ⊗ (Y'.1 ⊗ n) :=
    (α_ Y'.1 (Y.1 ⊗ d) n).inv ≫ (Y'.2.β (Y.1 ⊗ d)).hom ▷ n ≫ (α_ (Y.1 ⊗ d) Y'.1 n).hom
  have e₁ : ((leftTensor U (c ⊙ᵣ b, d)).balance m b' n).hom = (U.toFunctor.map f₁).app _ ≫
      (U.balance _ b' _).hom ≫ (U.toFunctor.obj _).map g₁ := by
    change (U.toFunctor.map _).app _ ≫ (U.balance _ b' _).hom ≫ (U.toFunctor.obj _).map _ = _
    congr 3
  have e₂ : ((rightTensor U (m, b' ⊙ₗ n)).balance c b d).hom = (U.toFunctor.map f₂).app _ ≫
      (U.balance _ b _).hom ≫ (U.toFunctor.obj _).map g₂ := by
    change (U.toFunctor.map _).app _ ≫ (U.balance _ b _).hom ≫ (U.toFunctor.obj _).map _ = _
    refine congrArg (fun t ↦ (U.toFunctor.map t).app _ ≫ _) ?_
    exact Category.assoc _ _ _
  have e₁' : ((rightTensor U (m ⊙ᵣ b', n)).balance c b d).hom = (U.toFunctor.map f₁').app _ ≫
      (U.balance _ b _).hom ≫ (U.toFunctor.obj _).map g₁' := by
    change (U.toFunctor.map _).app _ ≫ (U.balance _ b _).hom ≫ (U.toFunctor.obj _).map _ = _
    refine congrArg (fun t ↦ (U.toFunctor.map t).app _ ≫ _) ?_
    exact Category.assoc _ _ _
  have e₂' : ((leftTensor U (c, b ⊙ₗ d)).balance m b' n).hom = (U.toFunctor.map f₂').app _ ≫
      (U.balance _ b' _).hom ≫ (U.toFunctor.obj _).map g₂' := by
    change (U.toFunctor.map _).app _ ≫ (U.balance _ b' _).hom ≫ (U.toFunctor.obj _).map _ = _
    rfl
  have hs := U.balance_swap (c ⊗ m) (β_ b' b).inv (d ⊗ n)
  have hC : (f₁ ≫ f₂ ⊵ᵣ b') ≫ ((αᵣ (c ⊗ m) b b').inv ≫ (c ⊗ m) ⊴ᵣ (β_ b' b).inv ≫
      (αᵣ (c ⊗ m) b' b).hom) = f₁' ≫ f₂' ⊵ᵣ b := by
    refine Eq.trans ?_ (swap_left X.2 c m (X' := X'.1))
    refine congrArg (_ ≫ ·) ?_
    exact (whiskerLeft_comp_mid _ _ _ _ _ _).trans
      (congrArg (fun t ↦ (α_ (c ⊗ m) X.1 X'.1).hom ≫ (c ⊗ m) ◁ t ≫ (α_ (c ⊗ m) X'.1 X.1).inv)
        (rightFunctor_braiding b b'))
  have hD : ((αₗ b b' (d ⊗ n)).inv ≫ (β_ b' b).inv ⊵ₗ (d ⊗ n) ≫ (αₗ b' b (d ⊗ n)).hom) ≫
      b' ⊴ₗ g₁' ≫ g₂' = b ⊴ₗ g₁ ≫ g₂ := by
    refine Eq.trans ?_ (swap_right Y'.2 d n (Y := Y.1))
    refine congrArg (· ≫ _) ?_
    exact (whiskerRight_comp_mid _ _ _ _ _ _).trans
      (congrArg (fun t ↦ (α_ Y.1 Y'.1 (d ⊗ n)).inv ≫ t ▷ (d ⊗ n) ≫ (α_ Y'.1 Y.1 (d ⊗ n)).hom)
        (leftFunctor_braiding b b'))
  rw [e₁, e₂, e₁', e₂']
  exact balance_comm_aux U f₁ f₂ g₁ g₂ f₁' f₂' g₁' g₂' _ _ hs hC hD

end AlgebraComposite

end Canon
