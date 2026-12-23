import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Monoidal
import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Respects
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Bifunctor

/-!
# The componentwise associators respect the balancings

The pure tensors with their balancings are a base for extending tensor products to a balanced
product of two central algebras, and the associativity and unit comparisons of the componentwise
tensor product respect the balancings in each variable: this is the monoidality of the
half-braidings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ u₁

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {X : C} (h : HalfBraiding X)

/-- A central object between two objects, moved past the second. -/
def crossBack (c y : C) : (c ⊗ X) ⊗ y ⟶ (c ⊗ y) ⊗ X :=
  (α_ c X y).hom ≫ c ◁ (h.β y).hom ≫ (α_ c y X).inv

/-- A central object before two objects, moved past the first. -/
def crossOver (x d : C) : X ⊗ (x ⊗ d) ⟶ x ⊗ (X ⊗ d) :=
  (α_ X x d).inv ≫ (h.β x).hom ▷ d ≫ (α_ x X d).hom

/-- Crossing past two objects in turn is crossing past their product. -/
theorem crossBack_tensor_right (c y z : C) :
    crossBack h c y ▷ z ≫ crossBack h (c ⊗ y) z ≫ (α_ c y z).hom ▷ X =
      (α_ (c ⊗ X) y z).hom ≫ crossBack h c (y ⊗ z) := by
  simp only [crossBack, h.monoidal]
  monoidal

/-- Crossing behind an object commutes with tensoring on the left. -/
theorem crossBack_tensor_left (x c z : C) :
    (α_ x c X).inv ▷ z ≫ crossBack h (x ⊗ c) z ≫ (α_ x c z).hom ▷ X =
      (α_ x (c ⊗ X) z).hom ≫ x ◁ crossBack h c z ≫ (α_ x (c ⊗ z) X).inv := by
  simp only [crossBack]
  monoidal

/-- Crossing over an object commutes with tensoring on the right. -/
theorem crossOver_tensor_right (x d z : C) :
    (α_ X (x ⊗ d) z).inv ≫ crossOver h x d ▷ z ≫ (α_ x (X ⊗ d) z).hom =
      X ◁ (α_ x d z).hom ≫ crossOver h x (d ⊗ z) ≫ x ◁ (α_ X d z).inv := by
  simp only [crossOver]
  monoidal

/-- Crossing over two objects in turn is crossing over their product. -/
theorem crossOver_tensor_left (x y d : C) :
    crossOver h (x ⊗ y) d ≫ (α_ x y (X ⊗ d)).hom =
      X ◁ (α_ x y d).hom ≫ crossOver h x (y ⊗ d) ≫ x ◁ crossOver h y d := by
  simp only [crossOver, h.monoidal]
  monoidal

/-- Crossing behind an object past the unit is the unitor. -/
theorem crossBack_unit (c : C) : crossBack h c (𝟙_ C) ≫ (ρ_ c).hom ▷ X = (ρ_ (c ⊗ X)).hom := by
  simp only [crossBack, DrinfeldCenter.halfBraiding_unit]
  monoidal

/-- Crossing over the unit is the unitor. -/
theorem crossOver_unit (d : C) : crossOver h (𝟙_ C) d ≫ (λ_ (X ⊗ d)).hom = X ◁ (λ_ d).hom := by
  simp only [crossOver, DrinfeldCenter.halfBraiding_unit]
  monoidal

end

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace AlgebraComposite

attribute [local instance] rightAction leftAction tensorLeftLinearC tensorRightLinearC
  tensorLeftLinearD tensorRightLinearD

variable {C : CentralAlgebra A B} {D : CentralAlgebra B E}
  {P : PresentableLinearCategory.{w, v, u} k}
  {U : BalancedFunctor k B.carrier C.carrier D.carrier P.carrier}
  (hU : U.IsBalancedDeligneKellyProduct)

local instance : IsLocallyPresentable.{v} P.carrier := P.isLocallyPresentable

variable (U) in
/-- The balancings, as morphisms between pure tensors. -/
inductive IsBalancing : ∀ ⦃x y : C.carrier × D.carrier⦄,
    ((pureTensor U).obj x ⟶ (pureTensor U).obj y) → Prop
  /-- Every balancing is one. -/
  | mk (c : C.carrier) (b : B.carrier) (d : D.carrier) :
      @IsBalancing (c ⊙ᵣ b, d) (c, b ⊙ₗ d) (U.balance c b d).hom

include hU in
/-- Pure tensors and balancings form a base for extending tensor products to the product. -/
theorem isTensorBase :
    IsTensorBase (fun G : P.carrier ⥤ P.carrier ↦ IsCocontinuousLinear k G) (pureTensor U)
      (IsBalancing U) where
  natTrans_ext {_ _} hG hG' {_ _} h := hU.natTrans_ext hG hG' fun m n ↦ h (m, n)
  exists_natIso {G G'} hG hG' θ hθ := by
    obtain ⟨η, hη⟩ := hU.exists_natIso hG hG' (fun m n ↦ θ.hom.app (m, n))
      (fun {m m'} f n ↦ by
        simpa using θ.hom.naturality (Prod.mkHom f (𝟙 n) : (m, n) ⟶ (m', n)))
      (fun m {n n'} g ↦ by
        simpa using θ.hom.naturality (Prod.mkHom (𝟙 m) g : (m, n) ⟶ (m, n')))
      (fun m b n ↦ hθ _ (.mk m b n)) (fun m n ↦ (θ.app (m, n)).isIso_hom)
    exact ⟨η, fun x ↦ hη x.1 x.2⟩
  comp hF hG := hF.comp hG
  id := ⟨inferInstance, inferInstance, inferInstance⟩

/-- The componentwise tensor product, extended to the product. -/
noncomputable def tensorExtension :
    TensorExtension (fun G : P.carrier ⥤ P.carrier ↦ IsCocontinuousLinear k G) (pureTensor U) where
  T := tensorBifunctor hU
  adm := isCocontinuousLinear_tensorBifunctor hU
  adm_flip := isCocontinuousLinear_tensorBifunctor_flip hU
  e := tensorIso₂ hU
  e_left f y := tensorIso₂_natural_left hU f y
  e_right x _ _ g := tensorIso₂_natural_right hU x g

variable (U) in
/-- A balancing with a morphism before and one after it, between pure tensors. -/
noncomputable abbrev balancingWith {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} (b : B.carrier)
    (f : c₀ ⟶ Z ⊙ᵣ b)
    (g : b ⊙ₗ d₀ ⟶ d₁) : (pureTensor U).obj (c₀, d₀) ⟶ (pureTensor U).obj (Z, d₁) :=
  (U.toFunctor.map f).app d₀ ≫ (U.balance Z b d₀).hom ≫ (U.toFunctor.obj Z).map g

variable (U) in
/-- The balancing of a translate from the right is the crossing balancing. -/
theorem rightTensor_balance (c : C.carrier) (b : B.carrier) (d : D.carrier)
    (y : C.carrier × D.carrier) :
    ((rightTensor U y).balance c b d).hom =
      balancingWith U b (crossBack (C.central.right.obj b).2 c y.1)
        (α_ (D.central.left.obj b).1 d y.2).inv := by
  change (U.toFunctor.map _).app _ ≫ (U.balance _ b _).hom ≫ (U.toFunctor.obj _).map _ = _
  refine congrArg (fun t ↦ (U.toFunctor.map t).app _ ≫ _) ?_
  exact Category.assoc _ _ _

variable (U) in
/-- The balancing of a translate from the left is the crossing balancing. -/
theorem leftTensor_balance (x : C.carrier × D.carrier) (m : C.carrier) (b : B.carrier)
    (n : D.carrier) :
    ((leftTensor U x).balance m b n).hom =
      balancingWith U b (α_ x.1 m (C.central.right.obj b).1).inv
        (crossOver (D.central.left.obj b).2 x.2 n) := by
  change (U.toFunctor.map _).app _ ≫ (U.balance _ b _).hom ≫ (U.toFunctor.obj _).map _ = _
  congr 3

/-- Morphisms of pairs around a balancing are absorbed by it. -/
theorem map_balancingWith_map {x₀ : C.carrier × D.carrier} {c₀ Z : C.carrier} {d₀ d₁ : D.carrier}
    {x₁ : C.carrier × D.carrier} (b : B.carrier) (f : c₀ ⟶ Z ⊙ᵣ b) (g : b ⊙ₗ d₀ ⟶ d₁)
    (h : x₀ ⟶ (c₀, d₀)) (h' : (Z, d₁) ⟶ x₁) :
    (pureTensor U).map h ≫ balancingWith U b f g ≫ (pureTensor U).map h' =
      balancingWith U b (h.1 ≫ f ≫ h'.1 ⊵ᵣ b) (b ⊴ₗ h.2 ≫ g ≫ h'.2) := by
  change ((U.toFunctor.map h.1).app _ ≫ (U.toFunctor.obj _).map h.2) ≫
      ((U.toFunctor.map f).app _ ≫ _ ≫ (U.toFunctor.obj _).map g) ≫
        (U.toFunctor.map h'.1).app _ ≫ (U.toFunctor.obj _).map h'.2 = _
  simp only [balancingWith, Category.assoc, NatTrans.naturality_assoc]
  rw [← reassoc_of% U.balance_naturality_left h'.1,
    NatTrans.naturality_assoc, reassoc_of% U.balance_naturality_right x₁.1 b h.2]
  simp

/-- The bifunctor on a balancing with morphisms around it, on the left of a pure tensor. -/
theorem tensor_balancingWith_left {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} (b : B.carrier)
    (f : c₀ ⟶ Z ⊙ᵣ b) (g : b ⊙ₗ d₀ ⟶ d₁) (z : C.carrier × D.carrier) :
    ((tensorBifunctor hU).map (balancingWith U b f g)).app ((pureTensor U).obj z) ≫
        (tensorIso₂ hU (Z, d₁) z).hom =
      (tensorIso₂ hU (c₀, d₀) z).hom ≫ balancingWith U b
        (f ▷ z.1 ≫ crossBack (C.central.right.obj b).2 Z z.1)
        ((α_ (D.central.left.obj b).1 d₀ z.2).inv ≫ g ▷ z.2) := by
  have e : balancingWith U b f g =
      (pureTensor U).map (Prod.mkHom f (𝟙 d₀) : (c₀, d₀) ⟶ (Z ⊙ᵣ b, d₀)) ≫ (U.balance Z b d₀).hom ≫
        (pureTensor U).map (Prod.mkHom (𝟙 Z) g : (Z, b ⊙ₗ d₀) ⟶ (Z, d₁)) := by
    simp [balancingWith]
  rw [e, Functor.map_comp, Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app]
  erw [Category.assoc, Category.assoc]
  rw [tensorIso₂_natural_left, tensorIso₂_balance_left_assoc]
  erw [Category.assoc, tensorIso₂_natural_left_assoc]
  rw [rightTensor_balance]
  refine congrArg (_ ≫ ·) ((map_balancingWith_map b _ _ _ _).trans ?_)
  congr 1 <;> simp; erw [Category.comp_id]

/-- The bifunctor on a balancing with morphisms around it, on the right of a pure tensor. -/
theorem tensor_balancingWith_right {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} (b : B.carrier)
    (f : c₀ ⟶ Z ⊙ᵣ b) (g : b ⊙ₗ d₀ ⟶ d₁) (x : C.carrier × D.carrier) :
    ((tensorBifunctor hU).obj ((pureTensor U).obj x)).map (balancingWith U b f g) ≫
        (tensorIso₂ hU x (Z, d₁)).hom =
      (tensorIso₂ hU x (c₀, d₀)).hom ≫ balancingWith U b
        (x.1 ◁ f ≫ (α_ x.1 Z (C.central.right.obj b).1).inv)
        (crossOver (D.central.left.obj b).2 x.2 d₀ ≫ x.2 ◁ g) := by
  have e : balancingWith U b f g =
      (pureTensor U).map (Prod.mkHom f (𝟙 d₀) : (c₀, d₀) ⟶ (Z ⊙ᵣ b, d₀)) ≫ (U.balance Z b d₀).hom ≫
        (pureTensor U).map (Prod.mkHom (𝟙 Z) g : (Z, b ⊙ₗ d₀) ⟶ (Z, d₁)) := by
    simp [balancingWith]
  rw [e, Functor.map_comp, Functor.map_comp]
  erw [Category.assoc, Category.assoc]
  rw [tensorIso₂_natural_right, tensorIso₂_balance_right_assoc]
  erw [Category.assoc, tensorIso₂_natural_right_assoc]
  rw [leftTensor_balance]
  refine congrArg (_ ≫ ·) ((map_balancingWith_map b _ _ _ _).trans ?_)
  congr 1 <;> simp <;> first | rfl | erw [Category.comp_id]

/-- Equal ingredients give equal balancings with morphisms around them. -/
theorem balancingWith_congr {c₀ Z : C.carrier} {d₀ d₁ : D.carrier} {b : B.carrier}
    {f f' : c₀ ⟶ Z ⊙ᵣ b} {g g' : b ⊙ₗ d₀ ⟶ d₁} (hf : f = f') (hg : g = g') :
    balancingWith U b f g = balancingWith U b f' g' := by
  rw [hf, hg]

/-- A square of balancings with morphisms around them commutes when its components do. -/
theorem balancingWith_square {c₀ Z c₀' Z' : C.carrier} {d₀ d₁ d₀' d₁' : D.carrier} {b : B.carrier}
    {f : c₀ ⟶ Z ⊙ᵣ b} {g : b ⊙ₗ d₀ ⟶ d₁} {f' : c₀' ⟶ Z' ⊙ᵣ b} {g' : b ⊙ₗ d₀' ⟶ d₁'}
    (h₁ : Z ⟶ Z') (h₂ : d₁ ⟶ d₁') (l₁ : c₀ ⟶ c₀') (l₂ : d₀ ⟶ d₀')
    (e₁ : f ≫ h₁ ⊵ᵣ b = l₁ ≫ f') (e₂ : g ≫ h₂ = b ⊴ₗ l₂ ≫ g') :
    balancingWith U b f g ≫ (pureTensor U).map (Prod.mkHom h₁ h₂ : (Z, d₁) ⟶ (Z', d₁')) =
      (pureTensor U).map (Prod.mkHom l₁ l₂ : (c₀, d₀) ⟶ (c₀', d₀')) ≫
        balancingWith U b f' g' := by
  have h := map_balancingWith_map (U := U) b f g (𝟙 (c₀, d₀))
    (Prod.mkHom h₁ h₂ : (Z, d₁) ⟶ (Z', d₁'))
  have h' := map_balancingWith_map (U := U) b f' g'
    (Prod.mkHom l₁ l₂ : (c₀, d₀) ⟶ (c₀', d₀')) (𝟙 (Z', d₁'))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h'
  exact h.trans (Eq.trans (balancingWith_congr (by simpa using e₁) (by simpa using e₂)) h'.symm)

variable (U) in
/-- A balancing is a balancing with identities around it. -/
theorem balance_eq_balancingWith (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    (U.balance c b d).hom = balancingWith U b (𝟙 (c ⊙ᵣ b)) (𝟙 (b ⊙ₗ d)) := by
  simp [balancingWith]

/-- The associativity comparison respects a balancing in the first variable. -/
theorem respects_left (c : C.carrier) (b : B.carrier) (d : D.carrier)
    (y z : C.carrier × D.carrier) :
    ((tensorBifunctor hU).map (((tensorBifunctor hU).map (U.balance c b d).hom).app
          ((pureTensor U).obj y))).app ((pureTensor U).obj z) ≫
        ((tensorExtension hU).baseAssoc (c, b ⊙ₗ d) y z).hom =
      ((tensorExtension hU).baseAssoc (c ⊙ᵣ b, d) y z).hom ≫
        ((tensorBifunctor hU).map (U.balance c b d).hom).app
          (((tensorBifunctor hU).obj ((pureTensor U).obj y)).obj ((pureTensor U).obj z)) := by
  refine (tensorExtension hU).baseAssoc_left_of_eq
    (x := (c ⊙ᵣ b, d)) (x' := (c, b ⊙ₗ d)) (y := y) (z := z)
    ((tensorIso₂_balance_left hU c b d y).trans (congrArg (_ ≫ ·) (rightTensor_balance U c b d y)))
    (tensor_balancingWith_left hU b _ _ z)
    ((tensorIso₂_balance_left hU c b d _).trans
      (congrArg (_ ≫ ·) (rightTensor_balance U c b d _)))
    ?_
  refine balancingWith_square (U := U) (α_ _ _ _).hom (α_ _ _ _).hom (α_ _ _ _).hom (α_ _ _ _).hom
    ?_ ?_
  · exact (Category.assoc _ _ _).trans
      (crossBack_tensor_right (C.central.right.obj b).2 c y.1 z.1)
  · change ((α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ z.2) ≫ (α_ _ _ _).hom =
      (D.central.left.obj b).1 ◁ (α_ d y.2 z.2).hom ≫ (α_ _ _ _).inv
    monoidal

/-- The associativity comparison respects a balancing in the second variable. -/
theorem respects_middle (x : C.carrier × D.carrier) (c : C.carrier) (b : B.carrier)
    (d : D.carrier) (z : C.carrier × D.carrier) :
    ((tensorBifunctor hU).map (((tensorBifunctor hU).obj ((pureTensor U).obj x)).map
          (U.balance c b d).hom)).app ((pureTensor U).obj z) ≫
        ((tensorExtension hU).baseAssoc x (c, b ⊙ₗ d) z).hom =
      ((tensorExtension hU).baseAssoc x (c ⊙ᵣ b, d) z).hom ≫
        ((tensorBifunctor hU).obj ((pureTensor U).obj x)).map
          (((tensorBifunctor hU).map (U.balance c b d).hom).app ((pureTensor U).obj z)) := by
  refine (tensorExtension hU).baseAssoc_middle_of_eq
    (x := x) (y := (c ⊙ᵣ b, d)) (y' := (c, b ⊙ₗ d)) (z := z)
    ((tensorIso₂_balance_right hU x c b d).trans
      (congrArg (_ ≫ ·) (leftTensor_balance U x c b d)))
    (tensor_balancingWith_left hU b _ _ z)
    ((tensorIso₂_balance_left hU c b d z).trans
      (congrArg (_ ≫ ·) (rightTensor_balance U c b d z)))
    (tensor_balancingWith_right hU b _ _ x) ?_
  refine balancingWith_square (U := U) (α_ _ _ _).hom (α_ _ _ _).hom (α_ _ _ _).hom (α_ _ _ _).hom
    ?_ ?_
  · exact (Category.assoc _ _ _).trans
      (crossBack_tensor_left (C.central.right.obj b).2 x.1 c z.1)
  · exact (Category.assoc _ _ _).trans
      (crossOver_tensor_right (D.central.left.obj b).2 x.2 d z.2)

/-- The associativity comparison respects a balancing in the third variable. -/
theorem respects_right (x y : C.carrier × D.carrier) (c : C.carrier) (b : B.carrier)
    (d : D.carrier) :
    ((tensorBifunctor hU).obj (((tensorBifunctor hU).obj ((pureTensor U).obj x)).obj
          ((pureTensor U).obj y))).map (U.balance c b d).hom ≫
        ((tensorExtension hU).baseAssoc x y (c, b ⊙ₗ d)).hom =
      ((tensorExtension hU).baseAssoc x y (c ⊙ᵣ b, d)).hom ≫
        ((tensorBifunctor hU).obj ((pureTensor U).obj x)).map
          (((tensorBifunctor hU).obj ((pureTensor U).obj y)).map (U.balance c b d).hom) := by
  refine (tensorExtension hU).baseAssoc_right_of_eq
    (x := x) (y := y) (z := (c ⊙ᵣ b, d)) (z' := (c, b ⊙ₗ d))
    ((tensorIso₂_balance_right hU (x ⊗ y) c b d).trans
      (congrArg (_ ≫ ·) (leftTensor_balance U (x ⊗ y) c b d)))
    ((tensorIso₂_balance_right hU y c b d).trans
      (congrArg (_ ≫ ·) (leftTensor_balance U y c b d)))
    (tensor_balancingWith_right hU b _ _ x) ?_
  refine balancingWith_square (U := U) (α_ _ _ _).hom (α_ _ _ _).hom (α_ _ _ _).hom (α_ _ _ _).hom
    ?_ ?_
  · change (α_ _ _ _).inv ≫ (α_ x.1 y.1 c).hom ▷ (C.central.right.obj b).1 =
      (α_ _ _ _).hom ≫ x.1 ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv
    monoidal
  · exact crossOver_tensor_left (D.central.left.obj b).2 x.2 y.2 d

/-- The left unit comparison respects a balancing. -/
theorem respects_leftUnit (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    ((tensorBifunctor hU).obj ((pureTensor U).obj (𝟙_ _))).map (U.balance c b d).hom ≫
        (tensorIso₂ hU (𝟙_ _) (c, b ⊙ₗ d)).hom ≫ (pureTensor U).map (λ_ _).hom =
      ((tensorIso₂ hU (𝟙_ _) (c ⊙ᵣ b, d)).hom ≫ (pureTensor U).map (λ_ _).hom) ≫
        (U.balance c b d).hom := by
  rw [tensorIso₂_balance_right_assoc, leftTensor_balance, Category.assoc,
    balance_eq_balancingWith U c b d]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (balancingWith_square (U := U) (λ_ _).hom (λ_ _).hom (λ_ _).hom (λ_ _).hom ?_ ?_)
  · refine Eq.trans ?_ (Category.comp_id _).symm
    change (α_ _ _ _).inv ≫ (λ_ c).hom ▷ (C.central.right.obj b).1 = (λ_ _).hom
    monoidal
  · exact (crossOver_unit (D.central.left.obj b).2 d).trans (Category.comp_id _).symm

/-- The right unit comparison respects a balancing. -/
theorem respects_rightUnit (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    ((tensorBifunctor hU).map (U.balance c b d).hom).app ((pureTensor U).obj (𝟙_ _)) ≫
        (tensorIso₂ hU (c, b ⊙ₗ d) (𝟙_ _)).hom ≫ (pureTensor U).map (ρ_ _).hom =
      ((tensorIso₂ hU (c ⊙ᵣ b, d) (𝟙_ _)).hom ≫ (pureTensor U).map (ρ_ _).hom) ≫
        (U.balance c b d).hom := by
  rw [tensorIso₂_balance_left_assoc, rightTensor_balance, Category.assoc,
    balance_eq_balancingWith U c b d]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (balancingWith_square (U := U) (ρ_ _).hom (ρ_ _).hom (ρ_ _).hom (ρ_ _).hom ?_ ?_)
  · exact (crossBack_unit (C.central.right.obj b).2 c).trans (Category.comp_id _).symm
  · refine Eq.trans ?_ (Category.comp_id _).symm
    change (α_ _ _ _).inv ≫ (ρ_ _).hom = (D.central.left.obj b).1 ◁ (ρ_ d).hom
    monoidal

/-- The componentwise comparisons respect the balancings. -/
theorem respects : (tensorExtension hU).Respects (IsBalancing U) where
  assoc_left _ _ _ hw y z := by
    cases hw with
    | mk c b d => exact respects_left hU c b d y z
  assoc_middle x _ _ _ hw z := by
    cases hw with
    | mk c b d => exact respects_middle hU x c b d z
  assoc_right x y _ _ _ hw := by
    cases hw with
    | mk c b d => exact respects_right hU x y c b d
  leftUnit _ _ _ hw := by
    cases hw with
    | mk c b d => exact respects_leftUnit hU c b d
  rightUnit _ _ _ hw := by
    cases hw with
    | mk c b d => exact respects_rightUnit hU c b d

end AlgebraComposite

end Canon
