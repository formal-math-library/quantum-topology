/-
A functor of two variables on a category and a family of isomorphisms that make a functor
from a monoidal category multiplicative: coherence on the image of that functor.
-/
import Canon.Lemmas.TensorCat.CenterOfBraided
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Transporting a tensor product along a functor

Let `T : P × P → P` be a functor of two variables, `U : W ⥤ P` a functor from a monoidal
category and `e : T (U X, U Y) ≅ U (X ⊗ Y)` a natural family.

* `CategoryTheory.Transport.pentagon`, `triangle`: an associativity and unit isomorphisms of
  `T` that agree with those of `W` on the image of `U` satisfy the pentagon and the triangle
  on the image.

For `W = C × D` and a family `β : U (c ⊗ x, d) ⟶ U (c, y ⊗ d)` at central objects `x` of `C`
and `y` of `D` that is natural and compatible with `e` through the half-braidings, the
composites `U (f, 𝟙) ≫ β ≫ U (𝟙, g)` (`Transport.word`) are closed under composition with
morphisms of `C × D` and under `T`. The associativity and unit isomorphisms commute with
`β` in each variable (`Transport.assoc_word₁`, `assoc_word₂`, `assoc_word₃`,
`leftUnit_word`, `rightUnit_word`).
-/

namespace CategoryTheory.Transport

open MonoidalCategory

open scoped CategoryTheory.Prod

section Squares

variable {P : Type*} [Category P]

/-- Two squares, the second one with invertible sides, give the square of the composite. -/
theorem square_comp_inv {a a' b b' m m' : P} {H₁ : a ⟶ a'} {H₂ : b ⟶ b'} {K : m ⟶ m'}
    {L : a ⟶ m} {L' : a' ⟶ m'} {R : b ≅ m} {R' : b' ≅ m'} (hL : H₁ ≫ L' = L ≫ K)
    (hR : H₂ ≫ R'.hom = R.hom ≫ K) :
    H₁ ≫ L' ≫ R'.inv = (L ≫ R.inv) ≫ H₂ := by
  rw [reassoc_of% hL, Category.assoc]
  congr 1
  rw [← cancel_epi R.hom, Iso.hom_inv_id_assoc, ← reassoc_of% hR, R'.hom_inv_id,
    Category.comp_id]

/-- Three squares side by side. -/
theorem square₃ {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : P} {h₀ : x₀ ⟶ y₀} {h₁ : x₁ ⟶ y₁} {h₂ : x₂ ⟶ y₂}
    {h₃ : x₃ ⟶ y₃} {p₁ : x₀ ⟶ x₁} {p₂ : x₁ ⟶ x₂} {p₃ : x₂ ⟶ x₃} {q₁ : y₀ ⟶ y₁}
    {q₂ : y₁ ⟶ y₂} {q₃ : y₂ ⟶ y₃} (e₁ : h₀ ≫ q₁ = p₁ ≫ h₁) (e₂ : h₁ ≫ q₂ = p₂ ≫ h₂)
    (e₃ : h₂ ≫ q₃ = p₃ ≫ h₃) : h₀ ≫ q₁ ≫ q₂ ≫ q₃ = (p₁ ≫ p₂ ≫ p₃) ≫ h₃ := by
  rw [reassoc_of% e₁, reassoc_of% e₂, e₃]
  simp only [Category.assoc]

/-- Two squares side by side. -/
theorem square₂ {x₀ x₁ x₂ y₀ y₁ y₂ : P} {h₀ : x₀ ⟶ y₀} {h₁ : x₁ ⟶ y₁} {h₂ : x₂ ⟶ y₂}
    {p₁ : x₀ ⟶ x₁} {p₂ : x₁ ⟶ x₂} {q₁ : y₀ ⟶ y₁} {q₂ : y₁ ⟶ y₂}
    (e₁ : h₀ ≫ q₁ = p₁ ≫ h₁) (e₂ : h₁ ≫ q₂ = p₂ ≫ h₂) :
    h₀ ≫ q₁ ≫ q₂ = (p₁ ≫ p₂) ≫ h₂ := by
  rw [reassoc_of% e₁, e₂, Category.assoc]

end Squares

section Bifunctor

variable {P : Type*} [Category P] (T : P ⥤ P ⥤ P)
  (φ : bifunctorComp₁₂ T T ≅ bifunctorComp₂₃ T T)

/-- The component of an associativity isomorphism at three objects. -/
abbrev assocApp (x y z : P) :
    (T.obj ((T.obj x).obj y)).obj z ≅ (T.obj x).obj ((T.obj y).obj z) :=
  ((φ.app x).app y).app z

variable {T}

/-- An associativity isomorphism is natural in the first variable. -/
@[reassoc]
theorem assocApp_naturality₁ {x x' : P} (f : x ⟶ x') (y z : P) :
    (T.map ((T.map f).app y)).app z ≫ (assocApp T φ x' y z).hom =
      (assocApp T φ x y z).hom ≫ (T.map f).app ((T.obj y).obj z) :=
  congrArg (fun t : (bifunctorComp₁₂ T T).obj x ⟶ (bifunctorComp₂₃ T T).obj x' =>
    (t.app y).app z) (φ.hom.naturality f)

/-- An associativity isomorphism is natural in the second variable. -/
@[reassoc]
theorem assocApp_naturality₂ (x : P) {y y' : P} (g : y ⟶ y') (z : P) :
    (T.map ((T.obj x).map g)).app z ≫ (assocApp T φ x y' z).hom =
      (assocApp T φ x y z).hom ≫ (T.obj x).map ((T.map g).app z) :=
  congrArg (fun t => NatTrans.app t z) ((φ.hom.app x).naturality g)

/-- An associativity isomorphism is natural in the third variable. -/
@[reassoc]
theorem assocApp_naturality₃ (x y : P) {z z' : P} (h : z ⟶ z') :
    (T.obj ((T.obj x).obj y)).map h ≫ (assocApp T φ x y z').hom =
      (assocApp T φ x y z).hom ≫ (T.obj x).map ((T.obj y).map h) :=
  ((φ.hom.app x).app y).naturality h

end Bifunctor

section Coherence

variable {W : Type*} [Category W] [MonoidalCategory W] {P : Type*} [Category P]
  (T : P ⥤ P ⥤ P) (U : W ⥤ P)
  (e : ∀ X Y, (T.obj (U.obj X)).obj (U.obj Y) ≅ U.obj (X ⊗ Y))

/-- The way from a product of three objects of the image, bracketed to the left, to the image
of their product bracketed to the right. -/
def leftWay (X Y Z : W) :
    (T.obj ((T.obj (U.obj X)).obj (U.obj Y))).obj (U.obj Z) ⟶ U.obj (X ⊗ Y ⊗ Z) :=
  (T.map (e X Y).hom).app (U.obj Z) ≫ (e _ _).hom ≫ U.map (α_ X Y Z).hom

/-- The way from a product of three objects of the image, bracketed to the right, to the
image of their product. -/
def rightWay (X Y Z : W) :
    (T.obj (U.obj X)).obj ((T.obj (U.obj Y)).obj (U.obj Z)) ≅ U.obj (X ⊗ Y ⊗ Z) :=
  (T.obj _).mapIso (e Y Z) ≪≫ e _ _

/-- The associativity isomorphism on the image. -/
def assocIso (X Y Z : W) :
    (T.obj ((T.obj (U.obj X)).obj (U.obj Y))).obj (U.obj Z) ≅
      (T.obj (U.obj X)).obj ((T.obj (U.obj Y)).obj (U.obj Z)) :=
  (T.mapIso (e X Y)).app _ ≪≫ e _ _ ≪≫ U.mapIso (α_ X Y Z) ≪≫ (rightWay T U e X Y Z).symm

theorem assocIso_hom (X Y Z : W) :
    (assocIso T U e X Y Z).hom = leftWay T U e X Y Z ≫ (rightWay T U e X Y Z).inv := by
  simp [assocIso, leftWay]

variable (he : ∀ {X X' : W} (f : X ⟶ X') (Y : W),
    (T.map (U.map f)).app (U.obj Y) ≫ (e X' Y).hom = (e X Y).hom ≫ U.map (f ▷ Y))
  (he' : ∀ (X : W) {Y Y' : W} (g : Y ⟶ Y'),
    (T.obj (U.obj X)).map (U.map g) ≫ (e X Y').hom = (e X Y).hom ≫ U.map (X ◁ g))

include he he'

omit he' in
/-- The associativity isomorphism on the image is natural in the first variable. -/
theorem assocIso_naturality₁ {X X' : W} (f : X ⟶ X') (Y Z : W) :
    (T.map ((T.map (U.map f)).app (U.obj Y))).app (U.obj Z) ≫ (assocIso T U e X' Y Z).hom =
      (assocIso T U e X Y Z).hom ≫ (T.map (U.map f)).app ((T.obj (U.obj Y)).obj (U.obj Z)) := by
  rw [assocIso_hom, assocIso_hom]
  refine square_comp_inv (K := U.map (f ▷ (Y ⊗ Z))) (square₃ ?_ (he (f ▷ Y) Z) ?_)
    (square₂ ?_ (he f (Y ⊗ Z)))
  · simp only [← NatTrans.comp_app, ← Functor.map_comp, he]
  · simp only [← U.map_comp, associator_naturality_left]
  · exact ((T.map (U.map f)).naturality (e Y Z).hom).symm

/-- The associativity isomorphism on the image is natural in the second variable. -/
theorem assocIso_naturality₂ (X : W) {Y Y' : W} (g : Y ⟶ Y') (Z : W) :
    (T.map ((T.obj (U.obj X)).map (U.map g))).app (U.obj Z) ≫ (assocIso T U e X Y' Z).hom =
      (assocIso T U e X Y Z).hom ≫ (T.obj (U.obj X)).map ((T.map (U.map g)).app (U.obj Z)) := by
  rw [assocIso_hom, assocIso_hom]
  refine square_comp_inv (K := U.map (X ◁ g ▷ Z)) (square₃ ?_ (he (X ◁ g) Z) ?_)
    (square₂ ?_ (he' X (g ▷ Z)))
  · simp only [← NatTrans.comp_app, ← Functor.map_comp, he']
  · simp only [← U.map_comp, associator_naturality_middle]
  · exact ((T.obj _).map_comp _ _).symm.trans
      ((congrArg (T.obj _).map (he g Z)).trans ((T.obj _).map_comp _ _))

omit he in
/-- The associativity isomorphism on the image is natural in the third variable. -/
theorem assocIso_naturality₃ (X Y : W) {Z Z' : W} (h : Z ⟶ Z') :
    (T.obj ((T.obj (U.obj X)).obj (U.obj Y))).map (U.map h) ≫ (assocIso T U e X Y Z').hom =
      (assocIso T U e X Y Z).hom ≫ (T.obj (U.obj X)).map ((T.obj (U.obj Y)).map (U.map h)) := by
  rw [assocIso_hom, assocIso_hom]
  refine square_comp_inv (K := U.map (X ◁ Y ◁ h))
    (square₃ ((T.map (e X Y).hom).naturality (U.map h)) (he' (X ⊗ Y) h) ?_)
    (square₂ ?_ (he' X (Y ◁ h)))
  · simp only [← U.map_comp, associator_naturality_right]
  · exact ((T.obj _).map_comp _ _).symm.trans
      ((congrArg (T.obj _).map (he' Y h)).trans ((T.obj _).map_comp _ _))

variable (φ : bifunctorComp₁₂ T T ≅ bifunctorComp₂₃ T T)
  (hφ : ∀ X Y Z, (assocApp T φ (U.obj X) (U.obj Y) (U.obj Z)).hom =
    (assocIso T U e X Y Z).hom)

include hφ

omit he he' in
/-- The associativity isomorphism followed by the way to the image. -/
@[reassoc]
theorem assocApp_comp_rightWay (X Y Z : W) :
    (assocApp T φ (U.obj X) (U.obj Y) (U.obj Z)).hom ≫
        (T.obj (U.obj X)).map (e Y Z).hom ≫ (e X (Y ⊗ Z)).hom =
      (T.map (e X Y).hom).app (U.obj Z) ≫ (e (X ⊗ Y) Z).hom ≫ U.map (α_ X Y Z).hom := by
  rw [hφ]
  simp [assocIso, rightWay]

/-- An associativity isomorphism that agrees with that of `W` on the image satisfies the
pentagon there. -/
theorem pentagon (A B X Y : W) :
    (T.map (assocApp T φ (U.obj A) (U.obj B) (U.obj X)).hom).app (U.obj Y) ≫
        (assocApp T φ (U.obj A) ((T.obj (U.obj B)).obj (U.obj X)) (U.obj Y)).hom ≫
          (T.obj (U.obj A)).map (assocApp T φ (U.obj B) (U.obj X) (U.obj Y)).hom =
      (assocApp T φ ((T.obj (U.obj A)).obj (U.obj B)) (U.obj X) (U.obj Y)).hom ≫
        (assocApp T φ (U.obj A) (U.obj B) ((T.obj (U.obj X)).obj (U.obj Y))).hom := by
  let J := (T.obj (U.obj A)).map ((T.obj (U.obj B)).map (e X Y).hom) ≫
    (T.obj (U.obj A)).map (e B (X ⊗ Y)).hom ≫ (e A (B ⊗ X ⊗ Y)).hom
  let N := (T.map ((T.map (e A B).hom).app (U.obj X))).app (U.obj Y) ≫
    (T.map (e (A ⊗ B) X).hom).app (U.obj Y) ≫ (e ((A ⊗ B) ⊗ X) Y).hom
  rw [← cancel_mono J]
  trans N ≫ U.map ((α_ A B X).hom ▷ Y ≫ (α_ A (B ⊗ X) Y).hom ≫ A ◁ (α_ B X Y).hom)
  · have h₁ : (T.map (assocApp T φ (U.obj A) (U.obj B) (U.obj X)).hom).app (U.obj Y) ≫
        (T.map ((T.obj (U.obj A)).map (e B X).hom)).app (U.obj Y) ≫
          (T.map (e A (B ⊗ X)).hom).app (U.obj Y) =
        (T.map ((T.map (e A B).hom).app (U.obj X))).app (U.obj Y) ≫
          (T.map (e (A ⊗ B) X).hom).app (U.obj Y) ≫
            (T.map (U.map (α_ A B X).hom)).app (U.obj Y) := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp,
        assocApp_comp_rightWay T U e φ hφ]
    simp only [J, N, Category.assoc, U.map_comp]
    rw [← Functor.map_comp_assoc _ (T.obj (U.obj B) |>.map _), ← Functor.map_comp_assoc,
      assocApp_comp_rightWay T U e φ hφ, Functor.map_comp_assoc, Functor.map_comp_assoc,
      he' A (α_ B X Y).hom, ← assocApp_naturality₂_assoc φ (U.obj A) (e B X).hom (U.obj Y),
      assocApp_comp_rightWay_assoc T U e φ hφ, reassoc_of% h₁,
      reassoc_of% (he (α_ A B X).hom Y)]
  · simp only [J, N, Category.assoc]
    rw [← assocApp_naturality₃_assoc φ (U.obj A) (U.obj B) (e X Y).hom,
      assocApp_comp_rightWay T U e φ hφ, (T.map (e A B).hom).naturality_assoc,
      ← assocApp_naturality₁_assoc φ (e A B).hom (U.obj X) (U.obj Y),
      assocApp_comp_rightWay_assoc T U e φ hφ, ← U.map_comp, MonoidalCategory.pentagon]

variable (lam : ∀ q, (T.obj (U.obj (𝟙_ W))).obj q ≅ q)
  (rho : ∀ q, (T.obj q).obj (U.obj (𝟙_ W)) ≅ q)
  (hlam : ∀ X, (lam (U.obj X)).hom = (e (𝟙_ W) X).hom ≫ U.map (λ_ X).hom)
  (hrho : ∀ X, (rho (U.obj X)).hom = (e X (𝟙_ W)).hom ≫ U.map (ρ_ X).hom)

include hlam hrho

/-- Unit isomorphisms that agree with those of `W` on the image satisfy the triangle
there. -/
theorem triangle (X Y : W) :
    (assocApp T φ (U.obj X) (U.obj (𝟙_ W)) (U.obj Y)).hom ≫
        (T.obj (U.obj X)).map (lam (U.obj Y)).hom =
      (T.map (rho (U.obj X)).hom).app (U.obj Y) := by
  rw [← cancel_mono (e X Y).hom, hlam, hrho, Category.assoc, Functor.map_comp_assoc,
    he' X (λ_ Y).hom, assocApp_comp_rightWay_assoc T U e φ hφ, ← U.map_comp,
    MonoidalCategory.triangle, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    he (ρ_ X).hom Y]

end Coherence

section Word

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  {P : Type*} [Category P] (T : P ⥤ P ⥤ P) (U : C × D ⥤ P)
  (e : ∀ X Y, (T.obj (U.obj X)).obj (U.obj Y) ≅ U.obj (X ⊗ Y))
variable {x : Center C} {y : Center D} (β : ∀ c d, U.obj (c ⊗ x.1, d) ⟶ U.obj (c, y.1 ⊗ d))

/-- A morphism of the first variable, `β` and a morphism of the second variable. -/
def word {X c : C} {d Y : D} (f : X ⟶ c ⊗ x.1) (g : y.1 ⊗ d ⟶ Y) :
    U.obj (X, d) ⟶ U.obj (c, Y) :=
  U.map (f ×ₘ 𝟙 d) ≫ β c d ≫ U.map (𝟙 c ×ₘ g)

theorem word_id (c : C) (d : D) : word U β (𝟙 (c ⊗ x.1)) (𝟙 (y.1 ⊗ d)) = β c d := by
  simp [word, ← prod_id]

variable (hβ : ∀ {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d'),
  U.map (f ▷ x.1 ×ₘ g) ≫ β c' d' = β c d ≫ U.map (f ×ₘ y.1 ◁ g))

include hβ

/-- A word followed by a morphism of pairs. -/
theorem word_comp_map {X c c' : C} {d Y Y' : D} (f : X ⟶ c ⊗ x.1) (g : y.1 ⊗ d ⟶ Y)
    (h : c ⟶ c') (k : Y ⟶ Y') :
    word U β f g ≫ U.map (h ×ₘ k) = word U β (f ≫ h ▷ x.1) (g ≫ k) := by
  simp only [word, Category.assoc, ← U.map_comp]
  have e₁ : (𝟙 c ×ₘ g) ≫ (h ×ₘ k) = (h ×ₘ y.1 ◁ 𝟙 d) ≫ (𝟙 c' ×ₘ (g ≫ k)) := by simp
  rw [e₁, U.map_comp, ← reassoc_of% (hβ h (𝟙 d)), ← U.map_comp_assoc]
  simp

/-- A morphism of pairs followed by a word. -/
theorem map_comp_word {X X' c : C} {d d' Y : D} (f : X' ⟶ c ⊗ x.1) (g : y.1 ⊗ d' ⟶ Y)
    (h : X ⟶ X') (k : d ⟶ d') :
    U.map (h ×ₘ k) ≫ word U β f g = word U β (h ≫ f) (y.1 ◁ k ≫ g) := by
  simp only [word, ← U.map_comp_assoc]
  have e₁ : (h ×ₘ k) ≫ (f ×ₘ 𝟙 d') = ((h ≫ f) ×ₘ 𝟙 d) ≫ ((𝟙 c) ▷ x.1 ×ₘ k) := by simp
  rw [e₁, U.map_comp, Category.assoc, reassoc_of% (hβ (𝟙 c) k), ← U.map_comp]
  simp

variable (he : ∀ {X X' : C × D} (f : X ⟶ X') (Y : C × D),
    (T.map (U.map f)).app (U.obj Y) ≫ (e X' Y).hom = (e X Y).hom ≫ U.map (f ▷ Y))
  (he' : ∀ (X : C × D) {Y Y' : C × D} (g : Y ⟶ Y'),
    (T.obj (U.obj X)).map (U.map g) ≫ (e X Y').hom = (e X Y).hom ≫ U.map (X ◁ g))
  (hT : ∀ (c : C) (d : D) (Y : C × D),
    (T.map (β c d)).app (U.obj Y) ≫ (e (c, y.1 ⊗ d) Y).hom = (e (c ⊗ x.1, d) Y).hom ≫
      word U β ((α_ c x.1 Y.1).hom ≫ c ◁ (x.2.β Y.1).hom ≫ (α_ c Y.1 x.1).inv)
        (α_ y.1 d Y.2).inv)
  (hT' : ∀ (X : C × D) (c : C) (d : D),
    (T.obj (U.obj X)).map (β c d) ≫ (e X (c, y.1 ⊗ d)).hom = (e X (c ⊗ x.1, d)).hom ≫
      word U β (α_ X.1 c x.1).inv
        ((α_ y.1 X.2 d).inv ≫ (y.2.β X.2).hom ▷ d ≫ (α_ X.2 y.1 d).hom))

section

include he hT

/-- The product of a word with an object of the image, from the right. -/
theorem whiskerRight_word {X c : C} {d Y : D} (f : X ⟶ c ⊗ x.1) (g : y.1 ⊗ d ⟶ Y)
    (Z : C × D) :
    (T.map (word U β f g)).app (U.obj Z) ≫ (e (c, Y) Z).hom =
      (e (X, d) Z).hom ≫
        word U β (f ▷ Z.1 ≫ (α_ c x.1 Z.1).hom ≫ c ◁ (x.2.β Z.1).hom ≫ (α_ c Z.1 x.1).inv)
          ((α_ y.1 d Z.2).inv ≫ g ▷ Z.2) := by
  rw [word, Functor.map_comp, Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, Category.assoc, he, reassoc_of% (hT c d Z), reassoc_of% he]
  congr 1
  rw [prodMonoidal_whiskerRight, prodMonoidal_whiskerRight, word_comp_map U β hβ,
    map_comp_word U β hβ]
  simp

end

section

include he' hT'

/-- The product of a word with an object of the image, from the left. -/
theorem whiskerLeft_word (Z : C × D) {X c : C} {d Y : D} (f : X ⟶ c ⊗ x.1)
    (g : y.1 ⊗ d ⟶ Y) :
    (T.obj (U.obj Z)).map (word U β f g) ≫ (e Z (c, Y)).hom =
      (e Z (X, d)).hom ≫
        word U β (Z.1 ◁ f ≫ (α_ Z.1 c x.1).inv)
          (((α_ y.1 Z.2 d).inv ≫ (y.2.β Z.2).hom ▷ d ≫ (α_ Z.2 y.1 d).hom) ≫ Z.2 ◁ g) := by
  rw [word, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, he',
    reassoc_of% (hT' Z c d), reassoc_of% he']
  congr 1
  rw [prodMonoidal_whiskerLeft, prodMonoidal_whiskerLeft, word_comp_map U β hβ,
    map_comp_word U β hβ]
  simp

end

include he he' hT hT'

omit he' hT' in
/-- The associativity isomorphism commutes with `β` in the first variable. -/
theorem assoc_word₁ (c : C) (d : D) (Y Z : C × D) :
    (T.map ((T.map (β c d)).app (U.obj Y))).app (U.obj Z) ≫
        (assocIso T U e (c, y.1 ⊗ d) Y Z).hom =
      (assocIso T U e (c ⊗ x.1, d) Y Z).hom ≫
        (T.map (β c d)).app ((T.obj (U.obj Y)).obj (U.obj Z)) := by
  rw [assocIso_hom, assocIso_hom]
  refine square_comp_inv (square₃
    (((congrArg (fun t => NatTrans.app t (U.obj Z)) (T.map_comp _ _)).trans
        (NatTrans.comp_app _ _ _)).symm.trans
      ((congrArg (fun t => (T.map t).app (U.obj Z)) (hT c d Y)).trans
        ((congrArg (fun t => NatTrans.app t (U.obj Z)) (T.map_comp _ _)).trans
          (NatTrans.comp_app _ _ _))))
    (whiskerRight_word T U e β hβ he hT _ _ Z) ?_)
    (square₂ ((T.map (β c d)).naturality (e Y Z).hom).symm (hT c d (Y ⊗ Z)))
  refine (word_comp_map U β hβ _ _ _ _).trans ((map_comp_word U β hβ _ _ _ _).trans ?_).symm
  congr 1
  · simp only [prodMonoidal_tensorObj, HalfBraiding.monoidal]
    monoidal
  · simp only [prodMonoidal_tensorObj]
    monoidal

/-- The associativity isomorphism commutes with `β` in the second variable. -/
theorem assoc_word₂ (X : C × D) (c : C) (d : D) (Z : C × D) :
    (T.map ((T.obj (U.obj X)).map (β c d))).app (U.obj Z) ≫
        (assocIso T U e X (c, y.1 ⊗ d) Z).hom =
      (assocIso T U e X (c ⊗ x.1, d) Z).hom ≫
        (T.obj (U.obj X)).map ((T.map (β c d)).app (U.obj Z)) := by
  rw [assocIso_hom, assocIso_hom]
  refine square_comp_inv (square₃
    (((congrArg (fun t => NatTrans.app t (U.obj Z)) (T.map_comp _ _)).trans
        (NatTrans.comp_app _ _ _)).symm.trans
      ((congrArg (fun t => (T.map t).app (U.obj Z)) (hT' X c d)).trans
        ((congrArg (fun t => NatTrans.app t (U.obj Z)) (T.map_comp _ _)).trans
          (NatTrans.comp_app _ _ _))))
    (whiskerRight_word T U e β hβ he hT _ _ Z) ?_)
    (square₂ (((T.obj _).map_comp _ _).symm.trans
      ((congrArg (T.obj _).map (hT c d Z)).trans ((T.obj _).map_comp _ _)))
      (whiskerLeft_word T U e β hβ he' hT' X _ _))
  refine (word_comp_map U β hβ _ _ _ _).trans ((map_comp_word U β hβ _ _ _ _).trans ?_).symm
  congr 1
  · monoidal
  · monoidal

omit he hT in
/-- The associativity isomorphism commutes with `β` in the third variable. -/
theorem assoc_word₃ (X Y : C × D) (c : C) (d : D) :
    (T.obj ((T.obj (U.obj X)).obj (U.obj Y))).map (β c d) ≫
        (assocIso T U e X Y (c, y.1 ⊗ d)).hom =
      (assocIso T U e X Y (c ⊗ x.1, d)).hom ≫
        (T.obj (U.obj X)).map ((T.obj (U.obj Y)).map (β c d)) := by
  rw [assocIso_hom, assocIso_hom]
  refine square_comp_inv (square₃ ((T.map (e X Y).hom).naturality (β c d))
    (hT' (X ⊗ Y) c d) ?_)
    (square₂ (((T.obj _).map_comp _ _).symm.trans
      ((congrArg (T.obj _).map (hT' Y c d)).trans ((T.obj _).map_comp _ _)))
      (whiskerLeft_word T U e β hβ he' hT' X _ _))
  refine (word_comp_map U β hβ _ _ _ _).trans ((map_comp_word U β hβ _ _ _ _).trans ?_).symm
  congr 1
  · simp only [prodMonoidal_tensorObj]
    monoidal
  · simp only [prodMonoidal_tensorObj, HalfBraiding.monoidal]
    monoidal

omit he he' hT in
/-- The left unit isomorphism commutes with `β`. -/
theorem leftUnit_word (c : C) (d : D) :
    (T.obj (U.obj (𝟙_ (C × D)))).map (β c d) ≫ (e (𝟙_ (C × D)) (c, y.1 ⊗ d)).hom ≫
        U.map (λ_ ((c, y.1 ⊗ d) : C × D)).hom =
      ((e (𝟙_ (C × D)) (c ⊗ x.1, d)).hom ≫ U.map (λ_ ((c ⊗ x.1, d) : C × D)).hom) ≫ β c d := by
  rw [reassoc_of% (hT' (𝟙_ (C × D)) c d), Category.assoc]
  congr 1
  refine (word_comp_map U β hβ _ _ _ _).trans
    (((congrArg (U.map _ ≫ ·) (word_id U β c d).symm).trans
      (map_comp_word U β hβ _ _ _ _)).trans ?_).symm
  congr 1
  · simp only [prodMonoidal_tensorUnit]
    monoidal
  · simp only [prodMonoidal_tensorUnit, TensorCat.halfBraiding_unit_hom]
    monoidal

omit he he' hT' in
/-- The right unit isomorphism commutes with `β`. -/
theorem rightUnit_word (c : C) (d : D) :
    (T.map (β c d)).app (U.obj (𝟙_ (C × D))) ≫ (e (c, y.1 ⊗ d) (𝟙_ (C × D))).hom ≫
        U.map (ρ_ ((c, y.1 ⊗ d) : C × D)).hom =
      ((e (c ⊗ x.1, d) (𝟙_ (C × D))).hom ≫ U.map (ρ_ ((c ⊗ x.1, d) : C × D)).hom) ≫ β c d := by
  rw [reassoc_of% (hT c d (𝟙_ (C × D))), Category.assoc]
  congr 1
  refine (word_comp_map U β hβ _ _ _ _).trans
    (((congrArg (U.map _ ≫ ·) (word_id U β c d).symm).trans
      (map_comp_word U β hβ _ _ _ _)).trans ?_).symm
  congr 1
  · simp only [prodMonoidal_tensorUnit, TensorCat.halfBraiding_unit_hom]
    monoidal
  · simp only [prodMonoidal_tensorUnit]
    monoidal

end Word

end CategoryTheory.Transport
