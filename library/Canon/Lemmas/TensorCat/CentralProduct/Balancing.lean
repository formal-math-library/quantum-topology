/-
The componentwise tensor product on a relative product of monoidal bimodules is balanced in both
pairs of variables.
-/
import Canon.Lemmas.CategoryTheory.UncurryMap
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.TensorTransport
import Canon.Lemmas.TensorCat.CentralProduct.Bifunctor
import Canon.Lemmas.TensorCat.CentralProduct.ModuleFunctors
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# The balanced tensor product on a relative product of monoidal bimodules

Let `P` be a monoidal `A`–`B`-bimodule, `Q` a monoidal `B`–`C`-bimodule and `T : P × Q ⥤ R` a
`B`-balanced functor. The functor of four variables `(x₁, y₁, x₂, y₂) ↦ T (x₁ ⊗ x₂, y₁ ⊗ y₂)` is
balanced in `(x₂, y₂)` through the half-braiding of `Q` and in `(x₁, y₁)` through that of `P`. The
two balancings commute because the functors to the centres are braided.

* `TensorCat.CentralBimodule.doublyBalancedProduct`: the functor as a `TensorCat.DoublyBalanced`.
-/

noncomputable section

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

open CategoryTheory.Functor (uncurry_obj_map_fst uncurry_obj_map_snd)

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

/-- Transformations of balanced functors agree if their components do. -/
theorem BalancedFunctor.hom_ext {k : Type w} [Field k] {B : Type u} [Category.{v} B]
    [MonoidalCategory B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction B M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction B N] {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    {F G : BalancedFunctor k B M N L} {f g : F ⟶ G}
    (h : ∀ m n, (f.natTrans.app m).app n = (g.natTrans.app m).app n) : f = g :=
  BalancedFunctor.Hom.ext (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => h m n)))

/-- A balanced functor restricted along right exact linear module functors in its two variables. -/
def BalancedFunctor.restrictModules {k : Type w} [Field k] {B : Type u} [Category.{v} B]
    [MonoidalCategory B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction B M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction B N] {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
    [MonoidalRightAction B M'] {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
    [MonoidalLeftAction B N'] {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (T : BalancedFunctor k B M' N' L) (F : M ⥤ M') [F.RightLinear B] (G : N ⥤ N') [G.LeftLinear B]
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) : BalancedFunctor k B M N L where
  functor := F ⋙ T.functor ⋙ (Functor.whiskeringLeft N N' L).obj G
  isRightExactBilinear := T.isRightExactBilinear.precomp hF hG
  balancing := T.restrictBalancing F G
  balancing_naturality := T.restrictBalancing_naturality F G
  pentagon := T.restrictBalancing_pentagon F G
  triangle := T.restrictBalancing_triangle F G

namespace CentralBimodule

attribute [local instance] endofunctorMonoidalCategory sectLUnitMonoidal sectRUnitMonoidal
  leftAction rightAction tensorLeftLeftLinear tensorRightLeftLinear tensorLeftRightLinear
  tensorRightRightLinear

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {P : CentralBimodule.{w, v, u} k A B} {Q : CentralBimodule.{w, v, u} k B C}
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  (T : BalancedFunctor k B P.carrier Q.carrier R)

/-- The balancing at `b` as a family of morphisms of the objects `x ⊠ y`. -/
abbrev balancingHom (b : B) (x : P.carrier) (y : Q.carrier) :
    (Functor.uncurry.obj T.functor).obj (x ⊗ (P.rightCenter.obj b).1, y) ⟶
      (Functor.uncurry.obj T.functor).obj (x, (Q.leftCenter.obj b).1 ⊗ y) :=
  (T.balancing x b y).hom

/-- The balancing commutes with morphisms of pairs. -/
theorem map_comp_balancingHom (b : B) {x x' : P.carrier} {y y' : Q.carrier}
    (f : x ⟶ x') (g : y ⟶ y') :
    (Functor.uncurry.obj T.functor).map (f ▷ (P.rightCenter.obj b).1 ×ₘ g) ≫
        balancingHom T b x' y' =
      balancingHom T b x y ≫
        (Functor.uncurry.obj T.functor).map (f ×ₘ (Q.leftCenter.obj b).1 ◁ g) := by
  have h := T.balancing_naturality f (𝟙 b) g
  rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at h
  exact (Category.assoc _ _ _).trans h

/-- A word at the balancing, unfolded. -/
theorem word_balancingHom {X x : P.carrier} {y Y : Q.carrier} (b : B)
    (f : X ⟶ x ⊗ (P.rightCenter.obj b).1) (g : (Q.leftCenter.obj b).1 ⊗ y ⟶ Y) :
    Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b) f g =
      (T.functor.map f).app y ≫ (T.balancing x b y).hom ≫ (T.functor.obj x).map g :=
  congr_arg₂ (fun s t => s ≫ (T.balancing x b y).hom ≫ t) (uncurry_obj_map_fst T.functor f y)
    (uncurry_obj_map_snd T.functor x g)

/-- Words at two balancings agree if a morphism of the acting category carries one to the other. -/
theorem word_eq_word {b b' : B} (h : b ⟶ b') {X x : P.carrier} {y Y : Q.carrier}
    {f : X ⟶ x ⊗ (P.rightCenter.obj b).1} {f' : X ⟶ x ⊗ (P.rightCenter.obj b').1}
    {g : (Q.leftCenter.obj b).1 ⊗ y ⟶ Y} {g' : (Q.leftCenter.obj b').1 ⊗ y ⟶ Y}
    (hf : f ≫ x ◁ (P.rightCenter.map h).f = f') (hg : (Q.leftCenter.map h).f ▷ y ≫ g' = g) :
    Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b) f g =
      Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b') f' g' := by
  let U := Functor.uncurry.obj T.functor
  have e : U.map (x ◁ (P.rightCenter.map h).f ×ₘ 𝟙 y) ≫ balancingHom T b' x y =
      balancingHom T b x y ≫ U.map (𝟙 x ×ₘ (Q.leftCenter.map h).f ▷ y) := by
    rw [uncurry_obj_map_fst, uncurry_obj_map_snd]
    exact T.balancing_naturality_middle x h y
  subst hf hg
  have e₁ : (f ≫ x ◁ (P.rightCenter.map h).f ×ₘ 𝟙 y) =
      (f ×ₘ 𝟙 y) ≫ (x ◁ (P.rightCenter.map h).f ×ₘ 𝟙 y) := by simp
  have e₂ : (𝟙 x ×ₘ (Q.leftCenter.map h).f ▷ y ≫ g') =
      (𝟙 x ×ₘ (Q.leftCenter.map h).f ▷ y) ≫ (𝟙 x ×ₘ g') := by simp
  rw [Transport.word, Transport.word, e₁, e₂, U.map_comp, U.map_comp, Category.assoc,
    reassoc_of% e]

/-- Two balancings in turn, with morphisms of the two variables around them. -/
theorem word_comp_word {b b' : B} {X x x' : P.carrier} {y y' Y : Q.carrier}
    (f' : X ⟶ x' ⊗ (P.rightCenter.obj b').1) (g' : (Q.leftCenter.obj b').1 ⊗ y ⟶ y')
    (f : x' ⟶ x ⊗ (P.rightCenter.obj b).1) (g : (Q.leftCenter.obj b).1 ⊗ y' ⟶ Y) :
    Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b') f' g' ≫
        Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b) f g =
      Transport.word (Functor.uncurry.obj T.functor) (balancingHom T (b ⊗ b'))
        (f' ≫ f ▷ (P.rightCenter.obj b').1 ≫
          (α_ x (P.rightCenter.obj b).1 (P.rightCenter.obj b').1).hom ≫
            x ◁ (μ P.rightCenter b b').f)
        ((δ Q.leftCenter b b').f ▷ y ≫
          (α_ (Q.leftCenter.obj b).1 (Q.leftCenter.obj b').1 y).hom ≫
            (Q.leftCenter.obj b).1 ◁ g' ≫ g) := by
  have h₁ : (αᵣ x b b').inv = (α_ x (P.rightCenter.obj b).1 (P.rightCenter.obj b').1).hom ≫
      x ◁ (μ P.rightCenter b b').f :=
    congrArg (fun t => (α_ x (P.rightCenter.obj b).1 (P.rightCenter.obj b').1).hom ≫ x ◁ t)
      (Category.id_comp (μ P.rightCenter b b').f)
  have h₂ := Center.leftAction_actionAssocIso_hom Q.leftCenter y b b'
  have e : balancingHom T b' (x ⊗ (P.rightCenter.obj b).1) y ≫
        balancingHom T b x ((Q.leftCenter.obj b').1 ⊗ y) =
      Transport.word (Functor.uncurry.obj T.functor) (balancingHom T (b ⊗ b'))
        ((α_ x (P.rightCenter.obj b).1 (P.rightCenter.obj b').1).hom ≫
          x ◁ (μ P.rightCenter b b').f)
        ((δ Q.leftCenter b b').f ▷ y ≫
          (α_ (Q.leftCenter.obj b).1 (Q.leftCenter.obj b').1 y).hom) := by
    rw [word_balancingHom]
    exact (T.balancing_comp_balancing x b b' y).trans
      (congr_arg₂ (fun s t => (T.functor.map s).app y ≫ _ ≫ (T.functor.obj x).map t) h₁ h₂)
  let U := Functor.uncurry.obj T.functor
  have e₁ : Transport.word U (balancingHom T b') f' g' ≫ U.map (f ×ₘ 𝟙 y') =
      U.map (f' ≫ f ▷ (P.rightCenter.obj b').1 ×ₘ 𝟙 y) ≫ balancingHom T b' _ y ≫
        U.map (𝟙 _ ×ₘ g') := by
    rw [Transport.word_comp_map U _ (map_comp_balancingHom T b'), Category.comp_id]
    rfl
  have e₂ : U.map (𝟙 _ ×ₘ g') ≫ balancingHom T b x y' =
      balancingHom T b x _ ≫ U.map (𝟙 x ×ₘ (Q.leftCenter.obj b).1 ◁ g') := by
    rw [← map_comp_balancingHom, id_whiskerRight]
  calc
    _ = (Transport.word U (balancingHom T b') f' g' ≫ U.map (f ×ₘ 𝟙 y')) ≫ balancingHom T b x y' ≫
          U.map (𝟙 x ×ₘ g) := (Category.assoc _ _ _).symm
    _ = U.map (f' ≫ f ▷ (P.rightCenter.obj b').1 ×ₘ 𝟙 y) ≫
          (balancingHom T b' _ y ≫ balancingHom T b x _) ≫
            U.map ((𝟙 x ×ₘ (Q.leftCenter.obj b).1 ◁ g') ≫ (𝟙 x ×ₘ g)) := by
      rw [e₁, U.map_comp]
      simp only [Category.assoc]
      rw [reassoc_of% e₂]
    _ = _ := by
      have e₃ : (𝟙 x ×ₘ (Q.leftCenter.obj b).1 ◁ g') ≫ (𝟙 x ×ₘ g) =
          (𝟙 x ×ₘ ((Q.leftCenter.obj b).1 ◁ g' ≫ g)) := by simp
      rw [e, e₃]
      refine (congrArg (U.map _ ≫ ·) (Transport.word_comp_map U _
        (map_comp_balancingHom T (b ⊗ b')) _ _ (𝟙 x) _)).trans
          ((Transport.map_comp_word U _ (map_comp_balancingHom T (b ⊗ b')) _ _ _ _).trans ?_)
      congr 1 <;> simp

/-- The balancing in `(x₁, y₁)` of `T (x₁ ⊗ x₂, y₁ ⊗ y₂)`. -/
def productBalancing (x₁ : P.carrier) (b : B) (y₁ : Q.carrier) (x₂ : P.carrier) (y₂ : Q.carrier) :
    (T.functor.obj ((x₁ ⊙ᵣ b) ⊗ x₂)).obj (y₁ ⊗ y₂) ≅
      (T.functor.obj (x₁ ⊗ x₂)).obj ((b ⊙ₗ y₁) ⊗ y₂) :=
  T.restrictBalancing (tensorRight x₂) (tensorRight y₂) x₁ b y₁

/-- The balancing in `(x₂, y₂)` of `T (x₁ ⊗ x₂, y₁ ⊗ y₂)`. -/
def productBalancing' (x₁ : P.carrier) (y₁ : Q.carrier) (x₂ : P.carrier) (b : B) (y₂ : Q.carrier) :
    (T.functor.obj (x₁ ⊗ x₂ ⊙ᵣ b)).obj (y₁ ⊗ y₂) ≅
      (T.functor.obj (x₁ ⊗ x₂)).obj (y₁ ⊗ b ⊙ₗ y₂) :=
  T.restrictBalancing (tensorLeft x₁) (tensorLeft y₁) x₂ b y₂

/-- The balancing in the first pair is the half-braiding of `P`, the balancing and an associator. -/
theorem productBalancing_hom (x₁ : P.carrier) (b : B) (y₁ : Q.carrier) (x₂ : P.carrier)
    (y₂ : Q.carrier) :
    (productBalancing T x₁ b y₁ x₂ y₂).hom =
      Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b)
        ((α_ x₁ (P.rightCenter.obj b).1 x₂).hom ≫ x₁ ◁ ((P.rightCenter.obj b).2.β x₂).hom ≫
          (α_ x₁ x₂ (P.rightCenter.obj b).1).inv)
        (α_ (Q.leftCenter.obj b).1 y₁ y₂).inv := by
  rw [word_balancingHom]
  rfl

/-- The balancing in the second pair is an associator, the balancing and the half-braiding
of `Q`. -/
theorem productBalancing'_hom (x₁ : P.carrier) (y₁ : Q.carrier) (x₂ : P.carrier) (b : B)
    (y₂ : Q.carrier) :
    (productBalancing' T x₁ y₁ x₂ b y₂).hom =
      Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b)
        (α_ x₁ x₂ (P.rightCenter.obj b).1).inv
        ((α_ (Q.leftCenter.obj b).1 y₁ y₂).inv ≫ ((Q.leftCenter.obj b).2.β y₁).hom ▷ y₂ ≫
          (α_ y₁ (Q.leftCenter.obj b).1 y₂).hom) := by
  rw [word_balancingHom]
  exact congrArg (fun t => _ ≫ _ ≫ (T.functor.obj (x₁ ⊗ x₂)).map t) (Category.assoc _ _ _)

/-- The balancing in the first pair commutes with morphisms of the second. -/
theorem productBalancing_naturality (x₁ : P.carrier) (b : B) (y₁ : Q.carrier) {x₂ x₂' : P.carrier}
    (f : x₂ ⟶ x₂') {y₂ y₂' : Q.carrier} (g : y₂ ⟶ y₂') :
    (Functor.uncurry.obj T.functor).map ((x₁ ⊗ (P.rightCenter.obj b).1) ◁ f ×ₘ y₁ ◁ g) ≫
        (productBalancing T x₁ b y₁ x₂' y₂').hom =
      (productBalancing T x₁ b y₁ x₂ y₂).hom ≫ (Functor.uncurry.obj T.functor).map
        (x₁ ◁ f ×ₘ ((Q.leftCenter.obj b).1 ⊗ y₁) ◁ g) := by
  rw [productBalancing_hom, productBalancing_hom]
  refine (Transport.map_comp_word _ _ (map_comp_balancingHom T b) _ _ _ _).trans
    ((Transport.word_comp_map _ _ (map_comp_balancingHom T b) _ _ _ _).trans ?_).symm
  congr 1
  · exact (P.rightCenter.obj b).2.crossRight_naturality x₁ f
  · simp

/-- The balancing in the second pair commutes with morphisms of the first. -/
theorem productBalancing'_naturality {x₁ x₁' : P.carrier} (f : x₁ ⟶ x₁') {y₁ y₁' : Q.carrier}
    (g : y₁ ⟶ y₁') (x₂ : P.carrier) (b : B) (y₂ : Q.carrier) :
    (Functor.uncurry.obj T.functor).map (f ▷ (x₂ ⊗ (P.rightCenter.obj b).1) ×ₘ g ▷ y₂) ≫
        (productBalancing' T x₁' y₁' x₂ b y₂).hom =
      (productBalancing' T x₁ y₁ x₂ b y₂).hom ≫ (Functor.uncurry.obj T.functor).map
        (f ▷ x₂ ×ₘ g ▷ ((Q.leftCenter.obj b).1 ⊗ y₂)) := by
  rw [productBalancing'_hom, productBalancing'_hom]
  refine (Transport.map_comp_word _ _ (map_comp_balancingHom T b) _ _ _ _).trans
    ((Transport.word_comp_map _ _ (map_comp_balancingHom T b) _ _ _ _).trans ?_).symm
  congr 1
  · simp
  · exact (Q.leftCenter.obj b).2.crossLeft_naturality g y₂

/-- The balancings in the two pairs commute. -/
theorem productBalancing_comm (x₁ : P.carrier) (b : B) (y₁ : Q.carrier) (x₂ : P.carrier) (b' : B)
    (y₂ : Q.carrier) :
    (productBalancing' T (x₁ ⊙ᵣ b) y₁ x₂ b' y₂).hom ≫
        (productBalancing T x₁ b y₁ x₂ (b' ⊙ₗ y₂)).hom =
      (productBalancing T x₁ b y₁ (x₂ ⊙ᵣ b') y₂).hom ≫
        (productBalancing' T x₁ (b ⊙ₗ y₁) x₂ b' y₂).hom := by
  have hP : (μ P.rightCenter b b').f ≫ (P.rightCenter.map (β_ b b').hom).f =
      ((P.rightCenter.obj b).2.β (P.rightCenter.obj b').1).hom ≫ (μ P.rightCenter b' b).f :=
    congrArg Center.Hom.f (@PrTensorLemmas.braided_sectR A _ _ (reverseBraiding A) B _ _ _ _ _ _ _ _
      _ P.isProdBraided b b')
  have hQ : (Q.leftCenter.map (β_ b b').hom).f ≫ (δ Q.leftCenter b' b).f ≫
      ((Q.leftCenter.obj b').2.β (Q.leftCenter.obj b).1).hom = (δ Q.leftCenter b b').f := by
    have h₁ : μ Q.leftCenter b' b ≫ Q.leftCenter.map (β_ b b').inv =
        (β_ (Q.leftCenter.obj b') (Q.leftCenter.obj b)).hom ≫ μ Q.leftCenter b b' :=
      @PrTensorLemmas.braided_sectL B _ _ (reverseBraiding B) C _ _ _ _ _ _ _ _ _ Q.isProdBraided
        b' b
    have h₂ : Q.leftCenter.map (β_ b b').hom ≫ δ Q.leftCenter b' b ≫
        (β_ (Q.leftCenter.obj b') (Q.leftCenter.obj b)).hom = δ Q.leftCenter b b' := by
      rw [← cancel_mono (μ Q.leftCenter b b'), Category.assoc, Category.assoc, ← h₁,
        Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Functor.Monoidal.δ_μ]
    exact congrArg Center.Hom.f h₂
  rw [productBalancing_hom, productBalancing_hom, productBalancing'_hom, productBalancing'_hom]
  refine (word_comp_word T _ _ _ _).trans (Eq.trans ?_ (word_comp_word T _ _ _ _).symm)
  refine word_eq_word T (β_ b b').hom ?_ ?_
  · exact (P.rightCenter.obj b).2.crossRight_tensor x₁ x₂ hP
  · exact (Q.leftCenter.obj b').2.crossLeft_tensor y₁ y₂ hQ

section Product

variable (hP : IsRightExactBilinear k (curriedTensor P.carrier))
  (hQ : IsRightExactBilinear k (curriedTensor Q.carrier))

/-- The functor `(x₂, y₂) ↦ T (x₁ ⊗ x₂, y₁ ⊗ y₂)` as a balanced functor. -/
def productBalanced (x₁ : P.carrier) (y₁ : Q.carrier) :
    BalancedFunctor k B P.carrier Q.carrier R :=
  T.restrictModules (tensorLeft x₁) (tensorLeft y₁) (hP.1 x₁) (hQ.1 y₁)

/-- The morphism `T (x₁ ⊗ -, g ⊗ -)` of balanced functors. -/
def productMapRight (x₁ : P.carrier) {y₁ y₁' : Q.carrier} (g : y₁ ⟶ y₁') :
    productBalanced T hP hQ x₁ y₁ ⟶ productBalanced T hP hQ x₁ y₁' where
  natTrans :=
    { app := fun x₂ => Functor.whiskerRight ((curriedTensor Q.carrier).map g)
        (T.functor.obj (x₁ ⊗ x₂))
      naturality := fun _ _ f => NatTrans.ext (funext fun y₂ =>
        ((T.functor.map (x₁ ◁ f)).naturality (g ▷ y₂)).symm) }
  comm x₂ b y₂ := by
    have h := productBalancing'_naturality T (𝟙 x₁) g x₂ b y₂
    rw [id_whiskerRight, id_whiskerRight, uncurry_obj_map_snd, uncurry_obj_map_snd] at h
    exact h.symm

/-- The morphism `T (f ⊗ -, y₁ ⊗ -)` of balanced functors. -/
def productMapLeft {x₁ x₁' : P.carrier} (f : x₁ ⟶ x₁') (y₁ : Q.carrier) :
    productBalanced T hP hQ x₁ y₁ ⟶ productBalanced T hP hQ x₁' y₁ where
  natTrans := Functor.whiskerRight ((curriedTensor P.carrier).map f)
    (T.functor ⋙ (Functor.whiskeringLeft _ _ R).obj (tensorLeft y₁))
  comm x₂ b y₂ := by
    have h := productBalancing'_naturality T f (𝟙 y₁) x₂ b y₂
    rw [id_whiskerRight, id_whiskerRight, uncurry_obj_map_fst, uncurry_obj_map_fst] at h
    exact h.symm

/-- The functor `(x₁, y₁) ↦ T (x₁ ⊗ -, y₁ ⊗ -)` to balanced functors. -/
def productFunctor : P.carrier ⥤ Q.carrier ⥤ BalancedFunctor k B P.carrier Q.carrier R where
  obj x₁ :=
    { obj := fun y₁ => productBalanced T hP hQ x₁ y₁
      map := fun g => productMapRight T hP hQ x₁ g
      map_id := fun y₁ => BalancedFunctor.hom_ext fun x₂ y₂ =>
        (congrArg (T.functor.obj (x₁ ⊗ x₂)).map (id_whiskerRight y₁ y₂)).trans
          (CategoryTheory.Functor.map_id _ _)
      map_comp := fun g g' => BalancedFunctor.hom_ext fun x₂ y₂ =>
        (congrArg (T.functor.obj (x₁ ⊗ x₂)).map (comp_whiskerRight g g' y₂)).trans
          (Functor.map_comp _ _ _) }
  map f :=
    { app := fun y₁ => productMapLeft T hP hQ f y₁
      naturality := fun _ _ g => BalancedFunctor.hom_ext fun x₂ y₂ =>
        (T.functor.map (f ▷ x₂)).naturality (g ▷ y₂) }
  map_id x₁ := NatTrans.ext (funext fun y₁ => BalancedFunctor.hom_ext fun x₂ y₂ => by
    change (T.functor.map (𝟙 x₁ ▷ x₂)).app (y₁ ⊗ y₂) = 𝟙 _
    simp)
  map_comp f f' := NatTrans.ext (funext fun y₁ => BalancedFunctor.hom_ext fun x₂ y₂ => by
    change (T.functor.map ((f ≫ f') ▷ x₂)).app (y₁ ⊗ y₂) =
      (T.functor.map (f ▷ x₂)).app (y₁ ⊗ y₂) ≫ (T.functor.map (f' ▷ x₂)).app (y₁ ⊗ y₂)
    simp)

/-- The balancing in `(x₁, y₁)` as an isomorphism of balanced functors of `(x₂, y₂)`. -/
def productBalancingIso (x₁ : P.carrier) (b : B) (y₁ : Q.carrier) :
    ((productFunctor T hP hQ).obj (x₁ ⊙ᵣ b)).obj y₁ ≅
      ((productFunctor T hP hQ).obj x₁).obj (b ⊙ₗ y₁) :=
  BalancedFunctor.isoMk
    (NatIso.ofComponents
      (fun x₂ => NatIso.ofComponents (fun y₂ => productBalancing T x₁ b y₁ x₂ y₂) fun g => by
        have h := productBalancing_naturality T x₁ b y₁ (𝟙 x₂) g
        rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, uncurry_obj_map_snd,
          uncurry_obj_map_snd] at h
        exact h)
      fun f => NatTrans.ext (funext fun y₂ => by
        have h := productBalancing_naturality T x₁ b y₁ f (𝟙 y₂)
        rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, uncurry_obj_map_fst,
          uncurry_obj_map_fst] at h
        exact h))
    (productBalancing_comm T x₁ b y₁)

/-- The functor `(x₁, y₁, x₂, y₂) ↦ T (x₁ ⊗ x₂, y₁ ⊗ y₂)` is balanced in both pairs. -/
def doublyBalancedProduct : DoublyBalanced k B P.carrier Q.carrier R where
  functor := productFunctor T hP hQ
  balancing := productBalancingIso T hP hQ
  balancing_naturality f g h := BalancedFunctor.hom_ext fun x₂ y₂ =>
    T.restrictBalancing_naturality (tensorRight x₂) (tensorRight y₂) f g h
  pentagon x b b' y := BalancedFunctor.hom_ext fun x₂ y₂ =>
    T.restrictBalancing_pentagon (tensorRight x₂) (tensorRight y₂) x b b' y
  triangle x y := BalancedFunctor.hom_ext fun x₂ y₂ =>
    T.restrictBalancing_triangle (tensorRight x₂) (tensorRight y₂) x y
  isRightExactBilinear x₂ y₂ := T.isRightExactBilinear.precomp (hP.2 x₂) (hQ.2 y₂)

end Product

end CentralBimodule

end TensorCat
