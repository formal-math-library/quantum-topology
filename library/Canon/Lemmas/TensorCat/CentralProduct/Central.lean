/-
The functor to the centre on a relative product of monoidal bimodules.
-/
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.CentreExact
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.PrTensor.ImageHalfBraiding
import Canon.Lemmas.TensorCat.CentralProduct.Monoidal
import Canon.TensorCat.CentralBimoduleProduct

/-!
# The functor to the centre on a relative product of monoidal bimodules

Let `P` be a monoidal `A`–`B`-bimodule, `Q` a monoidal `B`–`C`-bimodule and `E` a linear monoidal
category with a universal `B`-balanced functor `T : P × Q ⥤ E` that is monoidal, compatibly with the
balancing (`TensorCat.CentralBimodule.IsMonoidalProduct`). The half-braidings of `φ_P (a, 𝟙)` and of
`φ_Q (𝟙, c)` give one of `φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c)`, so that `E` is a monoidal `A`–`C`-bimodule
(`IsMonoidalProduct.toCentralBimodule`) and the relative product of `P` and `Q`
(`IsMonoidalProduct.relativeProduct`).
-/

noncomputable section

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory ComparisonTheorems.MonoidalBimodule

open CategoryTheory.Functor (uncurry_obj_map_fst uncurry_obj_map_snd)

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

/-- A morphism cancels against a left inverse in the middle of a composite. -/
private theorem comp_cancel_middle {M : Type*} [Category M] {x₀ x₁ x₂ x₃ x₄ : M} {m : x₀ ⟶ x₁}
    {u : x₁ ⟶ x₂} {d : x₂ ⟶ x₃} {m' : x₃ ⟶ x₂} {v : x₂ ⟶ x₄} (h : d ≫ m' = 𝟙 x₂) :
    (m ≫ u ≫ d) ≫ m' ≫ v = m ≫ u ≫ v := by
  simp [reassoc_of% h]

namespace CentralBimodule

attribute [local instance] endofunctorMonoidalCategory sectLUnitMonoidal sectRUnitMonoidal
  leftAction rightAction

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {P : CentralBimodule.{w, v, u} k A B} {Q : CentralBimodule.{w, v, u} k B C}
  {E : LinearMonoidalCat.{w, v, u} k}
variable (T : BalancedFunctor k B P.carrier Q.carrier E.carrier)
  [(Functor.uncurry.obj T.functor).Monoidal]

/-- The balanced functor `T : P × Q ⥤ E` is universal, and monoidal compatibly with the balancing.
The tensor product of `E` is right exact. -/
structure IsMonoidalProduct : Prop where
  /-- The balanced functor is universal. -/
  isUniversal : IsRelativeDeligneProduct k T
  /-- Every object of `E` is a quotient of an object `x ⊠ y`. -/
  exists_epi (e : E.carrier) :
    ∃ (x : P.carrier) (y : Q.carrier) (π : (T.functor.obj x).obj y ⟶ e), Epi π
  /-- The tensor product of `E` is right exact and linear in each variable. -/
  tensor_bilinear : IsRightExactBilinear k (curriedTensor E.carrier)
  /-- The balancing in the first pair passes the half-braiding of `P`. -/
  balancing_left (b : B) (x : P.carrier) (y : Q.carrier)
    (Y : P.carrier × Q.carrier) :
    balancingHom T b x y ▷ (Functor.uncurry.obj T.functor).obj Y ≫
        μ (Functor.uncurry.obj T.functor) (x, (Q.leftCenter.obj b).1 ⊗ y) Y =
      μ (Functor.uncurry.obj T.functor) (x ⊗ (P.rightCenter.obj b).1, y) Y ≫
        Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b)
          ((α_ x (P.rightCenter.obj b).1 Y.1).hom ≫ x ◁ ((P.rightCenter.obj b).2.β Y.1).hom ≫
            (α_ x Y.1 (P.rightCenter.obj b).1).inv)
          (α_ (Q.leftCenter.obj b).1 y Y.2).inv
  /-- The balancing in the second pair passes the half-braiding of `Q`. -/
  balancing_right (X : P.carrier × Q.carrier) (b : B) (x : P.carrier)
    (y : Q.carrier) :
    (Functor.uncurry.obj T.functor).obj X ◁ balancingHom T b x y ≫
        μ (Functor.uncurry.obj T.functor) X (x, (Q.leftCenter.obj b).1 ⊗ y) =
      μ (Functor.uncurry.obj T.functor) X (x ⊗ (P.rightCenter.obj b).1, y) ≫
        Transport.word (Functor.uncurry.obj T.functor) (balancingHom T b)
          (α_ X.1 x (P.rightCenter.obj b).1).inv
          ((α_ (Q.leftCenter.obj b).1 X.2 y).inv ≫ ((Q.leftCenter.obj b).2.β X.2).hom ▷ y ≫
            (α_ X.2 (Q.leftCenter.obj b).1 y).hom)

/-- In a monoidal bimodule the half-braidings of `φ (a, 𝟙)` and of `φ (𝟙, b)` with each other are
mutually inverse. -/
theorem halfBraiding_left_comp_right (P : CentralBimodule.{w, v, u} k A B) (a : A) (b : B) :
    ((P.leftCenter.obj a).2.β (P.rightCenter.obj b).1).hom ≫
      ((P.rightCenter.obj b).2.β (P.leftCenter.obj a).1).hom = 𝟙 _ :=
  congrArg Center.Hom.f (@PrTensorLemmas.centralize_sectL_sectR A _ _ (reverseBraiding A) B _ _ _ _
    _ _ _ _ _ P.isProdBraided a b)

/-- The functor `a ↦ φ (a, 𝟙)` of a finite monoidal bimodule is right exact and linear. -/
theorem isRightExactLinear_left (P : CentralBimodule.{w, v, u} k A B)
    [IsFiniteMonoidal k P.carrier] :
    IsRightExactLinear k (P.left ⋙ DrinfeldCenter.forget P.carrier) :=
  (isRightExactLinear_comp_forget_iff (IsLocallyFinite.abelian k) IsFiniteMonoidal.tensor_bilinear
    P.left).2 ⟨P.additive_left _, P.linear_left _, P.preservesFiniteColimits_left _⟩

/-- The functor `b ↦ φ (𝟙, b)` of a finite monoidal bimodule is right exact and linear. -/
theorem isRightExactLinear_right (P : CentralBimodule.{w, v, u} k A B)
    [IsFiniteMonoidal k P.carrier] :
    IsRightExactLinear k (P.right ⋙ DrinfeldCenter.forget P.carrier) :=
  (isRightExactLinear_comp_forget_iff (IsLocallyFinite.abelian k) IsFiniteMonoidal.tensor_bilinear
    P.right).2 ⟨P.additive_right _, P.linear_right _, P.preservesFiniteColimits_right _⟩

namespace IsMonoidalProduct

variable {T} (S : IsMonoidalProduct T)

/-- The functor `(a, c) ↦ φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c)`. -/
abbrev centralObjFunctor (T : BalancedFunctor k B P.carrier Q.carrier E.carrier) :
    A × C ⥤ E.carrier :=
  ((P.leftCenter ⋙ Center.forget P.carrier).prod (Q.rightCenter ⋙ Center.forget Q.carrier)) ⋙
    Functor.uncurry.obj T.functor

/-- The pair `(φ_P (a, 𝟙), φ_Q (𝟙, c))` in the centre of `P × Q`. -/
abbrev pairCenter (p : A × C) :
    Center (P.carrier × Q.carrier) :=
  ⟨((P.leftCenter.obj p.1).1, (Q.rightCenter.obj p.2).1),
    prodHalfBraiding (P.leftCenter.obj p.1).2 (Q.rightCenter.obj p.2).2⟩

include S

/-- A morphism commutes with two half-braidings as soon as it does at the objects `x ⊠ y`. -/
theorem comm_of_app {z z' : E.carrier} (h : HalfBraiding z) (h' : HalfBraiding z') (f : z ⟶ z')
    (hf : ∀ X, f ▷ (Functor.uncurry.obj T.functor).obj X ≫
        (h'.β ((Functor.uncurry.obj T.functor).obj X)).hom =
      (h.β ((Functor.uncurry.obj T.functor).obj X)).hom ≫
        (Functor.uncurry.obj T.functor).obj X ◁ f) (e : E.carrier) :
    f ▷ e ≫ (h'.β e).hom = (h.β e).hom ≫ e ◁ f :=
  (S.isUniversal.isRexDense_inducedFunctor S.exists_epi).halfBraiding_comm S.tensor_bilinear h h' f
    hf e

/-- The half-braidings of the two factors extend to a half-braiding of their product. -/
theorem exists_halfBraiding (p : A × C) :
    ∃ h : HalfBraiding ((centralObjFunctor T).obj p), ∀ X,
      (h.β ((Functor.uncurry.obj T.functor).obj X)).hom =
        (imageHalfBraiding (Functor.uncurry.obj T.functor) (pairCenter p).2 X).hom := by
  let U := Functor.uncurry.obj T.functor
  let Z := pairCenter (P := P) (Q := Q) p
  have hT := S.tensor_bilinear
  obtain ⟨φ, hφ⟩ := S.isUniversal.exists_iso_of_naturality S.isUniversal.abelian
    (hT.1 (U.obj Z.1)) (hT.2 (U.obj Z.1))
    (fun x y => imageHalfBraiding U Z.2 (x, y))
    (fun {x x'} f y => by
      have h := imageHalfBraiding_naturality U Z.2 (f ×ₘ 𝟙 y)
      rw [uncurry_obj_map_fst] at h
      exact h)
    (fun x {y y'} g => by
      have h := imageHalfBraiding_naturality U Z.2 (𝟙 x ×ₘ g)
      rw [uncurry_obj_map_snd] at h
      exact h)
    (fun x b y => by
      let s := P.rightCenter.obj b
      let t := Q.leftCenter.obj b
      have h := Transport.square_comp_inv (L := μ U Z.1 (x ⊗ s.1, y) ≫ U.map (Z.2.β _).hom)
        (L' := μ U Z.1 (x, t.1 ⊗ y) ≫ U.map (Z.2.β _).hom)
        (R := Functor.Monoidal.μIso U (x ⊗ s.1, y) Z.1)
        (R' := Functor.Monoidal.μIso U (x, t.1 ⊗ y) Z.1)
        (Transport.square₂ (S.balancing_right Z.1 b x y) ?_)
        (S.balancing_left b x y Z.1)
      · exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
          (h.trans (congrArg (· ≫ _) (Category.assoc _ _ _)))
      · refine (Transport.word_comp_map U (balancingHom T b) (map_comp_balancingHom T b)
          _ _ _ _).trans ((Transport.map_comp_word U (balancingHom T b)
            (map_comp_balancingHom T b) _ _ _ _).trans ?_).symm
        have hC := halfBraiding_left_comp_right P p.1 b
        have hD := halfBraiding_left_comp_right Q b p.2
        congr 1
        · simp only [Z, s, pairCenter, HalfBraiding.monoidal, Category.assoc,
            Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
          rw [hC]
          simp
        · simp only [Z, t, pairCenter, HalfBraiding.monoidal, Category.assoc,
            Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
          rw [hD]
          simp)
  let β : ∀ e : E.carrier, U.obj Z.1 ⊗ e ≅ e ⊗ U.obj Z.1 := fun e => φ.app e
  have nat : ∀ {e e' : E.carrier} (f : e ⟶ e'),
      U.obj Z.1 ◁ f ≫ (β e').hom = (β e).hom ≫ f ▷ U.obj Z.1 := fun f => φ.hom.naturality f
  have hβ : ∀ X, (β (U.obj X)).hom = (imageHalfBraiding U Z.2 X).hom := fun X => hφ X.1 X.2
  have h₀ : ∀ X Y, (β (U.obj X ⊗ U.obj Y)).hom =
      (α_ _ _ _).inv ≫ (β (U.obj X)).hom ▷ U.obj Y ≫ (α_ _ _ _).hom ≫
        U.obj X ◁ (β (U.obj Y)).hom ≫ (α_ _ _ _).inv := fun X Y => by
    rw [hβ, hβ, ← imageHalfBraiding_tensor, ← hβ, reassoc_of% (nat (μ U X Y)),
      ← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight, Category.comp_id]
  refine ⟨{ β := β, monoidal := fun e e' => ?_, naturality := fun f => nat f }, hβ⟩
  obtain ⟨x, y, π, hπ⟩ := S.exists_epi e
  obtain ⟨x', y', π', hπ'⟩ := S.exists_epi e'
  have hle := fun e => (hT.1 e).preservesEpimorphisms
  have hre := fun e => (hT.2 e).preservesEpimorphisms
  have : Epi (U.obj Z.1 ◁ (π ▷ U.obj (x', y'))) :=
    inferInstanceAs (Epi ((tensorLeft (U.obj Z.1)).map ((tensorRight (U.obj (x', y'))).map π)))
  have : Epi (U.obj Z.1 ◁ (e ◁ π')) :=
    inferInstanceAs (Epi ((tensorLeft (U.obj Z.1)).map ((tensorLeft e).map π')))
  exact hexagon_of_epi₂ nat e π' (hexagon_of_epi₁ nat π (U.obj (x', y')) (h₀ (x, y) (x', y')))

/-- The half-braiding of `φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c)`. -/
def halfBraiding (p : A × C) :
    HalfBraiding ((centralObjFunctor T).obj p) :=
  (S.exists_halfBraiding p).choose

/-- At the objects `x ⊠ y` it is the pair of the half-braidings. -/
theorem halfBraiding_app (p : A × C) (X : P.carrier × Q.carrier) :
    ((S.halfBraiding p).β ((Functor.uncurry.obj T.functor).obj X)).hom =
      (imageHalfBraiding (Functor.uncurry.obj T.functor) (pairCenter p).2 X).hom :=
  (S.exists_halfBraiding p).choose_spec X

omit S in
/-- The comparison morphisms of products in the centre of `P × Q`. -/
def pairCenterμ (p p' : A × C) :
    pairCenter (P := P) (Q := Q) p ⊗ pairCenter p' ⟶ pairCenter (p ⊗ p') where
  f := (μ P.leftCenter p.1 p'.1).f ×ₘ (μ Q.rightCenter p.2 p'.2).f
  comm X := Prod.hom_ext ((μ P.leftCenter p.1 p'.1).comm X.1) ((μ Q.rightCenter p.2 p'.2).comm X.2)

omit S in
/-- The comparison morphism of units in the centre of `P × Q`. -/
def pairCenterε :
    𝟙_ (Center (P.carrier × Q.carrier)) ⟶ pairCenter (P := P) (Q := Q) (𝟙_ _) where
  f := (ε P.leftCenter).f ×ₘ (ε Q.rightCenter).f
  comm X := Prod.hom_ext ((ε P.leftCenter).comm X.1) ((ε Q.rightCenter).comm X.2)

omit S in
/-- Morphisms of `A × C` give morphisms in the centre of `P × Q`. -/
def pairCenterMap {p p' : A × C} (g : p ⟶ p') :
    pairCenter (P := P) (Q := Q) p ⟶ pairCenter p' where
  f := (P.leftCenter.map g.1).f ×ₘ (Q.rightCenter.map g.2).f
  comm X := Prod.hom_ext ((P.leftCenter.map g.1).comm X.1) ((Q.rightCenter.map g.2).comm X.2)

omit S in
/-- The comparison morphisms of products of the pair functor. -/
theorem pairCenterμ_f (p p' : A × C) :
    (pairCenterμ (P := P) (Q := Q) p p').f =
      μ ((P.leftCenter ⋙ Center.forget P.carrier).prod (Q.rightCenter ⋙ Center.forget Q.carrier))
        p p' :=
  Prod.hom_ext (Category.id_comp _).symm (Category.id_comp _).symm

omit S in
/-- The comparison morphism of units of the pair functor. -/
theorem pairCenterε_f :
    (pairCenterε (P := P) (Q := Q)).f =
      ε ((P.leftCenter ⋙ Center.forget P.carrier).prod (Q.rightCenter ⋙ Center.forget Q.carrier)) :=
  Prod.hom_ext (Category.id_comp _).symm (Category.id_comp _).symm

/-- A morphism between values commutes with the half-braidings when it is the image of a
morphism of the centre of `P × Q`. -/
theorem comm_map {p p' : A × C}
    (f : pairCenter (P := P) (Q := Q) p ⟶ pairCenter p') (q : E.carrier) :
    (Functor.uncurry.obj T.functor).map f.f ▷ q ≫ ((S.halfBraiding p').β q).hom =
      ((S.halfBraiding p).β q).hom ≫ q ◁ (Functor.uncurry.obj T.functor).map f.f := by
  refine S.comm_of_app (S.halfBraiding p) (S.halfBraiding p') _ (fun X => ?_) q
  rw [S.halfBraiding_app, S.halfBraiding_app]
  exact imageHalfBraiding_comm _ _ _ f.f f.comm X

/-- The comparison of products commutes with the half-braidings. -/
theorem comm_μ (p p' : A × C) (q : E.carrier) :
    μ (centralObjFunctor T) p p' ▷ q ≫ ((S.halfBraiding (p ⊗ p')).β q).hom =
      ((α_ ((centralObjFunctor T).obj p) ((centralObjFunctor T).obj p') q).hom ≫
        (centralObjFunctor T).obj p ◁ ((S.halfBraiding p').β q).hom ≫
          (α_ ((centralObjFunctor T).obj p) q ((centralObjFunctor T).obj p')).inv ≫
            ((S.halfBraiding p).β q).hom ▷ (centralObjFunctor T).obj p' ≫
              (α_ q ((centralObjFunctor T).obj p) ((centralObjFunctor T).obj p')).hom) ≫
        q ◁ μ (centralObjFunctor T) p p' := by
  refine S.comm_of_app (Center.tensorObj ⟨_, S.halfBraiding p⟩ ⟨_, S.halfBraiding p'⟩).2
    (S.halfBraiding (p ⊗ p')) _ (fun X => ?_) q
  let U := Functor.uncurry.obj T.functor
  let Z := pairCenter (P := P) (Q := Q) p
  let Z' := pairCenter (P := P) (Q := Q) p'
  let Φ := (P.leftCenter ⋙ Center.forget P.carrier).prod (Q.rightCenter ⋙ Center.forget Q.carrier)
  change (μ U (Φ.obj p) (Φ.obj p') ≫ U.map (μ Φ p p')) ▷ U.obj X ≫
      ((S.halfBraiding (p ⊗ p')).β (U.obj X)).hom =
    ((α_ _ _ _).hom ≫ _ ◁ ((S.halfBraiding p').β (U.obj X)).hom ≫ (α_ _ _ _).inv ≫
      ((S.halfBraiding p).β (U.obj X)).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
        U.obj X ◁ (μ U (Φ.obj p) (Φ.obj p') ≫ U.map (μ Φ p p'))
  rw [S.halfBraiding_app, S.halfBraiding_app, S.halfBraiding_app, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, ← pairCenterμ_f]
  exact (Transport.square₂ (imageHalfBraiding_tensor' U Z Z' X).symm
    (imageHalfBraiding_comm U (Z ⊗ Z').2 (pairCenter (p ⊗ p')).2
      (pairCenterμ p p').f (pairCenterμ p p').comm X).symm).symm

/-- The comparison of units commutes with the half-braidings. -/
theorem comm_ε (q : E.carrier) :
    ε (centralObjFunctor T) ▷ q ≫ ((S.halfBraiding (𝟙_ _)).β q).hom =
      ((𝟙_ (Center E.carrier)).2.β q).hom ≫ q ◁ ε (centralObjFunctor T) := by
  refine S.comm_of_app (𝟙_ (Center E.carrier)).2 (S.halfBraiding (𝟙_ _)) _ (fun X => ?_) q
  let U := Functor.uncurry.obj T.functor
  let Φ := (P.leftCenter ⋙ Center.forget P.carrier).prod (Q.rightCenter ⋙ Center.forget Q.carrier)
  change (ε U ≫ U.map (ε Φ)) ▷ U.obj X ≫ ((S.halfBraiding (𝟙_ _)).β (U.obj X)).hom =
    ((λ_ (U.obj X)).hom ≫ (ρ_ (U.obj X)).inv) ≫ U.obj X ◁ (ε U ≫ U.map (ε Φ))
  rw [S.halfBraiding_app, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, ← pairCenterε_f]
  exact (Transport.square₂ (imageHalfBraiding_unit U X).symm
    (imageHalfBraiding_comm U (𝟙_ (Center _)).2 (pairCenter (𝟙_ _)).2
      (pairCenterε (P := P) (Q := Q)).f (pairCenterε (P := P) (Q := Q)).comm X).symm).symm

/-- The functor `(a, c) ↦ φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c)` to the centre of `E`. -/
abbrev centralFunctor : A × C ⥤ DrinfeldCenter E.carrier :=
  Center.liftFunctor (centralObjFunctor T) S.halfBraiding
    (fun g q => S.comm_map (pairCenterMap g) q)

/-- The functor to the centre is monoidal. -/
@[instance_reducible]
def centralFunctorMonoidal : S.centralFunctor.Monoidal :=
  Center.liftFunctorMonoidal (centralObjFunctor T) S.halfBraiding
    (fun g q => S.comm_map (pairCenterMap g) q) S.comm_ε S.comm_μ

/-- The functor to the centre is braided for the reversed braiding of `A`. -/
theorem isProdBraided_centralFunctor :
    @IsProdBraided A _ _ (reverseBraiding A) C _ _ _ _ _ _ _ S.centralFunctor
      S.centralFunctorMonoidal := by
  let := S.centralFunctorMonoidal
  intro X X' Y Y'
  apply Center.ext
  let U := Functor.uncurry.obj T.functor
  let Φ := (P.leftCenter ⋙ Center.forget P.carrier).prod (Q.rightCenter ⋙ Center.forget Q.carrier)
  change (μ U (Φ.obj (X, Y)) (Φ.obj (X', Y')) ≫ U.map (μ Φ (X, Y) (X', Y'))) ≫
      U.map (Φ.map ((β_ X' X).inv ×ₘ (β_ Y Y').hom)) =
    ((S.halfBraiding (X, Y)).β (U.obj (Φ.obj (X', Y')))).hom ≫
      μ U (Φ.obj (X', Y')) (Φ.obj (X, Y)) ≫ U.map (μ Φ (X', Y') (X, Y))
  have hC : (μ P.leftCenter X X').f ≫ (P.leftCenter.map (β_ X' X).inv).f =
      ((P.leftCenter.obj X).2.β (P.leftCenter.obj X').1).hom ≫ (μ P.leftCenter X' X).f :=
    congrArg Center.Hom.f (@PrTensorLemmas.braided_sectL A _ _ (reverseBraiding A) B _ _ _ _ _ _ _ _
      _ P.isProdBraided X X')
  have hD : (μ Q.rightCenter Y Y').f ≫ (Q.rightCenter.map (β_ Y Y').hom).f =
      ((Q.rightCenter.obj Y).2.β (Q.rightCenter.obj Y').1).hom ≫ (μ Q.rightCenter Y' Y).f :=
    congrArg Center.Hom.f (@PrTensorLemmas.braided_sectR B _ _ (reverseBraiding B) C _ _ _ _ _ _ _ _
      _ Q.isProdBraided Y Y')
  rw [← pairCenterμ_f, ← pairCenterμ_f, S.halfBraiding_app]
  refine ((Category.assoc _ _ _).trans (congrArg (μ U _ _ ≫ ·) ?_)).trans
    (comp_cancel_middle (Functor.Monoidal.δ_μ U _ _)).symm
  refine (U.map_comp _ _).symm.trans ((congrArg U.map ?_).trans (U.map_comp _ _))
  exact Prod.hom_ext hC hD

/-- The functor to the centre is right exact and linear in the first variable. -/
theorem isRightExactLinear_sectL_centralFunctor [IsFiniteMonoidal k P.carrier] (c : C) :
    (Prod.sectL A c ⋙ S.centralFunctor).Additive ∧ (Prod.sectL A c ⋙ S.centralFunctor).Linear k ∧
      Limits.PreservesFiniteColimits (Prod.sectL A c ⋙ S.centralFunctor) := by
  refine (isRightExactLinear_comp_forget_iff S.isUniversal.abelian S.tensor_bilinear
    (Prod.sectL A c ⋙ S.centralFunctor)).1 ?_
  refine IsRightExactLinear.of_iso (F := (P.left ⋙ DrinfeldCenter.forget P.carrier) ⋙
    T.functor.flip.obj (Q.rightCenter.obj c).1) (NatIso.ofComponents (fun _ => Iso.refl _)
      fun {X X'} g => (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm))
    (P.isRightExactLinear_left.comp (T.isRightExactBilinear.2 _))
  exact (((congrArg (fun t => (Functor.uncurry.obj T.functor).map (_ ×ₘ t))
    (congrArg Center.Hom.f (Q.rightCenter.map_id c))).trans
    (uncurry_obj_map_fst T.functor _ _))).symm

/-- The functor to the centre is right exact and linear in the second variable. -/
theorem isRightExactLinear_sectR_centralFunctor [IsFiniteMonoidal k Q.carrier] (a : A) :
    (Prod.sectR a C ⋙ S.centralFunctor).Additive ∧ (Prod.sectR a C ⋙ S.centralFunctor).Linear k ∧
      Limits.PreservesFiniteColimits (Prod.sectR a C ⋙ S.centralFunctor) := by
  refine (isRightExactLinear_comp_forget_iff S.isUniversal.abelian S.tensor_bilinear
    (Prod.sectR a C ⋙ S.centralFunctor)).1 ?_
  refine IsRightExactLinear.of_iso (F := (Q.right ⋙ DrinfeldCenter.forget Q.carrier) ⋙
    T.functor.obj (P.leftCenter.obj a).1) (NatIso.ofComponents (fun _ => Iso.refl _)
      fun {Y Y'} g => (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm))
    (Q.isRightExactLinear_right.comp (T.isRightExactBilinear.1 _))
  exact (((congrArg (fun t => (Functor.uncurry.obj T.functor).map (t ×ₘ _))
    (congrArg Center.Hom.f (P.leftCenter.map_id a))).trans
    (uncurry_obj_map_snd T.functor _ _))).symm

/-- The monoidal bimodule of a monoidal product. -/
def toCentralBimodule [IsFiniteMonoidal k P.carrier] [IsFiniteMonoidal k Q.carrier] :
    CentralBimodule.{w, v, u} k A C where
  carrier := E
  functor := S.centralFunctor
  monoidal := S.centralFunctorMonoidal
  preservesFiniteColimits_left c := (S.isRightExactLinear_sectL_centralFunctor c).2.2
  preservesFiniteColimits_right a := (S.isRightExactLinear_sectR_centralFunctor a).2.2
  additive_left c := (S.isRightExactLinear_sectL_centralFunctor c).1
  linear_left c := (S.isRightExactLinear_sectL_centralFunctor c).2.1
  additive_right a := (S.isRightExactLinear_sectR_centralFunctor a).1
  linear_right a := (S.isRightExactLinear_sectR_centralFunctor a).2.1
  isProdBraided := S.isProdBraided_centralFunctor

/-- The identity is monoidal from the pair of central functors followed by `T` to the central
functor followed by the forgetful functor. -/
theorem isMonoidal_refl :
    letI := S.centralFunctorMonoidal
    NatTrans.IsMonoidal (F₁ := centralObjFunctor T)
      (F₂ := S.centralFunctor ⋙ DrinfeldCenter.forget E.carrier)
      (Iso.refl (centralObjFunctor T)).hom := by
  let := S.centralFunctorMonoidal
  constructor
  · change ε (centralObjFunctor T) ≫ 𝟙 _ = 𝟙 _ ≫ ε (centralObjFunctor T)
    rw [Category.comp_id, Category.id_comp]
  · intro p p'
    change μ (centralObjFunctor T) p p' ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ (centralObjFunctor T) p p'
    rw [Category.comp_id, Category.id_comp, id_tensorHom_id, Category.id_comp]

/-- It is the relative product of the two monoidal bimodules. -/
def relativeProduct [IsFiniteMonoidal k P.carrier] [IsFiniteMonoidal k Q.carrier] :
    RelativeProduct P Q S.toCentralBimodule where
  balanced := T
  isRelativeDeligneProduct := S.isUniversal
  monoidal := inferInstanceAs (Functor.uncurry.obj T.functor).Monoidal
  balancing_tensor_left x₁ x₂ b y₁ y₂ := S.balancing_left b x₁ y₁ (x₂, y₂)
  balancing_tensor_right x₁ x₂ b y₁ y₂ := S.balancing_right (x₁, y₁) b x₂ y₂
  centralIso := Iso.refl _
  centralIso_isMonoidal := S.isMonoidal_refl
  centralIso_halfBraiding p x y :=
    (congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (S.halfBraiding_app p (x, y))).trans
      ((Category.id_comp _).trans ((congrArg (μ _ _ _ ≫ ·) (congrArg
        ((Functor.uncurry.obj T.functor).map _ ≫ ·)
          ((congrArg (δ _ _ _ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
            (Category.comp_id _)))).symm))

end IsMonoidalProduct

end CentralBimodule

end TensorCat
