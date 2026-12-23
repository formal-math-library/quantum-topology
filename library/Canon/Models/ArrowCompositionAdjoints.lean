import Canon.CategoryTheory.TwoCategory.Mates
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

namespace ArrowCompositionAdjoints

open CategoryTheory Bicategory ComposableArrows

section General

variable (A : Type) [Category.{0} A]

/-- The base `A × A` of Example 3.6.13. -/
abbrev sq : Cat.{0, 0} := Cat.of (A × A)

/-- The arrow category `A^𝟚`. -/
abbrev arr : Cat.{0, 0} := Cat.of (Arrow A)

/-- The category `A^𝟛 = Fin 3 ⥤ A`, standing for `A^𝟚 ×_A A^𝟚`. -/
abbrev arr₂ : Cat.{0, 0} := Cat.of (ComposableArrows A 2)

omit [Category.{0} A] in
/-- Pasting two commutative squares. -/
theorem comp_comp_eq {A : Type} [Category.{0} A] {X₀ X₁ X₂ Y₀ Y₁ Y₂ : A} (p : X₀ ⟶ X₁)
    (q : X₁ ⟶ X₂) (p' : Y₀ ⟶ Y₁) (q' : Y₁ ⟶ Y₂) (u₀ : X₀ ⟶ Y₀) (u₁ : X₁ ⟶ Y₁) (u₂ : X₂ ⟶ Y₂)
    (h₀ : u₀ ≫ p' = p ≫ u₁) (h₁ : u₁ ≫ q' = q ≫ u₂) : u₀ ≫ p' ≫ q' = (p ≫ q) ≫ u₂ := by
  rw [reassoc_of% h₀, h₁, Category.assoc]

omit [Category.{0} A] in
/-- Pasting three commutative squares. -/
theorem comp_comp_comp_eq {A : Type} [Category.{0} A] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : A}
    (p : X₀ ⟶ X₁) (q : X₁ ⟶ X₂) (r : X₂ ⟶ X₃) (p' : Y₀ ⟶ Y₁) (q' : Y₁ ⟶ Y₂) (r' : Y₂ ⟶ Y₃)
    (u₀ : X₀ ⟶ Y₀) (u₁ : X₁ ⟶ Y₁) (u₂ : X₂ ⟶ Y₂) (u₃ : X₃ ⟶ Y₃) (h₀ : u₀ ≫ p' = p ≫ u₁)
    (h₁ : u₁ ≫ q' = q ≫ u₂) (h₂ : u₂ ≫ r' = r ≫ u₃) :
    u₀ ≫ p' ≫ q' ≫ r' = (p ≫ q ≫ r) ≫ u₃ := by
  rw [reassoc_of% h₀, reassoc_of% h₁, h₂]
  simp

/-- The domain functor `A^𝟚 → A`. -/
def domF : Arrow A ⥤ A where
  obj f := f.left
  map φ := φ.left

/-- The codomain functor `A^𝟚 → A`. -/
def codF : Arrow A ⥤ A where
  obj f := f.right
  map φ := φ.right

/-- The generic 2-cell `κ : dom ⇒ cod`. -/
def κF : domF A ⟶ codF A where
  app f := f.hom
  naturality _ _ φ := φ.w

/-- `e = (cod, dom) : A^𝟚 → A × A`. -/
def eF : Arrow A ⥤ A × A := (codF A).prod' (domF A)

/-- The second map `g` of a composable pair `(g, f)` (the arrow `1 ⟶ 2`). -/
def π₁F : ComposableArrows A 2 ⥤ Arrow A where
  obj F := Arrow.mk (F.map' 1 2)
  map φ := Arrow.homMk (app' φ 1) (app' φ 2) (φ.naturality _).symm

/-- The first map `f` of a composable pair `(g, f)` (the arrow `0 ⟶ 1`). -/
def π₂F : ComposableArrows A 2 ⥤ Arrow A where
  obj F := Arrow.mk (F.map' 0 1)
  map φ := Arrow.homMk (app' φ 0) (app' φ 1) (φ.naturality _).symm

/-- `e₂ = (cod g, dom f) : A^𝟚 ×_A A^𝟚 → A × A`. -/
def e₂F : ComposableArrows A 2 ⥤ A × A where
  obj F := (F.obj' 2, F.obj' 0)
  map φ := (app' φ 2, app' φ 0)

/-- The identity-arrow functor `id_(−) : A → A^𝟚`. -/
def identF : A ⥤ Arrow A where
  obj x := Arrow.mk (𝟙 x)
  map f := Arrow.homMk f f

/-- The functor `(−, id_dom(−)) : A^𝟚 → A^𝟚 ×_A A^𝟚`, `f ↦ (f, id_{dom f})`. -/
def leftF : Arrow A ⥤ ComposableArrows A 2 where
  obj f := mk₂ (𝟙 f.left) f.hom
  map φ := homMk₂ φ.left φ.left φ.right
    (show 𝟙 _ ≫ φ.left = φ.left ≫ 𝟙 _ by simp) (show _ ≫ φ.right = φ.left ≫ _ from φ.w.symm)
  map_id _ := hom_ext₂ rfl rfl rfl
  map_comp _ _ := hom_ext₂ rfl rfl rfl

/-- The composition functor `∘ : A^𝟚 ×_A A^𝟚 → A^𝟚`, `(g, f) ↦ g ∘ f`. -/
def compF : ComposableArrows A 2 ⥤ Arrow A where
  obj F := Arrow.mk (F.map' 0 2)
  map φ := Arrow.homMk (app' φ 0) (app' φ 2) (φ.naturality _).symm

/-- The functor `(id_cod(−), −) : A^𝟚 → A^𝟚 ×_A A^𝟚`, `f ↦ (id_{cod f}, f)`. -/
def rightF : Arrow A ⥤ ComposableArrows A 2 where
  obj f := mk₂ f.hom (𝟙 f.right)
  map φ := homMk₂ φ.left φ.right φ.right
    (show _ ≫ φ.right = φ.left ≫ _ from φ.w.symm) (show 𝟙 _ ≫ φ.right = φ.right ≫ 𝟙 _ by simp)
  map_id _ := hom_ext₂ rfl rfl rfl
  map_comp _ _ := hom_ext₂ rfl rfl rfl

/-- The unit `f ⟶ f ∘ id_{dom f}` of `(−, id_dom(−)) ⊣ ∘`. -/
def unitL : 𝟭 (Arrow A) ⟶ leftF A ⋙ compF A where
  app f := Arrow.homMk (𝟙 f.left) (𝟙 f.right)
    (show 𝟙 _ ≫ (𝟙 _ ≫ f.hom) = f.hom ≫ 𝟙 _ by simp)
  naturality _ _ φ := Arrow.hom_ext _ _ (show φ.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.left by simp)
    (show φ.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.right by simp)

/-- The counit `(g ∘ f, id) ⟶ (g, f)` of `(−, id_dom(−)) ⊣ ∘`. -/
def counitL : compF A ⋙ leftF A ⟶ 𝟭 (ComposableArrows A 2) where
  app F := homMk₂ (𝟙 _) (F.map' 0 1) (𝟙 _) (show 𝟙 _ ≫ F.map' 0 1 = 𝟙 _ ≫ F.map' 0 1 from rfl)
    (show F.map' 0 2 ≫ 𝟙 _ = F.map' 0 1 ≫ F.map' 1 2 by simp [← map'_comp])
  naturality F G φ := hom_ext₂ (show app' φ 0 ≫ 𝟙 _ = 𝟙 _ ≫ app' φ 0 by simp)
    (show app' φ 0 ≫ G.map' 0 1 = F.map' 0 1 ≫ app' φ 1 from (φ.naturality _).symm)
    (show app' φ 2 ≫ 𝟙 _ = 𝟙 _ ≫ app' φ 2 by simp)

/-- The adjunction `(−, id_dom(−)) ⊣ ∘` of functors. -/
def adjLF : leftF A ⊣ compF A :=
  Adjunction.mkOfUnitCounit
    { unit := unitL A
      counit := counitL A
      left_triangle := by
        refine NatTrans.ext (funext fun f => hom_ext₂ ?_ ?_ ?_) <;>
          (show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ : ((_ : A) ⟶ _)); simp)
      right_triangle := by
        refine NatTrans.ext (funext fun F => Arrow.hom_ext _ _ ?_ ?_) <;>
          (show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ : ((_ : A) ⟶ _)); simp) }

/-- The unit `(g, f) ⟶ (id, g ∘ f)` of `∘ ⊣ (id_cod(−), −)`. -/
def unitR : 𝟭 (ComposableArrows A 2) ⟶ compF A ⋙ rightF A where
  app F := homMk₂ (𝟙 _) (F.map' 1 2) (𝟙 _)
    (show F.map' 0 1 ≫ F.map' 1 2 = 𝟙 _ ≫ F.map' 0 2 by simp [← map'_comp])
    (show F.map' 1 2 ≫ 𝟙 _ = F.map' 1 2 ≫ 𝟙 _ from rfl)
  naturality F G φ := hom_ext₂ (show app' φ 0 ≫ 𝟙 _ = 𝟙 _ ≫ app' φ 0 by simp)
    (show app' φ 1 ≫ G.map' 1 2 = F.map' 1 2 ≫ app' φ 2 from (φ.naturality _).symm)
    (show app' φ 2 ≫ 𝟙 _ = 𝟙 _ ≫ app' φ 2 by simp)

/-- The counit `id_{cod f} ∘ f ⟶ f` of `∘ ⊣ (id_cod(−), −)`. -/
def counitR : rightF A ⋙ compF A ⟶ 𝟭 (Arrow A) where
  app f := Arrow.homMk (𝟙 f.left) (𝟙 f.right)
    (show 𝟙 _ ≫ f.hom = (f.hom ≫ 𝟙 _) ≫ 𝟙 _ by simp)
  naturality _ _ φ := Arrow.hom_ext _ _ (show φ.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.left by simp)
    (show φ.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.right by simp)

/-- The adjunction `∘ ⊣ (id_cod(−), −)` of functors. -/
def adjRF : compF A ⊣ rightF A :=
  Adjunction.mkOfUnitCounit
    { unit := unitR A
      counit := counitR A
      left_triangle := by
        refine NatTrans.ext (funext fun F => Arrow.hom_ext _ _ ?_ ?_) <;>
          (show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ : ((_ : A) ⟶ _)); simp)
      right_triangle := by
        refine NatTrans.ext (funext fun f => hom_ext₂ ?_ ?_ ?_) <;>
          (show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ : ((_ : A) ⟶ _)); simp) }

/-- `e = (cod, dom)` as a 1-cell of `Cat`. -/
abbrev eC : arr A ⟶ sq A := (eF A).toCatHom

/-- `e₂ = (cod g, dom f)` as a 1-cell of `Cat`. -/
abbrev e₂C : arr₂ A ⟶ sq A := (e₂F A).toCatHom

/-- `e : A^𝟚 ↠ A × A` is an isofibration of `Cat`: an isomorphism onto the endpoints of a family of
arrows is absorbed by conjugating the arrows. -/
theorem isIsofibration_e : IsIsofibration (eC A) := by
  intro z y x α
  let a := Cat.Hom.toNatIso α
  let y' : z ⥤ Arrow A :=
    { obj w := Arrow.mk ((a.inv.app w).2 ≫ (y.toFunctor.obj w).hom ≫ (a.hom.app w).1)
      map {w w'} g := Arrow.homMk (x.toFunctor.map g).2 (x.toFunctor.map g).1
        (comp_comp_comp_eq _ _ _ _ _ _ _ _ _ _ (congrArg Prod.snd (a.inv.naturality g))
          (Arrow.w (y.toFunctor.map g)) (congrArg Prod.fst (a.hom.naturality g)))
      map_id w := Arrow.hom_ext _ _ (congrArg Prod.snd (x.toFunctor.map_id w))
        (congrArg Prod.fst (x.toFunctor.map_id w))
      map_comp g h := Arrow.hom_ext _ _ (congrArg Prod.snd (x.toFunctor.map_comp g h))
        (congrArg Prod.fst (x.toFunctor.map_comp g h)) }
  let β : y.toFunctor ≅ y' := NatIso.ofComponents
    (fun w => Arrow.isoMk ((CategoryTheory.Prod.snd A A).mapIso (a.app w))
      ((CategoryTheory.Prod.fst A A).mapIso (a.app w))
      (by
        have hi : (a.hom.app w).2 ≫ (a.inv.app w).2 = 𝟙 _ := congrArg Prod.snd (a.hom_inv_id_app w)
        exact (reassoc_of% hi) _))
    (fun g => by
      exact Arrow.hom_ext _ _ (congrArg Prod.snd (a.hom.naturality g))
        (congrArg Prod.fst (a.hom.naturality g)))
  refine ⟨⟨y'⟩, Cat.Hom.isoMk β, rfl, ?_⟩
  exact (Category.comp_id _).trans rfl

/-- `e₂ : A^𝟚 ×_A A^𝟚 ↠ A × A` is an isofibration of `Cat`: an isomorphism onto the outer objects of
a family of composable pairs is absorbed by conjugating the outer arrows. -/
theorem isIsofibration_e₂ : IsIsofibration (e₂C A) := by
  intro z y x α
  let a := Cat.Hom.toNatIso α
  let y' : z ⥤ ComposableArrows A 2 :=
    { obj w := mk₂ ((a.inv.app w).2 ≫ (y.toFunctor.obj w).map' 0 1)
        ((y.toFunctor.obj w).map' 1 2 ≫ (a.hom.app w).1)
      map {w w'} g := homMk₂ (x.toFunctor.map g).2 (app' (y.toFunctor.map g) 1)
        (x.toFunctor.map g).1
        (comp_comp_eq _ _ _ _ _ _ _ (congrArg Prod.snd (a.inv.naturality g))
          ((y.toFunctor.map g).naturality _).symm).symm
        (comp_comp_eq _ _ _ _ _ _ _ ((y.toFunctor.map g).naturality _).symm
          (congrArg Prod.fst (a.hom.naturality g))).symm
      map_id w := hom_ext₂ (congrArg Prod.snd (x.toFunctor.map_id w))
        (congrArg (fun φ => app' φ 1) (y.toFunctor.map_id w))
        (congrArg Prod.fst (x.toFunctor.map_id w))
      map_comp g h := hom_ext₂ (congrArg Prod.snd (x.toFunctor.map_comp g h))
        (congrArg (fun φ => app' φ 1) (y.toFunctor.map_comp g h))
        (congrArg Prod.fst (x.toFunctor.map_comp g h)) }
  let β : y.toFunctor ≅ y' := NatIso.ofComponents
    (fun w => isoMk₂ ((CategoryTheory.Prod.snd A A).mapIso (a.app w)) (Iso.refl _)
      ((CategoryTheory.Prod.fst A A).mapIso (a.app w))
      (by
        have hi : (a.hom.app w).2 ≫ (a.inv.app w).2 = 𝟙 _ := congrArg Prod.snd (a.hom_inv_id_app w)
        exact (Category.comp_id _).trans ((reassoc_of% hi) _).symm)
      (show (y.toFunctor.obj w).map' 1 2 ≫ (a.hom.app w).1 =
        𝟙 _ ≫ (y.toFunctor.obj w).map' 1 2 ≫ (a.hom.app w).1 by rw [Category.id_comp]))
    (fun g => by
      exact hom_ext₂ (congrArg Prod.snd (a.hom.naturality g))
        (show app' (y.toFunctor.map g) 1 ≫ 𝟙 _ = 𝟙 _ ≫ app' (y.toFunctor.map g) 1 by
          rw [Category.comp_id, Category.id_comp])
        (congrArg Prod.fst (a.hom.naturality g)))
  refine ⟨⟨y'⟩, Cat.Hom.isoMk β, rfl, ?_⟩
  exact (Category.comp_id _).trans rfl

end General

/-- The one-object category of the multiplicative monoid `ZMod 3`: arrows `0, 1, 2`, composed by
multiplication; `2` is invertible (`2 * 2 = 1`) and `0` is not. -/
abbrev M3 : Type := SingleObj (ZMod 3)

/-- The arrow `a : ZMod 3` of the one object of `SingleObj (ZMod 3)`. -/
def arrowOf (a : ZMod 3) : SingleObj.star (ZMod 3) ⟶ SingleObj.star (ZMod 3) := a

/-- The arrow `0` of `SingleObj (ZMod 3)` is not an isomorphism. -/
theorem not_isIso_zero : ¬ IsIso (arrowOf 0) := by
  intro h
  let u : ZMod 3 := inv (arrowOf 0)
  have hi : u * 0 = 1 := IsIso.hom_inv_id (arrowOf 0)
  rw [mul_zero] at hi
  exact absurd hi (by decide)

/-- The arrow `2` of `SingleObj (ZMod 3)` is an isomorphism other than the identity. -/
theorem isIso_two_ne_id : IsIso (arrowOf 2) ∧ arrowOf 2 ≠ 𝟙 _ := by
  refine ⟨⟨arrowOf 2, ?_, ?_⟩, ?_⟩
  · change (2 : ZMod 3) * 2 = 1
    decide
  · change (2 : ZMod 3) * 2 = 1
    decide
  · change (2 : ZMod 3) ≠ 1
    decide

/-- The composable pair `(g, f) = (1, 0)` of `SingleObj (ZMod 3)`: `f = 0` is not invertible. -/
def pairZero : ComposableArrows M3 2 :=
  mk₂ (arrowOf 0) (arrowOf 1)

/-- The counit component `(g ∘ f, id) ⟶ (g, f)` at the pair `(1, 0)` is not invertible: its middle
component is the arrow `0`. -/
theorem not_isIso_counitL_app : ¬ IsIso ((counitL M3).app pairZero) := by
  intro h
  exact not_isIso_zero (NatIso.isIso_app_of_isIso ((counitL M3).app pairZero) 1)

/-- The generic 2-cell `κ : dom ⇒ cod` is not invertible at the arrow `0`. -/
theorem not_isIso_κF_app : ¬ IsIso ((κF M3).app (Arrow.mk (arrowOf 0))) :=
  not_isIso_zero

/-- Multiplication by the central invertible arrow `2` at both ends, a natural automorphism of the
identity functor of `SingleObj (ZMod 3)^𝟚`. -/
def twoArrow : 𝟭 (Arrow M3) ⟶ 𝟭 (Arrow M3) where
  app f := Arrow.homMk (arrowOf 2) (arrowOf 2)
    (show (show ZMod 3 from f.hom) * 2 = 2 * (show ZMod 3 from f.hom) from mul_comm _ _)
  naturality _ _ φ := Arrow.hom_ext _ _
    (show (2 : ZMod 3) * (show ZMod 3 from φ.left) = (show ZMod 3 from φ.left) * 2 from
      mul_comm _ _)
    (show (2 : ZMod 3) * (show ZMod 3 from φ.right) = (show ZMod 3 from φ.right) * 2 from
      mul_comm _ _)

/-- The image of `twoArrow` under `e = (cod, dom)` is not an identity: its component at an arrow is
`(2, 2)`, so `twoArrow` does not lie over `A × A`. -/
theorem eF_map_twoArrow_ne_id (f : Arrow M3) : (eF M3).map (twoArrow.app f) ≠ 𝟙 _ := by
  intro h
  have h' := congrArg Prod.fst h
  change (2 : ZMod 3) = 1 at h'
  exact absurd h' (by decide)

/-- The object `(⋆, ⋆)` of `A × A` for `A = SingleObj (ZMod 3)`, as a 1-cell of `Cat` from the
one-point category. -/
def pointC : Cat.of (Discrete PUnit.{1}) ⟶ sq M3 :=
  ((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star (ZMod 3), SingleObj.star (ZMod 3))
    ).toCatHom

/-- The automorphism `(2, 2)` of the object `(⋆, ⋆)` of `A × A`. -/
def twoTwoIso : ((SingleObj.star (ZMod 3), SingleObj.star (ZMod 3)) : M3 × M3) ≅
    (SingleObj.star (ZMod 3), SingleObj.star (ZMod 3)) where
  hom := (arrowOf 2, arrowOf 2)
  inv := (arrowOf 2, arrowOf 2)
  hom_inv_id := Prod.ext (show (2 : ZMod 3) * 2 = 1 by decide) (show (2 : ZMod 3) * 2 = 1 by decide)
  inv_hom_id := Prod.ext (show (2 : ZMod 3) * 2 = 1 by decide) (show (2 : ZMod 3) * 2 = 1 by decide)

/-- Over `A × A` for `A = SingleObj (ZMod 3)` not every 1-cell is an isofibration: the point
`(⋆, ⋆)` is not one, as its automorphism `(2, 2)` does not lift to the one-point category. -/
theorem not_isIsofibration_pointC : ¬ IsIsofibration pointC := by
  intro h
  let α : 𝟙 _ ≫ pointC ≅ pointC :=
    Cat.Hom.isoMk (NatIso.ofComponents (fun _ => twoTwoIso) (fun _ => by
      change 𝟙 _ ≫ twoTwoIso.hom = twoTwoIso.hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  obtain ⟨y', β, hy, hβ⟩ := h (𝟙 _) pointC α
  have h₁ := congrArg (fun θ => θ.toNatTrans.app (⟨PUnit.unit⟩ : Discrete PUnit.{1})) hβ
  simp only [Cat.Hom.toNatTrans_comp] at h₁
  have h₂ := congrArg Prod.fst h₁
  change (1 : ZMod 3) = 2 at h₂
  exact absurd h₂ (by decide)

end ArrowCompositionAdjoints
