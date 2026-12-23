/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.DualAssociativity
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ValuedTriples

/-!
# Products of values and composites of classes

Modules on spaces with inverse images and external products may have values in monoidal categories
with pullbacks, for which inverse images become pullbacks and external products become products of
pullbacks.  A class from an external product to an inverse image then is a map from a product of
pullbacks to a pullback.  Over a threefold product the composites of two such maps belong to
composites of the classes, up to a constant for all modules, when the natural endomorphisms of the
modules in the middle are constants.

## Main definitions

* `SatakeTheory.SystemValues`: values of modules on all spaces.
* `SatakeTheory.SystemValues.mul`: the map of values that belongs to a class.

## Main results

* `SatakeTheory.SystemValues.exists_first`, `SatakeTheory.SystemValues.exists_last`
-/

noncomputable section

universe w v v' u u' v₂ u₂

open CategoryTheory Limits Abelian LanglandsSatake MonoidalCategory Functor.LaxMonoidal
  Functor.Monoidal

namespace SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)
  {𝒞 : V → Type u₂} [∀ P, Category.{v₂} (𝒞 P)] [∀ P, MonoidalCategory (𝒞 P)]
  [∀ P, Preadditive (𝒞 P)] (pull : ∀ {P Q : V}, (P ⟶ Q) → 𝒞 Q ⥤ 𝒞 P)

section

variable {A₁ A₂ A₃ C : Type*} [Category* A₁] [Category* A₂] [Category* A₃] [Category* C]
  [MonoidalCategory C]

/-- Composites of composites, with another one in the middle. -/
theorem comp_replace_mid {C : Type*} [Category* C] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y : C}
    {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {f : x₂ ⟶ x₃} {c : x₃ ⟶ x₄} {d : x₄ ⟶ x₅} {e : x₅ ⟶ x₆}
    {e' : x₆ ⟶ x₇} {g : x₇ ⟶ x₈} {h : x₈ ⟶ x₉} {z : C} {l : x₉ ⟶ z} {p : x₃ ⟶ y} {q : y ⟶ x₇}
    (w : p ≫ q = c ≫ d ≫ e ≫ e') :
    ((a ≫ (b ≫ f ≫ c) ≫ d) ≫ e ≫ (e' ≫ g ≫ h) ≫ l) = (a ≫ b) ≫ (f ≫ p ≫ q ≫ g) ≫ h ≫ l := by
  simp only [Category.assoc, reassoc_of% w]

/-- The associativity of the products of the values of three functors. -/
def prodTensorAssociator (F₁ : A₁ ⥤ C) (F₂ : A₂ ⥤ C) (F₃ : A₃ ⥤ C) :
    (F₁.prod F₂ ⋙ tensor C).prod F₃ ⋙ tensor C ≅
      prod.associator A₁ A₂ A₃ ⋙ F₁.prod (F₂.prod F₃ ⋙ tensor C) ⋙ tensor C :=
  NatIso.ofComponents (fun _ => α_ _ _ _) fun _ => associator_naturality _ _ _

end

/-- Values of the modules with a property in monoidal categories with pullbacks, such that inverse
images have the pullbacks and external products the products of pullbacks as values. -/
structure SystemValues where
  /-- The spaces with values. -/
  good : ObjectProperty V
  good_tensor {P Q : V} (hP : good P) (hQ : good Q) : good ((E.tensor.obj P).obj Q)
  /-- The modules with values. -/
  prop (P : V) : ObjectProperty (M P)
  prop_pull {P W : V} (f : P ⟶ W) (A : M W) (hA : prop W A) : prop P ((Φ.pull f).obj A)
  prop_ext {P Q : V} (A : M P) (B : M Q) (hA : prop P A) (hB : prop Q B) :
    prop _ (((E.ext P Q).obj A).obj B)
  /-- The values. -/
  value {P : V} (hP : good P) : ClassValues (prop P) (𝒞 P)
  /-- The values of inverse images. -/
  lift {P W : V} (hP : good P) (hW : good W) (f : P ⟶ W) :
    ClassLift (value hW) (value hP) (prop_pull f) (pull f)
  /-- The first projection. -/
  fst (P Q : V) : (E.tensor.obj P).obj Q ⟶ P
  /-- The second projection. -/
  snd (P Q : V) : (E.tensor.obj P).obj Q ⟶ Q
  tmap_fst {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) : E.tmap f g ≫ fst U W = fst P Q ≫ f
  tmap_snd {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) : E.tmap f g ≫ snd U W = snd P Q ≫ g
  /-- The values of external products. -/
  left {P Q : V} (hP : good P) (hQ : good Q) :
    ClassProduct (value hP) (value hQ) (value (good_tensor hP hQ)) prop_ext (pull (fst P Q))
      (pull (snd P Q))
  isLeft {P Q : V} (hP : good P) (hQ : good Q) : (left hP hQ).IsLeft
  /-- The values of external products, compatible with classes on the right. -/
  right {P Q : V} (hP : good P) (hQ : good Q) :
    ClassProduct (value hP) (value hQ) (value (good_tensor hP hQ)) prop_ext (pull (fst P Q))
      (pull (snd P Q))
  isRight {P Q : V} (hP : good P) (hQ : good Q) : (right hP hQ).IsRight

variable {E} {pull}

namespace SystemValues

variable (S : SystemValues E pull) {P Q U : V} (hP : S.good P) (hQ : S.good Q) (hU : S.good U)

/-- The map of values that belongs to a class with values in an inverse image. -/
def mul (μ : (E.tensor.obj P).obj Q ⟶ U) {A : (S.prop P).FullSubcategory}
    {B : (S.prop Q).FullSubcategory} {D : (S.prop U).FullSubcategory} {n : ℕ} {r s t t' : ℤ}
    (h : r + s = t) (ht : n + t = t')
    (x : Ext (((E.ext P Q).obj A.obj).obj B.obj) ((Φ.pull μ).obj D.obj) n) :
    (pull (S.fst P Q)).obj (((S.value hP).obj r).obj A) ⊗
        (pull (S.snd P Q)).obj (((S.value hQ).obj s).obj B) ⟶
      (pull μ).obj (((S.value hU).obj t').obj D) :=
  (S.left hP hQ).mul (S.lift (S.good_tensor hP hQ) hU μ) h ht x

/-- The second projection of a product of a map with an identity. -/
theorem tmap_id_snd {P U : V} (f : P ⟶ U) (R : V) : E.tmap f (𝟙 R) ≫ S.snd U R = S.snd P R :=
  (S.tmap_snd f (𝟙 R)).trans (Category.comp_id _)

/-- The first projection of a product of an identity with a map. -/
theorem tmap_id_fst {P U : V} (f : P ⟶ U) (R : V) : E.tmap (𝟙 R) f ≫ S.fst R U = S.fst R P :=
  (S.tmap_fst (𝟙 R) f).trans (Category.comp_id _)

section First

variable [∀ {P Q : V} (f : P ⟶ Q), (pull f).Monoidal] (κ : PullbackComp pull)
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  {R W : V} (hR : S.good R) (hW : S.good W) (μ : (E.tensor.obj P).obj Q ⟶ U)
  (ν : (E.tensor.obj U).obj R ⟶ W)

/-- The product of the inverse image of a module with a module. -/
def firstMid : (S.prop U).FullSubcategory × (S.prop R).FullSubcategory ⥤
    (S.prop ((E.tensor.obj ((E.tensor.obj P).obj Q)).obj R)).FullSubcategory :=
  (restrictFunctor (S.prop_pull μ)).prod (𝟭 _) ⋙
    Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)

/-- The inverse image of the product of two modules. -/
def firstMid' : (S.prop U).FullSubcategory × (S.prop R).FullSubcategory ⥤
    (S.prop ((E.tensor.obj ((E.tensor.obj P).obj Q)).obj R)).FullSubcategory :=
  Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext) ⋙
    restrictFunctor (S.prop_pull (E.tmap μ (𝟙 R)))

/-- They agree. -/
def firstMidIso : S.firstMid' (R := R) μ ≅ S.firstMid μ :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _
      ((E.thetaLeftIso μ X.2.obj).app X.1.obj)) fun {X Y} f => ObjectProperty.hom_ext _ <| by
    have h₁ := (E.thetaLeft μ X.2.obj).naturality f.1.hom
    have h₂ := E.thetaLeft_naturality_right μ Y.1.obj f.2.hom
    refine (congrArg (· ≫ _) ((Φ.pull _).map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
        (Category.assoc _ _ _)))))

/-- The threefold product of modules. -/
def triple (P Q R : V) : ((S.prop P).FullSubcategory × (S.prop Q).FullSubcategory) ×
    (S.prop R).FullSubcategory ⥤
      (S.prop ((E.tensor.obj ((E.tensor.obj P).obj Q)).obj R)).FullSubcategory :=
  (Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)).prod (𝟭 _) ⋙
    Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)

variable {k : Type*} [Field k] [∀ P, Linear k (M P)]

/-- **Products of values over a threefold product, the first two factors first**, are values of
composites of classes. -/
theorem exists_first (hk : HasScalarEndomorphisms k (S.firstMid' (R := R) μ))
    {r₁ r₂ r₃ r s a b c : ℤ} {m n l : ℕ} (e : r₁ + r₂ = r) (hm : m + r = s) (e' : s + r₃ = a)
    (hn : n + a = b) (hc : r + r₃ = c) (hl : m + n = l) (hb : l + c = b) :
    ∃ (u : kˣ)
      (i : (((S.value hP).obj r₁ ⋙ pull (S.fst ((E.tensor.obj P).obj Q) R ≫ S.fst P Q)).prod
          ((S.value hQ).obj r₂ ⋙ pull (S.fst ((E.tensor.obj P).obj Q) R ≫ S.snd P Q)) ⋙
            tensor _).prod ((S.value hR).obj r₃ ⋙ pull (S.snd ((E.tensor.obj P).obj Q) R)) ⋙
              tensor _ ≅
          S.triple P Q R ⋙ (S.value (S.good_tensor (S.good_tensor hP hQ) hR)).obj c)
      (o : (restrictFunctor (S.prop_pull ν) ⋙ restrictFunctor (S.prop_pull (E.tmap μ (𝟙 R)))) ⋙
          (S.value (S.good_tensor (S.good_tensor hP hQ) hR)).obj b ≅
        (S.value hW).obj b ⋙ pull (E.tmap μ (𝟙 R) ≫ ν)),
      ∀ {A : (S.prop P).FullSubcategory} {B : (S.prop Q).FullSubcategory}
        {C : (S.prop R).FullSubcategory} {D : (S.prop W).FullSubcategory}
        {N : (S.prop U).FullSubcategory}
        (x : Ext (((E.ext P Q).obj A.obj).obj B.obj) ((Φ.pull μ).obj N.obj) m)
        (y : Ext (((E.ext U R).obj N.obj).obj C.obj) ((Φ.pull ν).obj D.obj) n),
        κ.pullMul rfl rfl rfl (S.mul hP hQ hU μ e hm x) ▷
            (pull (S.snd ((E.tensor.obj P).obj Q) R)).obj (((S.value hR).obj r₃).obj C) ≫
          κ.pullMul (S.tmap_fst μ (𝟙 R)) (S.tmap_id_snd μ R) rfl (S.mul hU hR hW ν e' hn y) =
        i.hom.app ((A, B), C) ≫ (S.value (S.good_tensor (S.good_tensor hP hQ) hR)).map
          (X := (S.triple P Q R).obj ((A, B), C))
          (Y := (restrictFunctor (S.prop_pull (E.tmap μ (𝟙 R)))).obj
            ((restrictFunctor (S.prop_pull ν)).obj D)) hb
          ((u : k) • AssociatorSystem.dualFirstComp hl x y) ≫ o.hom.app D := by
  have hPQ := S.good_tensor hP hQ
  have hUR := S.good_tensor hU hR
  have hZ := S.good_tensor hPQ hR
  let v := S.value hZ
  let L := S.left hPQ hR
  let T := S.lift hZ hUR (E.tmap μ (𝟙 R))
  let wR (t : ℤ) := (S.value hR).obj t ⋙ pull (S.snd ((E.tensor.obj P).obj Q) R)
  let i := Functor.isoWhiskerRight (NatIso.prod ((S.left hP hQ).pullIso κ rfl rfl e)
      (Iso.refl (wR r₃))) (tensor _) ≪≫
    Functor.isoWhiskerLeft ((Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)).prod (𝟭 _))
      (L.iso hc).symm
  let j : S.firstMid (R := R) μ ⋙ v.obj a ≅ S.firstMid' μ ⋙ v.obj a :=
    Functor.isoWhiskerLeft ((restrictFunctor (S.prop_pull μ)).prod (𝟭 _)) (L.iso e') ≪≫
      Functor.isoWhiskerRight (NatIso.prod ((S.lift hPQ hU μ).pullIso κ rfl s) (Iso.refl (wR r₃)))
        (tensor _) ≪≫
      (S.left hU hR).pullIso κ (S.tmap_fst μ (𝟙 R)) (S.tmap_id_snd μ R) e' ≪≫
      Functor.isoWhiskerLeft (Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)) (T.iso a).symm
  let o := Functor.isoWhiskerLeft (restrictFunctor (S.prop_pull ν)) (T.iso b) ≪≫
    (S.lift hUR hW ν).pullIso κ rfl b
  obtain ⟨u, hu⟩ := hk.exists_hom_eq (v.obj a)
    (Functor.isoWhiskerRight (S.firstMidIso μ).symm (v.obj a)) j
  refine ⟨u, i, o, fun {A B C D N} x y => ?_⟩
  have h₁ := pullMul_mul κ (φ := S.fst ((E.tensor.obj P).obj Q) R) rfl rfl rfl (S.left hP hQ)
    (S.lift hPQ hU μ) e hm x
  have h₂ := pullMul_mul κ (S.tmap_fst μ (𝟙 R)) (S.tmap_id_snd μ R) (rfl : _ ≫ ν = _) (S.left hU hR)
    (S.lift hUR hW ν) e' hn y
  have h₃ := S.isLeft hPQ hR (((restrictBifunctor _ _ S.prop_ext).obj A).obj B)
    ((restrictFunctor (S.prop_pull μ)).obj N) x C hc e' hm (by omega)
  have h₄ := T.map_map (A := ((restrictBifunctor _ _ S.prop_ext).obj N).obj C)
    (B := (restrictFunctor (S.prop_pull ν)).obj D) y hn
  have hi : i.hom.app ((A, B), C) = ((S.left hP hQ).pullIso κ rfl rfl e).hom.app (A, B) ▷ _ ≫
      (L.iso hc).inv.app (((restrictBifunctor _ _ S.prop_ext).obj A).obj B, C) :=
    congrArg (· ≫ _) (tensorHom_id _ _)
  have hj : j.hom.app (N, C) = (L.iso e').hom.app ((restrictFunctor (S.prop_pull μ)).obj N, C) ≫
      ((S.lift hPQ hU μ).pullIso κ rfl s).hom.app N ▷ _ ≫
        ((S.left hU hR).pullIso κ (S.tmap_fst μ (𝟙 R)) (S.tmap_id_snd μ R) e').hom.app (N, C) ≫
          (T.iso a).inv.app _ :=
    congrArg (fun z => _ ≫ z ≫ _) (tensorHom_id _ _)
  have ho : o.hom.app D = (T.iso b).hom.app _ ≫ ((S.lift hUR hW ν).pullIso κ rfl b).hom.app D := rfl
  have key := v.map_comp_smul_comp_map (X := (S.triple P Q R).obj ((A, B), C))
    (Y := (S.firstMid μ).obj (N, C)) (Z := (restrictFunctor (S.prop_pull (E.tmap μ (𝟙 R)))).obj
      ((restrictFunctor (S.prop_pull ν)).obj D))
    (x.mapExactFunctor ((E.ext _ R).flip.obj C.obj)) ((S.firstMidIso μ).inv.app (N, C)) (u : k)
    (y.mapExactFunctor (Φ.pull (E.tmap μ (𝟙 R)))) hl (r := c) (s := a) (t := b) (by omega) hn hb
  refine (congrArg₂ (fun p q => p ▷ _ ≫ q) h₁ h₂).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => i.hom.app ((A, B), C) ≫ z ≫ o.hom.app D) key)
  rw [comp_whiskerRight, comp_whiskerRight, h₃, h₄, hi, ho]
  exact comp_replace_mid ((hu (N, C)).symm.trans hj)

end First

section Last

variable [∀ {P Q : V} (f : P ⟶ Q), (pull f).Monoidal] (κ : PullbackComp pull)
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  {R W : V} (hR : S.good R) (hW : S.good W) (μ : (E.tensor.obj Q).obj R ⟶ U)
  (ν : (E.tensor.obj P).obj U ⟶ W)

/-- The product of a module with the inverse image of a module. -/
def lastMid (P : V) : (S.prop P).FullSubcategory × (S.prop U).FullSubcategory ⥤
    (S.prop ((E.tensor.obj P).obj ((E.tensor.obj Q).obj R))).FullSubcategory :=
  (𝟭 _).prod (restrictFunctor (S.prop_pull μ)) ⋙
    Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)

/-- The inverse image of the product of two modules. -/
def lastMid' (P : V) : (S.prop P).FullSubcategory × (S.prop U).FullSubcategory ⥤
    (S.prop ((E.tensor.obj P).obj ((E.tensor.obj Q).obj R))).FullSubcategory :=
  Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext) ⋙
    restrictFunctor (S.prop_pull (E.tmap (𝟙 P) μ))

/-- They agree. -/
def lastMidIso (P : V) : S.lastMid' μ P ≅ S.lastMid μ P :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _
      ((E.thetaRightIso μ X.1.obj).app X.2.obj)) fun {X Y} f => ObjectProperty.hom_ext _ <| by
    have h₁ := (E.thetaRight μ Y.1.obj).naturality f.2.hom
    have h₂ := E.thetaRight_naturality_left μ X.2.obj f.1.hom
    refine (congrArg (· ≫ _) ((Φ.pull _).map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
        (Category.assoc _ _ _)))))

/-- The threefold product of modules, the last two factors first. -/
def triple' (P Q R : V) : ((S.prop P).FullSubcategory × (S.prop Q).FullSubcategory) ×
    (S.prop R).FullSubcategory ⥤
      (S.prop ((E.tensor.obj P).obj ((E.tensor.obj Q).obj R))).FullSubcategory :=
  prod.associator _ _ _ ⋙ (𝟭 _).prod (Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)) ⋙
    Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)

variable {k : Type*} [Field k] [∀ P, Linear k (M P)]

/-- **Products of values over a threefold product, the last two factors first**, are values of
composites of classes. -/
theorem exists_last (hk : HasScalarEndomorphisms k (S.lastMid' (R := R) μ P))
    {r₁ r₂ r₃ r s a b c : ℤ} {m n l : ℕ} (e : r₂ + r₃ = r) (hm : m + r = s) (e' : r₁ + s = a)
    (hn : n + a = b) (hc : r₁ + r = c) (hl : m + n = l) (hb : l + c = b) :
    ∃ (u : kˣ) (i : (((S.value hP).obj r₁ ⋙ pull (S.fst P ((E.tensor.obj Q).obj R))).prod
          ((S.value hQ).obj r₂ ⋙ pull (S.snd P ((E.tensor.obj Q).obj R) ≫ S.fst Q R)) ⋙
            tensor _).prod ((S.value hR).obj r₃ ⋙ pull (S.snd P ((E.tensor.obj Q).obj R) ≫
              S.snd Q R)) ⋙ tensor _ ≅
          S.triple' P Q R ⋙ (S.value (S.good_tensor hP (S.good_tensor hQ hR))).obj c)
      (o : (restrictFunctor (S.prop_pull ν) ⋙ restrictFunctor (S.prop_pull (E.tmap (𝟙 P) μ))) ⋙
          (S.value (S.good_tensor hP (S.good_tensor hQ hR))).obj b ≅
        (S.value hW).obj b ⋙ pull (E.tmap (𝟙 P) μ ≫ ν)),
      ∀ {A : (S.prop P).FullSubcategory} {B : (S.prop Q).FullSubcategory}
        {C : (S.prop R).FullSubcategory} {D : (S.prop W).FullSubcategory}
        {N : (S.prop U).FullSubcategory}
        (x : Ext (((E.ext Q R).obj B.obj).obj C.obj) ((Φ.pull μ).obj N.obj) m)
        (y : Ext (((E.ext P U).obj A.obj).obj N.obj) ((Φ.pull ν).obj D.obj) n),
        (α_ _ _ _).hom ≫ (pull (S.fst P ((E.tensor.obj Q).obj R))).obj
              (((S.value hP).obj r₁).obj A) ◁
            κ.pullMul rfl rfl rfl (S.mul hQ hR hU μ e hm x) ≫
          κ.pullMul (S.tmap_id_fst μ P) (S.tmap_snd (𝟙 P) μ) rfl (S.mul hP hU hW ν e' hn y) =
        i.hom.app ((A, B), C) ≫ (S.value (S.good_tensor hP (S.good_tensor hQ hR))).map
          (X := (S.triple' P Q R).obj ((A, B), C))
          (Y := (restrictFunctor (S.prop_pull (E.tmap (𝟙 P) μ))).obj
            ((restrictFunctor (S.prop_pull ν)).obj D)) hb
          ((u : k) • AssociatorSystem.dualLastComp hl x y) ≫ o.hom.app D := by
  have hQR := S.good_tensor hQ hR
  have hPU := S.good_tensor hP hU
  have hZ := S.good_tensor hP hQR
  let v := S.value hZ
  let L := S.right hP hQR
  let T := S.lift hZ hPU (E.tmap (𝟙 P) μ)
  let wP (t : ℤ) := (S.value hP).obj t ⋙ pull (S.fst P ((E.tensor.obj Q).obj R))
  let i := prodTensorAssociator (wP r₁)
      ((S.value hQ).obj r₂ ⋙ pull (S.snd P ((E.tensor.obj Q).obj R) ≫ S.fst Q R))
      ((S.value hR).obj r₃ ⋙ pull (S.snd P ((E.tensor.obj Q).obj R) ≫ S.snd Q R)) ≪≫
    Functor.isoWhiskerLeft (prod.associator _ _ _) (Functor.isoWhiskerRight
      (NatIso.prod (Iso.refl (wP r₁)) ((S.left hQ hR).pullIso κ rfl rfl e)) (tensor _) ≪≫
        Functor.isoWhiskerLeft ((𝟭 _).prod (Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)))
          (L.iso hc).symm)
  let j : S.lastMid (R := R) μ P ⋙ v.obj a ≅ S.lastMid' μ P ⋙ v.obj a :=
    Functor.isoWhiskerLeft ((𝟭 _).prod (restrictFunctor (S.prop_pull μ))) (L.iso e') ≪≫
      Functor.isoWhiskerRight (NatIso.prod (Iso.refl (wP r₁)) ((S.lift hQR hU μ).pullIso κ rfl s))
        (tensor _) ≪≫
      (S.left hP hU).pullIso κ (S.tmap_id_fst μ P) (S.tmap_snd (𝟙 P) μ) e' ≪≫
      Functor.isoWhiskerLeft (Functor.uncurry.obj (restrictBifunctor _ _ S.prop_ext)) (T.iso a).symm
  let o := Functor.isoWhiskerLeft (restrictFunctor (S.prop_pull ν)) (T.iso b) ≪≫
    (S.lift hPU hW ν).pullIso κ rfl b
  obtain ⟨u, hu⟩ := hk.exists_hom_eq (v.obj a)
    (Functor.isoWhiskerRight (S.lastMidIso μ P).symm (v.obj a)) j
  refine ⟨u, i, o, fun {A B C D N} x y => ?_⟩
  have h₁ := pullMul_mul κ (φ := S.snd P ((E.tensor.obj Q).obj R)) rfl rfl rfl (S.left hQ hR)
    (S.lift hQR hU μ) e hm x
  have h₂ := pullMul_mul κ (S.tmap_id_fst μ P) (S.tmap_snd (𝟙 P) μ) (rfl : _ ≫ ν = _) (S.left hP hU)
    (S.lift hPU hW ν) e' hn y
  have h₃ := S.isRight hP hQR A (((restrictBifunctor _ _ S.prop_ext).obj B).obj C)
    ((restrictFunctor (S.prop_pull μ)).obj N) x hc e' hm (by omega)
  have h₄ := T.map_map (A := ((restrictBifunctor _ _ S.prop_ext).obj A).obj N)
    (B := (restrictFunctor (S.prop_pull ν)).obj D) y hn
  have hi : i.hom.app ((A, B), C) = ((α_ _ _ _).hom ≫ _ ◁
      ((S.left hQ hR).pullIso κ rfl rfl e).hom.app (B, C)) ≫
      (L.iso hc).inv.app (A, ((restrictBifunctor _ _ S.prop_ext).obj B).obj C) :=
    (congrArg (fun z => _ ≫ z ≫ _) (id_tensorHom _ _)).trans (Category.assoc _ _ _).symm
  have hj : j.hom.app (A, N) = (L.iso e').hom.app (A, (restrictFunctor (S.prop_pull μ)).obj N) ≫
      _ ◁ ((S.lift hQR hU μ).pullIso κ rfl s).hom.app N ≫
        ((S.left hP hU).pullIso κ (S.tmap_id_fst μ P) (S.tmap_snd (𝟙 P) μ) e').hom.app (A, N) ≫
          (T.iso a).inv.app _ :=
    congrArg (fun z => _ ≫ z ≫ _) (id_tensorHom _ _)
  have ho : o.hom.app D = (T.iso b).hom.app _ ≫ ((S.lift hPU hW ν).pullIso κ rfl b).hom.app D := rfl
  have key := v.map_comp_smul_comp_map (X := (S.triple' P Q R).obj ((A, B), C))
    (Y := (S.lastMid μ P).obj (A, N)) (Z := (restrictFunctor (S.prop_pull (E.tmap (𝟙 P) μ))).obj
      ((restrictFunctor (S.prop_pull ν)).obj D))
    (x.mapExactFunctor ((E.ext P _).obj A.obj)) ((S.lastMidIso μ P).inv.app (A, N)) (u : k)
    (y.mapExactFunctor (Φ.pull (E.tmap (𝟙 P) μ))) hl (r := c) (s := a) (t := b) (by omega) hn hb
  refine (congrArg₂ (fun p q => _ ≫ _ ◁ p ≫ q) h₁ h₂).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => i.hom.app ((A, B), C) ≫ z ≫ o.hom.app D) key)
  rw [whiskerLeft_comp, whiskerLeft_comp, h₃, h₄, hi, ho]
  have hα {x₀ x₁ x₂ x₃ x₄ x₅ : 𝒞 ((E.tensor.obj P).obj ((E.tensor.obj Q).obj R))} (a : x₀ ⟶ x₁)
      (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) (d : x₃ ⟶ x₄) (e : x₄ ⟶ x₅) :
      a ≫ (b ≫ c ≫ d) ≫ e = ((a ≫ b) ≫ c ≫ d) ≫ e := by
    simp only [Category.assoc]
  exact (hα _ _ _ _ _).trans (comp_replace_mid ((hu (A, N)).symm.trans hj))

end Last

end SystemValues

end SatakeTheory
