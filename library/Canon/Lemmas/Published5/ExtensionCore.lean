/-
Extension data from the multiplication of their part of degree one.
-/
import Canon.Lemmas.Published5.CompositeUnit
import Canon.Lemmas.Published5.GradedUnit
import Canon.TensorCat.Picard.BimodClass

/-!
# The core of extension data

The unit isomorphisms `c ⊙ x ≅ u c ⊠ x` and `x ⊙ c ≅ x ⊠ u c` of extension data are determined by the
isomorphisms `u (c ⊗ d) ≅ u c ⊠ u d` of degree one.

* `Published5.ExtensionCore`: extension data with these isomorphisms only.
* `Published5.ExtensionCore.lUnit`, `rUnit`: the unit constraints `e ⊠ x ≅ x` and `x ⊠ e ≅ x` for the
  image `e` of the unit object.
* `Published5.ExtensionCore.multL`, `multR`: the image of `c` as a multiple of `e`.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k]

/-- Extension data in which only the multiplication of the part of degree one is given for the unit.
`ExtensionData.ofCore` supplies the other unit isomorphisms. -/
structure ExtensionCore (C : FinTensorCat.{w, w, w + 1} k) (G : Type w) [Group G] where
  /-- The bimodule category of degree `g`. -/
  component (g : G) : FinBimodCat k C C
  /-- The product of two degrees. -/
  product {g h m : G} (p : g * h = m) :
    FinBimodCat.Composite (component g) (component h) (component m)
  /-- The associativity isomorphisms. -/
  assoc {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b) (q' : f * b = m) :
    BimodClass.AssocIso (product p) (product q) (product p') (product q')
  /-- The pentagon. -/
  pentagon {f g h l a b c d e m : G} (p₁ : f * g = a) (p₂ : g * h = b) (p₃ : h * l = c)
      (p₄ : a * h = d) (p₅ : f * b = d) (p₆ : b * l = e) (p₇ : g * c = e) (p₈ : d * l = m)
      (p₉ : a * c = m) (p₁₀ : f * e = m) (w : (component f).carrier) (x : (component g).carrier)
      (y : (component h).carrier) (z : (component l).carrier) :
    ((product p₈).functor.functor.map ((assoc p₁ p₄ p₂ p₅).iso w x y).hom).app z ≫
        ((assoc p₅ p₈ p₆ p₁₀).iso w (((product p₂).functor.functor.obj x).obj y) z).hom ≫
          ((product p₁₀).functor.functor.obj w).map ((assoc p₂ p₆ p₃ p₇).iso x y z).hom =
      ((assoc p₄ p₈ p₃ p₉).iso (((product p₁).functor.functor.obj w).obj x) y z).hom ≫
        ((assoc p₁ p₉ p₇ p₁₀).iso w x (((product p₃).functor.functor.obj y).obj z)).hom
  /-- The equivalence of `C` with the part of degree one. -/
  unit : FinBimodCat.regular C ⟶ component 1
  /-- It is an equivalence. -/
  unit_isEquivalence : unit.toFunctor.IsEquivalence
  /-- It carries the tensor product of `C` to the product of degree one. -/
  unitIso (c d : C.carrier) :
    unit.toFunctor.obj (c ⊗ d : C.carrier) ≅
      ((product (one_mul 1)).functor.functor.obj (unit.toFunctor.obj c)).obj
        (unit.toFunctor.obj d)
  /-- It does so as an equivalence of bimodule categories. -/
  isInducedIso_unitIso :
    (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).IsInducedIso (product (one_mul 1))
      unit unit unit unitIso

namespace ExtensionCore

variable {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G] (D : ExtensionCore C G)

/-- The product `x ⊠ y` of objects of degrees `g` and `h`, as a functor of two variables. -/
abbrev mul {g h m : G} (p : g * h = m) :
    (D.component g).carrier ⥤ (D.component h).carrier ⥤ (D.component m).carrier :=
  (D.product p).functor.functor

/-- The products of the components, as functors of two variables. -/
abbrev familyTensor : FamilyTensor fun g => (D.component g).carrier where
  mul := D.mul
  additive_right p x := ((D.product p).functor.isRightExactBilinear.1 x).1
  additive_left p y := ((D.product p).functor.isRightExactBilinear.2 y).1
  assoc p q p' q' := (D.assoc p q p' q').iso
  assoc_left p q p' q' x x' φ y z := by
    simpa using (D.assoc p q p' q').iso_naturality φ (𝟙 y) (𝟙 z)
  assoc_middle p q p' q' x y y' φ z := by
    simpa using (D.assoc p q p' q').iso_naturality (𝟙 x) φ (𝟙 z)
  assoc_right p q p' q' x y z z' φ := by
    simpa using (D.assoc p q p' q').iso_naturality (𝟙 x) (𝟙 y) φ
  pentagon := D.pentagon

/-- The unit of the products. -/
abbrev familyUnit : D.familyTensor.Unit where
  obj := D.unit.toFunctor.obj (𝟙_ C.carrier)
  iso := (D.unitIso (𝟙_ C.carrier) (𝟙_ C.carrier)).symm ≪≫
    D.unit.toFunctor.mapIso (λ_ (𝟙_ C.carrier) : _ ≅ 𝟙_ C.carrier)
  left g :=
    have := isEquivalence_unit_mul D.unit_isEquivalence (D.product (one_mul g))
    .ofFullyFaithful _
  right g :=
    have := isEquivalence_mul_unit D.unit_isEquivalence (D.product (mul_one g))
    .ofFullyFaithful _

/-- The image of the unit object in degree one. -/
abbrev one : (D.component 1).carrier := D.familyUnit.obj

/-- The left unit constraint. -/
abbrev lUnit {g : G} (x : (D.component g).carrier) : ((D.mul (one_mul g)).obj D.one).obj x ≅ x :=
  D.familyUnit.leftUnitor x

/-- The right unit constraint. -/
abbrev rUnit {g : G} (x : (D.component g).carrier) : ((D.mul (mul_one g)).obj x).obj D.one ≅ x :=
  D.familyUnit.rightUnitor x

/-- The left unit constraint commutes with the right action. -/
theorem leftUnitor_right {g : G} (x : (D.component g).carrier) (b : C.carrier) :
    (D.lUnit (x ⊙ᵣ b)).hom = δᵣ ((D.mul (one_mul g)).obj D.one) x b ≫ (D.lUnit x).hom ⊵ᵣ b := by
  apply (D.familyUnit.left g).map_injective
  have h := (D.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g)).iso_right D.one D.one x b
  have h' := (D.product (one_mul g)).isBimoduleBalanced.2.1 D.familyUnit.iso.hom x b
  rw [← cancel_mono (δᵣ ((D.mul (one_mul g)).obj D.one) x b), Functor.map_comp, Category.assoc,
    δᵣ_naturality_left, D.familyUnit.map_leftUnitor, D.familyUnit.map_leftUnitor, Category.assoc,
    h',
    MonoidalRightAction.comp_actionHomLeft, Iso.inv_comp_eq, ← reassoc_of% h,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
    MonoidalRightAction.id_actionHomLeft, Category.id_comp]

/-- The right unit constraint commutes with the left action. -/
theorem rightUnitor_left {g : G} (a : C.carrier) (x : (D.component g).carrier) :
    (D.rUnit (a ⊙ₗ x)).hom =
      δₗ ((D.mul (mul_one g)).flip.obj D.one) a x ≫ a ⊴ₗ (D.rUnit x).hom := by
  apply (D.familyUnit.right g).map_injective
  have h := (D.assoc (mul_one g) (mul_one g) (one_mul 1) (mul_one g)).iso_left a x D.one D.one
  have h' := (D.product (mul_one g)).isBimoduleBalanced.1 a x D.familyUnit.iso.hom
  have h₁ : ((D.mul (mul_one g)).flip.obj D.one).map (D.rUnit (a ⊙ₗ x)).hom = _ :=
    D.familyUnit.map_rightUnitor (a ⊙ₗ x)
  have h₂ : ((D.mul (mul_one g)).flip.obj D.one).map (D.rUnit x).hom = _ :=
    D.familyUnit.map_rightUnitor x
  rw [← cancel_mono (δₗ ((D.mul (mul_one g)).flip.obj D.one) a x), Functor.map_comp, Category.assoc,
    δₗ_naturality_right, h₁, h₂, Category.assoc]
  erw [h']
  rw [← reassoc_of% h, MonoidalLeftAction.actionHomRight_comp]
  rfl

/-- The equivalence of `C` with the part of degree one, as a functor. -/
abbrev emb : C.carrier ⥤ (D.component 1).carrier := D.unit.toFunctor

/-- It commutes with the left action. -/
def embLeft (a c : C.carrier) : D.emb.obj (a ⊗ c) ≅ a ⊙ₗ D.emb.obj c :=
  (Functor.LeftLinear.μₗIso D.unit.toFunctor a c).symm

/-- It commutes with the right action. -/
def embRight (c b : C.carrier) : D.emb.obj (c ⊗ b) ≅ D.emb.obj c ⊙ᵣ b :=
  (Functor.RightLinear.μᵣIso D.unit.toFunctor c b).symm

/-- It commutes with the products. -/
def embMul (c d : C.carrier) :
    D.emb.obj (c ⊗ d) ≅ ((D.mul (one_mul 1)).obj (D.emb.obj c)).obj (D.emb.obj d) :=
  D.unitIso c d

@[reassoc]
theorem embLeft_natural_left {a a' : C.carrier} (f : a ⟶ a') (c : C.carrier) :
    D.emb.map (f ▷ c) ≫ (D.embLeft a' c).hom = (D.embLeft a c).hom ≫ f ⊵ₗ D.emb.obj c :=
  δₗ_naturality_left D.unit.toFunctor f c

@[reassoc]
theorem embLeft_natural_right (a : C.carrier) {c c' : C.carrier} (f : c ⟶ c') :
    D.emb.map (a ◁ f) ≫ (D.embLeft a c').hom = (D.embLeft a c).hom ≫ a ⊴ₗ D.emb.map f :=
  δₗ_naturality_right D.unit.toFunctor a f

@[reassoc]
theorem embLeft_assoc (a b c : C.carrier) :
    (D.embLeft (a ⊗ b) c).hom ≫ (αₗ a b (D.emb.obj c)).hom =
      D.emb.map (α_ a b c).hom ≫ (D.embLeft a (b ⊗ c)).hom ≫ a ⊴ₗ (D.embLeft b c).hom :=
  δₗ_associativity D.unit.toFunctor a b c

@[reassoc]
theorem embRight_natural_left {c c' : C.carrier} (f : c ⟶ c') (b : C.carrier) :
    D.emb.map (f ▷ b) ≫ (D.embRight c' b).hom = (D.embRight c b).hom ≫ D.emb.map f ⊵ᵣ b :=
  δᵣ_naturality_left D.unit.toFunctor f b

@[reassoc]
theorem embRight_natural_right (c : C.carrier) {b b' : C.carrier} (f : b ⟶ b') :
    D.emb.map (c ◁ f) ≫ (D.embRight c b').hom = (D.embRight c b).hom ≫ D.emb.obj c ⊴ᵣ f :=
  δᵣ_naturality_right D.unit.toFunctor c f

@[reassoc]
theorem embRight_assoc (c a b : C.carrier) :
    (D.embRight c (a ⊗ b)).hom ≫ (αᵣ (D.emb.obj c) a b).hom =
      D.emb.map (α_ c a b).inv ≫ (D.embRight (c ⊗ a) b).hom ≫ (D.embRight c a).hom ⊵ᵣ b :=
  δᵣ_associativity D.unit.toFunctor c a b

@[reassoc]
theorem emb_middle (a c b : C.carrier) :
    D.emb.map (α_ a c b).hom ≫ (D.embLeft a (c ⊗ b)).hom ≫ a ⊴ₗ (D.embRight c b).hom =
      (D.embRight (a ⊗ c) b).hom ≫ (D.embLeft a c).hom ⊵ᵣ b ≫
        (BimoduleCategory.middleAssocIso a (D.emb.obj c) b).hom :=
  D.unit.middle a c b

@[reassoc]
theorem embMul_balancing (c b d : C.carrier) :
    D.emb.map (α_ c b d).hom ≫ (D.embMul c (b ⊗ d)).hom ≫
        ((D.mul (one_mul 1)).obj (D.emb.obj c)).map (D.embLeft b d).hom =
      (D.embMul (c ⊗ b) d).hom ≫ ((D.mul (one_mul 1)).map (D.embRight c b).hom).app (D.emb.obj d) ≫
        ((D.product (one_mul 1)).functor.balancing (D.emb.obj c) b (D.emb.obj d)).hom :=
  D.isInducedIso_unitIso.2.1 c b d

@[reassoc]
theorem embMul_left (a c d : C.carrier) :
    D.emb.map (α_ a c d).hom ≫ (D.embLeft a (c ⊗ d)).hom ≫ a ⊴ₗ (D.embMul c d).hom =
      (D.embMul (a ⊗ c) d).hom ≫ ((D.mul (one_mul 1)).map (D.embLeft a c).hom).app (D.emb.obj d) ≫
        δₗ ((D.mul (one_mul 1)).flip.obj (D.emb.obj d)) a (D.emb.obj c) :=
  D.isInducedIso_unitIso.2.2.1 a c d

@[reassoc]
theorem embMul_right (c d b : C.carrier) :
    D.emb.map (α_ c d b).inv ≫ (D.embRight (c ⊗ d) b).hom ≫ (D.embMul c d).hom ⊵ᵣ b =
      (D.embMul c (d ⊗ b)).hom ≫ ((D.mul (one_mul 1)).obj (D.emb.obj c)).map (D.embRight d b).hom ≫
        δᵣ ((D.mul (one_mul 1)).obj (D.emb.obj c)) (D.emb.obj d) b :=
  D.isInducedIso_unitIso.2.2.2 c d b

@[reassoc]
theorem embMul_natural_left {c c' : C.carrier} (f : c ⟶ c') (d : C.carrier) :
    D.emb.map (f ▷ d) ≫ (D.embMul c' d).hom =
      (D.embMul c d).hom ≫ ((D.mul (one_mul 1)).map (D.emb.map f)).app (D.emb.obj d) := by
  have h : D.emb.map (f ▷ d ≫ c' ◁ 𝟙 d) ≫ (D.embMul c' d).hom = (D.embMul c d).hom ≫
      ((D.mul (one_mul 1)).map (D.emb.map f)).app (D.emb.obj d) ≫
        ((D.mul (one_mul 1)).obj (D.emb.obj c')).map (D.emb.map (𝟙 d)) :=
    D.isInducedIso_unitIso.1 f (𝟙 d)
  simpa using h

@[reassoc]
theorem embMul_natural_right (c : C.carrier) {d d' : C.carrier} (f : d ⟶ d') :
    D.emb.map (c ◁ f) ≫ (D.embMul c d').hom =
      (D.embMul c d).hom ≫ ((D.mul (one_mul 1)).obj (D.emb.obj c)).map (D.emb.map f) := by
  have h : D.emb.map (𝟙 c ▷ d ≫ c ◁ f) ≫ (D.embMul c d').hom = (D.embMul c d).hom ≫
      ((D.mul (one_mul 1)).map (D.emb.map (𝟙 c))).app (D.emb.obj d) ≫
        ((D.mul (one_mul 1)).obj (D.emb.obj c)).map (D.emb.map f) :=
    D.isInducedIso_unitIso.1 (𝟙 c) f
  simpa using h

@[reassoc (attr := simp)]
theorem embMul_unit : (D.embMul (𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫ D.familyUnit.iso.hom =
    D.emb.map (λ_ (𝟙_ C.carrier)).hom :=
  (D.embMul _ _).hom_inv_id_assoc _

/-- The right unit constraint on the part of degree one. -/
@[reassoc]
theorem embMul_rightUnitor (c : C.carrier) :
    (D.embMul c (𝟙_ C.carrier)).hom ≫ (D.rUnit (D.emb.obj c)).hom = D.emb.map (ρ_ c).hom := by
  have h := D.embMul_left c (𝟙_ C.carrier) (𝟙_ C.carrier) =≫ c ⊴ₗ D.familyUnit.iso.hom
  have h₁ : (D.embLeft c (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)).hom ≫
      c ⊴ₗ (D.embMul (𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫ c ⊴ₗ D.familyUnit.iso.hom =
        D.emb.map (c ◁ (λ_ (𝟙_ C.carrier)).hom) ≫ (D.embLeft c (𝟙_ C.carrier)).hom := by
    rw [← MonoidalLeftAction.actionHomRight_comp, embLeft_natural_right]
    exact congrArg (fun t => (D.embLeft c _).hom ≫ c ⊴ₗ t) D.embMul_unit
  have h₂ : δₗ ((D.mul (one_mul 1)).flip.obj D.one) c D.one ≫ c ⊴ₗ D.familyUnit.iso.hom =
      (D.rUnit (c ⊙ₗ D.one)).hom :=
    ((D.rightUnitor_left c D.one).trans
      (congrArg (fun t => δₗ ((D.mul (one_mul 1)).flip.obj D.one) c D.one ≫ c ⊴ₗ t)
        D.familyUnit.rightUnitor_unit)).symm
  have h₃ : ((D.mul (one_mul 1)).map (D.embLeft c (𝟙_ C.carrier)).hom).app D.one ≫
      (D.rUnit (c ⊙ₗ D.one)).hom = (D.rUnit (D.emb.obj (c ⊗ 𝟙_ C.carrier))).hom ≫
        (D.embLeft c (𝟙_ C.carrier)).hom := D.familyUnit.rightUnitor_naturality _
  have h₄ : D.emb.map (α_ c (𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫
      D.emb.map (c ◁ (λ_ (𝟙_ C.carrier)).hom) = D.emb.map ((ρ_ c).hom ▷ 𝟙_ C.carrier) := by
    rw [← Functor.map_comp, MonoidalCategory.triangle]
  have h₅ : (D.embMul (c ⊗ 𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫
      (D.rUnit (D.emb.obj (c ⊗ 𝟙_ C.carrier))).hom = D.emb.map ((ρ_ c).hom ▷ 𝟙_ C.carrier) := by
    rw [← cancel_mono (D.embLeft c (𝟙_ C.carrier)).hom, ← h₄, Category.assoc, Category.assoc, ← h₁,
      ← h₃, ← h₂]
    simpa only [Category.assoc] using h.symm
  have h₆ : ((D.mul (one_mul 1)).map (D.emb.map (ρ_ c).hom)).app D.one ≫
      (D.rUnit (D.emb.obj c)).hom =
        (D.rUnit (D.emb.obj (c ⊗ 𝟙_ C.carrier))).hom ≫ D.emb.map (ρ_ c).hom :=
    D.familyUnit.rightUnitor_naturality _
  rw [← cancel_epi (D.emb.map ((ρ_ c).hom ▷ 𝟙_ C.carrier)), embMul_natural_left_assoc, h₆,
    reassoc_of% h₅]

/-- The value at `c`, as a multiple of the unit. -/
def multL (c : C.carrier) : D.emb.obj c ≅ c ⊙ₗ D.one :=
  D.emb.mapIso (ρ_ c).symm ≪≫ D.embLeft c (𝟙_ C.carrier)

/-- The value at `c`, as a multiple of the unit from the right. -/
def multR (c : C.carrier) : D.emb.obj c ≅ D.one ⊙ᵣ c :=
  D.emb.mapIso (λ_ c).symm ≪≫ D.embRight (𝟙_ C.carrier) c

@[reassoc]
theorem multL_natural {c c' : C.carrier} (f : c ⟶ c') :
    D.emb.map f ≫ (D.multL c').hom = (D.multL c).hom ≫ f ⊵ₗ D.one := by
  change D.emb.map f ≫ D.emb.map (ρ_ c').inv ≫ (D.embLeft c' (𝟙_ C.carrier)).hom =
    (D.emb.map (ρ_ c).inv ≫ (D.embLeft c (𝟙_ C.carrier)).hom) ≫ f ⊵ₗ D.emb.obj (𝟙_ C.carrier)
  rw [Category.assoc, ← D.embLeft_natural_left, ← D.emb.map_comp_assoc, ← D.emb.map_comp_assoc,
    rightUnitor_inv_naturality]

@[reassoc]
theorem multR_natural {c c' : C.carrier} (f : c ⟶ c') :
    D.emb.map f ≫ (D.multR c').hom = (D.multR c).hom ≫ D.one ⊴ᵣ f := by
  change D.emb.map f ≫ D.emb.map (λ_ c').inv ≫ (D.embRight (𝟙_ C.carrier) c').hom =
    (D.emb.map (λ_ c).inv ≫ (D.embRight (𝟙_ C.carrier) c).hom) ≫ D.emb.obj (𝟙_ C.carrier) ⊴ᵣ f
  rw [Category.assoc, ← D.embRight_natural_right, ← D.emb.map_comp_assoc, ← D.emb.map_comp_assoc,
    leftUnitor_inv_naturality]

@[reassoc]
theorem multL_tensor (c b : C.carrier) :
    (D.multL (c ⊗ b)).hom ≫ (αₗ c b D.one).hom = (D.embLeft c b).hom ≫ c ⊴ₗ (D.multL b).hom := by
  change (D.emb.map (ρ_ (c ⊗ b)).inv ≫ (D.embLeft (c ⊗ b) (𝟙_ C.carrier)).hom) ≫
      (αₗ c b D.one).hom =
    (D.embLeft c b).hom ≫ c ⊴ₗ (D.emb.map (ρ_ b).inv ≫ (D.embLeft b (𝟙_ C.carrier)).hom)
  rw [Category.assoc, D.embLeft_assoc, MonoidalLeftAction.actionHomRight_comp,
    ← D.embLeft_natural_right_assoc, ← D.emb.map_comp_assoc]
  simp

@[reassoc]
theorem multR_tensor (c b : C.carrier) :
    (D.multR (c ⊗ b)).hom ≫ (αᵣ D.one c b).hom = (D.embRight c b).hom ≫ (D.multR c).hom ⊵ᵣ b := by
  change (D.emb.map (λ_ (c ⊗ b)).inv ≫ (D.embRight (𝟙_ C.carrier) (c ⊗ b)).hom) ≫
      (αᵣ D.one c b).hom =
    (D.embRight c b).hom ≫ (D.emb.map (λ_ c).inv ≫ (D.embRight (𝟙_ C.carrier) c).hom) ⊵ᵣ b
  rw [Category.assoc, D.embRight_assoc, MonoidalRightAction.comp_actionHomLeft,
    ← D.embRight_natural_left_assoc, ← D.emb.map_comp_assoc]
  simp

@[reassoc]
theorem multL_middle (c b : C.carrier) :
    (D.embRight c b).hom ≫ (D.multL c).hom ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso c D.one b).hom =
      (D.embLeft c b).hom ≫ c ⊴ₗ (D.multR b).hom := by
  change (D.embRight c b).hom ≫ (D.emb.map (ρ_ c).inv ≫ (D.embLeft c (𝟙_ C.carrier)).hom) ⊵ᵣ b ≫ _ =
    (D.embLeft c b).hom ≫ c ⊴ₗ (D.emb.map (λ_ b).inv ≫ (D.embRight (𝟙_ C.carrier) b).hom)
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, ← D.embRight_natural_left_assoc,
    ← D.emb_middle, MonoidalLeftAction.actionHomRight_comp, ← D.embLeft_natural_right_assoc,
    ← D.emb.map_comp_assoc]
  simp

/-- The two ways from the value at `b` to the right multiple of the unit. -/
theorem multL_unit (b : C.carrier) :
    ((D.mul (one_mul 1)).obj D.one).map (D.multR b).hom ≫
        δᵣ ((D.mul (one_mul 1)).obj D.one) D.one b ≫ D.familyUnit.iso.hom ⊵ᵣ b =
      ((D.mul (one_mul 1)).obj D.one).map (D.multL b).hom ≫
        ((D.product (one_mul 1)).functor.balancing D.one b D.one).inv ≫
          (D.rUnit (D.one ⊙ᵣ b)).hom := by
  have h₁ : (D.embMul (𝟙_ C.carrier) b).hom ≫ ((D.mul (one_mul 1)).obj D.one).map (D.multR b).hom ≫
      δᵣ ((D.mul (one_mul 1)).obj D.one) D.one b ≫ D.familyUnit.iso.hom ⊵ᵣ b =
        (D.embRight (𝟙_ C.carrier) b).hom := by
    change (D.embMul (𝟙_ C.carrier) b).hom ≫ ((D.mul (one_mul 1)).obj D.one).map
      (D.emb.map (λ_ b).inv ≫ (D.embRight (𝟙_ C.carrier) b).hom) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, ← D.embMul_natural_right_assoc, ← D.embMul_right_assoc,
      ← MonoidalRightAction.comp_actionHomLeft]
    erw [D.embMul_unit]
    rw [← D.embRight_natural_left, ← D.emb.map_comp_assoc, ← D.emb.map_comp_assoc]
    simp
  have h₂ : (D.embMul (𝟙_ C.carrier) b).hom ≫ ((D.mul (one_mul 1)).obj D.one).map (D.multL b).hom ≫
      ((D.product (one_mul 1)).functor.balancing D.one b D.one).inv ≫ (D.rUnit (D.one ⊙ᵣ b)).hom =
        (D.embRight (𝟙_ C.carrier) b).hom := by
    change (D.embMul (𝟙_ C.carrier) b).hom ≫ ((D.mul (one_mul 1)).obj D.one).map
      (D.emb.map (ρ_ b).inv ≫ (D.embLeft b (𝟙_ C.carrier)).hom) ≫ _ = _
    have h : (D.embMul (𝟙_ C.carrier) (b ⊗ 𝟙_ C.carrier)).hom ≫
        ((D.mul (one_mul 1)).obj D.one).map (D.embLeft b (𝟙_ C.carrier)).hom ≫
          ((D.product (one_mul 1)).functor.balancing D.one b D.one).inv =
        D.emb.map (α_ (𝟙_ C.carrier) b (𝟙_ C.carrier)).inv ≫
          (D.embMul (𝟙_ C.carrier ⊗ b) (𝟙_ C.carrier)).hom ≫
            ((D.mul (one_mul 1)).map (D.embRight (𝟙_ C.carrier) b).hom).app D.one := by
      rw [← cancel_mono ((D.product (one_mul 1)).functor.balancing D.one b D.one).hom,
        ← cancel_epi (D.emb.map (α_ (𝟙_ C.carrier) b (𝟙_ C.carrier)).hom)]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← D.emb.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact D.embMul_balancing (𝟙_ C.carrier) b (𝟙_ C.carrier)
    have h' : ((D.mul (one_mul 1)).map (D.embRight (𝟙_ C.carrier) b).hom).app D.one ≫
        (D.rUnit (D.one ⊙ᵣ b)).hom = (D.rUnit (D.emb.obj (𝟙_ C.carrier ⊗ b))).hom ≫
          (D.embRight (𝟙_ C.carrier) b).hom := D.familyUnit.rightUnitor_naturality _
    rw [Functor.map_comp, Category.assoc, ← D.embMul_natural_right_assoc, reassoc_of% h, h',
      D.embMul_rightUnitor_assoc, ← D.emb.map_comp_assoc, ← D.emb.map_comp_assoc]
    simp
  rw [← cancel_epi (D.embMul (𝟙_ C.carrier) b).hom, h₁, h₂]

end ExtensionCore

end Published5

end
