/-
A retraction generator of the functors over the centre of a multifusion category.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Connected
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Generator

/-!
# A generator of the functors over the centre of a multifusion category

Let `X` be a finite split semisimple family of a rigid linear monoidal category `D`, `U` a
decomposition of its unit object with idempotents `e j` and `P : Z(D) ⥤ Z(C)` a monoidal functor.
Let `m`, `m'` be objects of `D` with `s : 𝟙 ⟶ m' ⊗ m` and `r : m' ⊗ m ⟶ 𝟙` such that
`s ≫ (m' · e j) ▷ m ≫ r = 𝟙` for all `j`. Then the evaluation at `m` and the functor
`x ↦ P (J (x ⊗ m'))`, with `J` the induction, form a retraction generator of the functors over
the centre.

* `TensorCat.ModFunctor.shiftValue`: the isomorphism `G (W ⊗ m) ≅ G m ⊗ P W` at central `W`;
* `TensorCat.ModFunctor.freeShift`: the functor `x ↦ P (J (x ⊗ m'))` over the centre;
* `TensorCat.ModFunctor.shiftRetractGenerator`: the retraction generator.
-/

universe w w' v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory DrinfeldCenter MonoidalLeftAction
open CategoryTheory.Semisimple
open Functor.LaxMonoidal Functor.OplaxMonoidal
open MoritaCentre (indCenter indFunctor indMap thetaHom diagCounit)
open CenterInduction (IsSplitSemisimple inductionUnit adjHom indObj)

namespace ModFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  {k : Type w} [Ring k] [Linear k C] [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Monoidal]

/-- The value of a functor over the centre at a multiple of `m` by a central object, with the
value at `m` on the left. -/
def shiftValue (G : ModFunctor k P) (m : D) (W : DrinfeldCenter D) :
    G.toFunctor.obj ((forget D).obj W ⊗ m) ≅ G.toFunctor.obj m ⊗ (value P).obj W :=
  (G.iso W m).symm ≪≫ swap P W (G.toFunctor.obj m)

omit [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D] in
/-- The forward map of the isomorphism `G (W ⊗ m) ≅ G m ⊗ P W`. -/
theorem shiftValue_hom (G : ModFunctor k P) (m : D) (W : DrinfeldCenter D) :
    (shiftValue G m W).hom = (G.iso W m).inv ≫ (swap P W (G.toFunctor.obj m)).hom := rfl

omit [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D] in
/-- The isomorphism `G (W ⊗ m) ≅ G m ⊗ P W` is natural in `W`. -/
@[reassoc]
theorem shiftValue_naturality (G : ModFunctor k P) (m : D) {W W' : DrinfeldCenter D}
    (f : W ⟶ W') :
    G.toFunctor.map ((forget D).map f ▷ m) ≫ (shiftValue G m W').hom =
      (shiftValue G m W).hom ≫ G.toFunctor.obj m ◁ (value P).map f := by
  rw [shiftValue_hom, shiftValue_hom, Category.assoc, ← swap_naturality_left,
    ← cancel_epi (G.iso W m).hom, ← reassoc_of% G.iso_naturality_left f m, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- Morphisms commute with the isomorphisms `G (W ⊗ m) ≅ G m ⊗ P W`. -/
@[reassoc]
theorem shiftValue_app {G G' : ModFunctor k P} (f : G ⟶ G') (m : D) (W : DrinfeldCenter D) :
    app f ((forget D).obj W ⊗ m) ≫ (shiftValue G' m W).hom =
      (shiftValue G m W).hom ≫ app f m ▷ (value P).obj W := by
  rw [shiftValue_hom, shiftValue_hom, Category.assoc, ← swap_naturality_right,
    ← cancel_epi (G.iso W m).hom, ← app_comm_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D]
  [MonoidalLinear k D] in
/-- The isomorphism at a product of central objects. -/
theorem shiftValue_tensor (G : ModFunctor k P) (m : D) (Z W : DrinfeldCenter D) :
    (G.iso Z ((forget D).obj W ⊗ m)).hom ≫ G.toFunctor.map (forgetAssoc Z W m).inv ≫
        (shiftValue G m (Z ⊗ W)).hom =
      (value P).obj Z ◁ (shiftValue G m W).hom ≫ (α_ _ _ _).inv ≫
        (swap P Z (G.toFunctor.obj m)).hom ▷ (value P).obj W ≫ (α_ _ _ _).hom ≫
          G.toFunctor.obj m ◁ μ (value P) Z W := by
  rw [shiftValue_hom, shiftValue_hom,
    ← cancel_epi ((α_ _ _ _).hom ≫ (value P).obj Z ◁ (G.iso W m).hom)]
  calc _ = ((α_ _ _ _).hom ≫ (value P).obj Z ◁ (G.iso W m).hom ≫
          (G.iso Z ((forget D).obj W ⊗ m)).hom) ≫ G.toFunctor.map (forgetAssoc Z W m).inv ≫
          (G.iso (Z ⊗ W) m).inv ≫ (swap P (Z ⊗ W) (G.toFunctor.obj m)).hom := by
        simp only [Category.assoc]
    _ = μ (value P) Z W ▷ G.toFunctor.obj m ≫
          (swap P (Z ⊗ W) (G.toFunctor.obj m)).hom := by
        rw [← G.iso_assoc Z W m]
        simp only [Category.assoc, ← G.toFunctor.map_comp_assoc, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [swap_tensor_left]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          whiskerLeft_hom_inv_assoc]

set_option backward.isDefEq.respectTransparency false in
omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The isomorphism `G (W ⊗ m) ≅ G m ⊗ P W` commutes with the action. -/
theorem shiftValue_action (c : C) (G : ModFunctor k P) (m : D) (W : DrinfeldCenter D) :
    c ◁ (shiftValue G m W).hom ≫ (α_ c (G.toFunctor.obj m) ((value P).obj W)).inv =
      (shiftValue (c ⊙ₗ G) m W).hom := by
  rw [shiftValue_hom, shiftValue_hom, Iso.eq_inv_comp, action_iso_hom]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  change _ = (swap P W (c ⊗ G.toFunctor.obj m)).hom
  rw [swap_tensor_right]

variable [RigidCategory D] [HasFiniteBiproducts D]
variable {ι : Type w'} [Fintype ι] {X : ι → D} (X' : ι → D) [∀ i, ExactPairing (X i) (X' i)]
variable (h : IsSplitSemisimple k X)

/-- `thetaHom` followed by the inverse of a reassociation, as an isomorphism. -/
def shiftTheta (Z : DrinfeldCenter D) (x m' : D) :
    Z ⊗ indCenter X' h (x ⊗ m') ≅ indCenter X' h (((forget D).obj Z ⊗ x) ⊗ m') :=
  (@asIso _ _ _ _ (thetaHom X' h Z (x ⊗ m'))
      (MoritaCentre.isIso_thetaHom X' h Z (x ⊗ m'))).symm ≪≫
    (indFunctor X' h).mapIso (α_ ((forget D).obj Z) x m').symm

/-- The isomorphism `Z ⊗ J (x ⊗ m') ≅ J ((Z ⊗ x) ⊗ m')` after `thetaHom` is the induction of
the reassociation. -/
theorem thetaHom_shiftTheta (Z : DrinfeldCenter D) (x m' : D) :
    thetaHom X' h Z (x ⊗ m') ≫ (shiftTheta X' h Z x m').hom =
      indMap X' h (α_ ((forget D).obj Z) x m').inv :=
  haveI := MoritaCentre.isIso_thetaHom X' h Z (x ⊗ m')
  IsIso.hom_inv_id_assoc (thetaHom X' h Z (x ⊗ m')) _

/-- The unit of the induction, into the object underlying the induced central object. -/
def centreUnit (V : D) : V ⟶ (forget D).obj (indCenter X' h V) :=
  inductionUnit X' V h

/-- The unit is natural. -/
@[reassoc]
theorem centreUnit_naturality {V V' : D} (f : V ⟶ V') :
    centreUnit X' h V ≫ (forget D).map (indMap X' h f) = f ≫ centreUnit X' h V' :=
  MoritaCentre.inductionUnit_indMap X' h f

/-- Restriction along the units of the isomorphism `Z ⊗ J (x ⊗ m') ≅ J ((Z ⊗ x) ⊗ m')`. -/
theorem centreUnit_shiftTheta (Z : DrinfeldCenter D) (x m' : D) :
    (forget D).obj Z ◁ centreUnit X' h (x ⊗ m') ≫ (forget D).map (shiftTheta X' h Z x m').hom =
      (α_ ((forget D).obj Z) x m').inv ≫ centreUnit X' h (((forget D).obj Z ⊗ x) ⊗ m') := by
  rw [← centreUnit_naturality, ← thetaHom_shiftTheta]
  exact (MoritaCentre.inductionUnit_thetaHom_comp X' h Z (x ⊗ m') _).symm

/-- Induced morphisms compose. -/
theorem indMap_comp_indMap {V V' V'' : D} (f : V ⟶ V') (g : V' ⟶ V'') :
    indMap X' h f ≫ indMap X' h g = indMap X' h (f ≫ g) :=
  ((indFunctor X' h).map_comp f g).symm

/-- The isomorphism `Z ⊗ J (x ⊗ m') ≅ J ((Z ⊗ x) ⊗ m')` is natural in `Z`. -/
theorem shiftTheta_naturality_left {Z Z' : DrinfeldCenter D} (f : Z ⟶ Z') (x m' : D) :
    f ▷ indCenter X' h (x ⊗ m') ≫ (shiftTheta X' h Z' x m').hom =
      (shiftTheta X' h Z x m').hom ≫ indMap X' h ((forget D).map f ▷ x ▷ m') := by
  have := MoritaCentre.isIso_thetaHom X' h Z (x ⊗ m')
  rw [← cancel_epi (thetaHom X' h Z (x ⊗ m')),
    ← reassoc_of% MoritaCentre.thetaHom_naturality_left X' h f (x ⊗ m'), thetaHom_shiftTheta,
    reassoc_of% thetaHom_shiftTheta X' h Z x m', indMap_comp_indMap, indMap_comp_indMap,
    associator_inv_naturality_left]

/-- The isomorphism `Z ⊗ J (x ⊗ m') ≅ J ((Z ⊗ x) ⊗ m')` is natural in `x`. -/
theorem shiftTheta_naturality_right (Z : DrinfeldCenter D) {x x' : D} (g : x ⟶ x') (m' : D) :
    Z ◁ indMap X' h (g ▷ m') ≫ (shiftTheta X' h Z x' m').hom =
      (shiftTheta X' h Z x m').hom ≫ indMap X' h (((forget D).obj Z ◁ g) ▷ m') := by
  have := MoritaCentre.isIso_thetaHom X' h Z (x ⊗ m')
  rw [← cancel_epi (thetaHom X' h Z (x ⊗ m')),
    ← reassoc_of% MoritaCentre.thetaHom_naturality_right X' h Z (g ▷ m'), thetaHom_shiftTheta,
    reassoc_of% thetaHom_shiftTheta X' h Z x m', indMap_comp_indMap, indMap_comp_indMap,
    associator_inv_naturality_middle]

/-- The isomorphism `Z ⊗ J (x ⊗ m') ≅ J ((Z ⊗ x) ⊗ m')` at a product. -/
theorem shiftTheta_tensor (Z Z' : DrinfeldCenter D) (x m' : D) :
    (shiftTheta X' h (Z ⊗ Z') x m').hom ≫ indMap X' h ((forgetAssoc Z Z' x).hom ▷ m') =
      (α_ Z Z' (indCenter X' h (x ⊗ m'))).hom ≫ Z ◁ (shiftTheta X' h Z' x m').hom ≫
        (shiftTheta X' h Z ((forget D).obj Z' ⊗ x) m').hom := by
  have := MoritaCentre.isIso_thetaHom X' h (Z ⊗ Z') (x ⊗ m')
  have key : ∀ {A B : DrinfeldCenter D} (a : A ⟶ B) {K K' L L' : DrinfeldCenter D}
      (b : B ⟶ Z ⊗ K) (c : K ⟶ Z' ⊗ L) (d : Z' ⊗ L ⟶ K') (e : Z ⊗ K' ⟶ L') (q : B ⟶ L'),
      b ≫ Z ◁ (c ≫ d) ≫ e = q →
        (a ≫ b ≫ Z ◁ c ≫ (α_ Z Z' L).inv) ≫ (α_ Z Z' L).hom ≫ Z ◁ d ≫ e = a ≫ q := by
    rintro _ _ a _ _ _ _ b c d e _ rfl
    simp
  have h1 : thetaHom X' h Z ((forget D).obj Z' ⊗ x ⊗ m') ≫
      Z ◁ (thetaHom X' h Z' (x ⊗ m') ≫ (shiftTheta X' h Z' x m').hom) ≫
        (shiftTheta X' h Z ((forget D).obj Z' ⊗ x) m').hom =
      indMap X' h ((forget D).obj Z ◁ (α_ ((forget D).obj Z') x m').inv ≫
        (α_ ((forget D).obj Z) ((forget D).obj Z' ⊗ x) m').inv) := by
    rw [thetaHom_shiftTheta, ← reassoc_of% MoritaCentre.thetaHom_naturality_right X' h Z
      (α_ ((forget D).obj Z') x m').inv, thetaHom_shiftTheta, indMap_comp_indMap]
  rw [← cancel_epi (thetaHom X' h (Z ⊗ Z') (x ⊗ m')), reassoc_of% thetaHom_shiftTheta X' h]
  refine (indMap_comp_indMap X' h _ _).trans (Eq.trans ?_
    ((congrArg (fun t => t ≫ _) (MoritaCentre.thetaHom_tensor X' h Z Z' (x ⊗ m'))).trans
      ((key _ _ _ _ _ _ h1).trans (indMap_comp_indMap X' h _ _))).symm)
  refine congrArg (indMap X' h) ?_
  change (α_ ((forget D).obj Z ⊗ (forget D).obj Z') x m').inv ≫
      (α_ ((forget D).obj Z) ((forget D).obj Z') x).hom ▷ m' = _
  monoidal

/-- The isomorphism `Z ⊗ J (x ⊗ m') ≅ J ((Z ⊗ x) ⊗ m')` at the unit. -/
theorem shiftTheta_unit (x m' : D) :
    (shiftTheta X' h (𝟙_ (DrinfeldCenter D)) x m').hom ≫
        indMap X' h ((forgetUnitor x).hom ▷ m') =
      (λ_ (indCenter X' h (x ⊗ m'))).hom := by
  have := MoritaCentre.isIso_thetaHom X' h (𝟙_ (DrinfeldCenter D)) (x ⊗ m')
  rw [← cancel_epi (thetaHom X' h (𝟙_ (DrinfeldCenter D)) (x ⊗ m')),
    reassoc_of% thetaHom_shiftTheta X' h, MoritaCentre.thetaHom_unit]
  refine (indMap_comp_indMap X' h _ _).trans (Eq.trans ?_
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))).symm)
  refine congrArg (indMap X' h) ?_
  change (α_ (𝟙_ D) x m').inv ≫ (λ_ x).hom ▷ m' = _
  monoidal

variable (U : Decomposition X (𝟙_ D))

/-- The counit of the induction, out of the object underlying the induced central object. -/
def centreCounit (V : D) : (forget D).obj (indCenter X' h V) ⟶ V :=
  diagCounit X' U V

/-- The counit is natural. -/
@[reassoc]
theorem centreCounit_naturality {V V' : D} (f : V ⟶ V') :
    (forget D).map (indMap X' h f) ≫ centreCounit X' h U V' = centreCounit X' h U V ≫ f :=
  MoritaCentre.diagCounit_naturality X' h U f

/-- The isomorphism `Z ⊗ J (x ⊗ m') ≅ J ((Z ⊗ x) ⊗ m')` commutes with the counits. -/
theorem shiftTheta_centreCounit (Z : DrinfeldCenter D) (x m' : D) :
    (forget D).map (shiftTheta X' h Z x m').hom ≫
        centreCounit X' h U (((forget D).obj Z ⊗ x) ⊗ m') =
      (forget D).obj Z ◁ centreCounit X' h U (x ⊗ m') ≫ (α_ ((forget D).obj Z) x m').inv := by
  have : IsIso (thetaHom X' h Z (x ⊗ m')) := MoritaCentre.isIso_thetaHom X' h Z (x ⊗ m')
  have hθ : (forget D).map (thetaHom X' h Z (x ⊗ m')) ≫
      (forget D).obj Z ◁ centreCounit X' h U (x ⊗ m') =
        centreCounit X' h U ((forget D).obj Z ⊗ x ⊗ m') :=
    MoritaCentre.adjHom_whiskerLeft_diagCounit X' h U (x ⊗ m') (show Center D from Z).2
      (show Center D from Z ⊗ indCenter X' h (x ⊗ m')).2
      (MoritaCentre.tensor_indCenter_β X' h Z (x ⊗ m'))
  refine (cancel_epi ((forget D).map (thetaHom X' h Z (x ⊗ m')))).1 ?_
  rw [← Functor.map_comp_assoc, thetaHom_shiftTheta, centreCounit_naturality, ← hθ]
  exact Category.assoc _ _ _

variable (m m' : D)

section Free

variable [P.Additive] [P.Linear k]

/-- The functor `x ↦ P (J (x ⊗ m'))` over the centre. -/
def freeShift : ModFunctor k P where
  toFunctor := tensorRight m' ⋙ indFunctor X' h ⋙ value P
  additive :=
    have : (indFunctor X' h).Additive := ⟨fun {_ _ f g} => MoritaCentre.indMap_add X' h f g⟩
    inferInstance
  linear :=
    have : (indFunctor X' h).Additive := ⟨fun {_ _ f g} => MoritaCentre.indMap_add X' h f g⟩
    have : (indFunctor X' h).Linear k := ⟨fun f c => MoritaCentre.indMap_smul X' h c f⟩
    inferInstance
  iso Z x := Functor.Monoidal.μIso (value P) Z (indCenter X' h (x ⊗ m')) ≪≫
    (value P).mapIso (shiftTheta X' h Z x m')
  iso_naturality_left {Z Z'} f x := by
    change (value P).map f ▷ (value P).obj (indCenter X' h (x ⊗ m')) ≫
        μ (value P) Z' _ ≫ (value P).map (shiftTheta X' h Z' x m').hom =
      (μ (value P) Z _ ≫ (value P).map (shiftTheta X' h Z x m').hom) ≫
        (value P).map (indMap X' h ((forget D).map f ▷ x ▷ m'))
    rw [μ_natural_left_assoc, ← Functor.map_comp, shiftTheta_naturality_left, Functor.map_comp,
      Category.assoc]
  iso_naturality_right Z {x x'} f := by
    change (value P).obj Z ◁ (value P).map (indMap X' h (f ▷ m')) ≫
        μ (value P) Z _ ≫ (value P).map (shiftTheta X' h Z x' m').hom =
      (μ (value P) Z _ ≫ (value P).map (shiftTheta X' h Z x m').hom) ≫
        (value P).map (indMap X' h (((forget D).obj Z ◁ f) ▷ m'))
    rw [μ_natural_right_assoc, ← Functor.map_comp, shiftTheta_naturality_right, Functor.map_comp,
      Category.assoc]
  iso_assoc Z Z' x := by
    change μ (value P) Z Z' ▷ (value P).obj (indCenter X' h (x ⊗ m')) ≫
        (μ (value P) (Z ⊗ Z') _ ≫ (value P).map (shiftTheta X' h (Z ⊗ Z') x m').hom) ≫
          (value P).map (indMap X' h ((forgetAssoc Z Z' x).hom ▷ m')) =
      (α_ _ _ _).hom ≫ (value P).obj Z ◁ (μ (value P) Z' _ ≫
          (value P).map (shiftTheta X' h Z' x m').hom) ≫
        μ (value P) Z _ ≫ (value P).map (shiftTheta X' h Z ((forget D).obj Z' ⊗ x) m').hom
    rw [Category.assoc, ← Functor.map_comp, shiftTheta_tensor, Functor.map_comp, Functor.map_comp,
      Functor.LaxMonoidal.associativity_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      μ_natural_right_assoc]
  iso_unit x := by
    change ε (value P) ▷ (value P).obj (indCenter X' h (x ⊗ m')) ≫
        (μ (value P) _ _ ≫ (value P).map (shiftTheta X' h (𝟙_ _) x m').hom) ≫
          (value P).map (indMap X' h ((forgetUnitor x).hom ▷ m')) =
      (λ_ ((value P).obj (indCenter X' h (x ⊗ m')))).hom
    rw [Category.assoc, ← Functor.map_comp, shiftTheta_unit, ← Functor.LaxMonoidal.left_unitality]

/-- The components of the action of the free functor. -/
theorem freeShift_iso_hom (Z : DrinfeldCenter D) (x : D) :
    ((freeShift (P := P) X' h m').iso Z x).hom =
      μ (value P) Z (indCenter X' h (x ⊗ m')) ≫
        (value P).map (shiftTheta X' h Z x m').hom := rfl

variable (s : 𝟙_ D ⟶ m' ⊗ m) (r : m' ⊗ m ⟶ 𝟙_ D)

/-- The morphism of `D` under the inclusion into the free functor. -/
def shiftUnit (x : D) :
    x ⟶ (forget D).obj (indCenter X' h (x ⊗ m')) ⊗ m :=
  (ρ_ x).inv ≫ x ◁ s ≫ (α_ x m' m).inv ≫ centreUnit X' h (x ⊗ m') ▷ m

/-- The morphism of `D` under the projection from the free functor. -/
def shiftCounit (x : D) :
    (forget D).obj (indCenter X' h (x ⊗ m')) ⊗ m ⟶ x :=
  centreCounit X' h U (x ⊗ m') ▷ m ≫ (α_ x m' m).hom ≫ x ◁ r ≫ (ρ_ x).hom

/-- The unit is natural. -/
theorem shiftUnit_naturality {x y : D} (g : x ⟶ y) :
    g ≫ shiftUnit X' h m m' s y =
      shiftUnit X' h m m' s x ≫ (forget D).map (indMap X' h (g ▷ m')) ▷ m := by
  calc g ≫ shiftUnit X' h m m' s y
      = ((ρ_ x).inv ≫ x ◁ s ≫ (α_ x m' m).inv) ≫
          (g ▷ m' ≫ centreUnit X' h (y ⊗ m')) ▷ m := by
        simp only [shiftUnit, Category.assoc, comp_whiskerRight]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc]
    _ = _ := by
        rw [← centreUnit_naturality, comp_whiskerRight]
        simp only [shiftUnit, Category.assoc]

/-- The counit is natural. -/
theorem shiftCounit_naturality {x y : D} (g : x ⟶ y) :
    (forget D).map (indMap X' h (g ▷ m')) ▷ m ≫ shiftCounit X' h U m m' r y =
      shiftCounit X' h U m m' r x ≫ g := by
  simp only [shiftCounit, Category.assoc]
  rw [← comp_whiskerRight_assoc, centreCounit_naturality, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The unit commutes with tensoring by a central object. -/
theorem shiftUnit_theta (Z : DrinfeldCenter D) (x : D) :
    (forget D).obj Z ◁ shiftUnit X' h m m' s x ≫ (forgetAssoc Z _ m).inv ≫
        (forget D).map (shiftTheta X' h Z x m').hom ▷ m =
      shiftUnit X' h m m' s ((forget D).obj Z ⊗ x) := by
  have gen : ∀ {T U' E : D} (a : x ⟶ (x ⊗ m') ⊗ m) (b : x ⊗ m' ⟶ U') (c : T ⊗ U' ⟶ E),
      T ◁ (a ≫ b ▷ m) ≫ (α_ T U' m).inv ≫ c ▷ m =
        T ◁ a ≫ (α_ T (x ⊗ m') m).inv ≫ (T ◁ b ≫ c) ▷ m := by
    intros
    monoidal
  have hu : shiftUnit X' h m m' s x =
      ((ρ_ x).inv ≫ x ◁ s ≫ (α_ x m' m).inv) ≫ centreUnit X' h (x ⊗ m') ▷ m := by
    simp only [shiftUnit, Category.assoc]
  calc _ = (forget D).obj Z ◁ ((ρ_ x).inv ≫ x ◁ s ≫ (α_ x m' m).inv) ≫
          (α_ ((forget D).obj Z) (x ⊗ m') m).inv ≫
          ((forget D).obj Z ◁ centreUnit X' h (x ⊗ m') ≫
            (forget D).map (shiftTheta X' h Z x m').hom) ▷ m := by
        rw [hu]
        exact gen _ _ _
    _ = _ := by
        rw [centreUnit_shiftTheta, comp_whiskerRight]
        simp only [shiftUnit]
        monoidal

/-- The counit commutes with tensoring by a central object. -/
theorem shiftCounit_theta (Z : DrinfeldCenter D) (x : D) :
    (forgetAssoc Z _ m).inv ≫
        (forget D).map (shiftTheta X' h Z x m').hom ▷ m ≫
          shiftCounit X' h U m m' r ((forget D).obj Z ⊗ x) =
      (forget D).obj Z ◁ shiftCounit X' h U m m' r x := by
  calc _ = (forgetAssoc Z _ m).inv ≫ ((forget D).map (shiftTheta X' h Z x m').hom ≫
          centreCounit X' h U (((forget D).obj Z ⊗ x) ⊗ m')) ▷ m ≫
          (α_ ((forget D).obj Z ⊗ x) m' m).hom ≫ ((forget D).obj Z ⊗ x) ◁ r ≫ (ρ_ _).hom :=
        congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (comp_whiskerRight _ _ m).symm))
    _ = _ := by
        rw [shiftTheta_centreCounit]
        change (α_ ((forget D).obj Z) ((forget D).obj (indCenter X' h (x ⊗ m'))) m).inv ≫ _ = _
        simp only [shiftCounit]
        monoidal

variable (hr : ∀ j, s ≫ unitRightMul (U.π j ≫ U.ι j) m' ▷ m ≫ r = 𝟙 _)

include hr in
/-- The unit followed by the counit is the identity. -/
theorem shiftUnit_shiftCounit (x : D) :
    shiftUnit X' h m m' s x ≫ shiftCounit X' h U m m' r x = 𝟙 x := by
  have hsum : ∑ j, U.π j ≫ U.ι j = 𝟙 (𝟙_ D) := U.total
  have hj : ∀ j, (ρ_ x).inv ≫ x ◁ s ≫ (α_ x m' m).inv ≫
      (unitLeftMul (U.π j ≫ U.ι j) (x ⊗ m') ≫
        unitRightMul (U.π j ≫ U.ι j) (x ⊗ m')) ▷ m ≫
          (α_ x m' m).hom ≫ x ◁ r ≫ (ρ_ x).hom = unitLeftMul (U.π j ≫ U.ι j) x := by
    intro j
    rw [unitLeftMul_tensorObj, unitRightMul_tensorObj]
    calc _ = (ρ_ x).inv ≫ (x ◁ s ≫ unitLeftMul (U.π j ≫ U.ι j) x ▷ (m' ⊗ m)) ≫
            x ◁ (unitRightMul (U.π j ≫ U.ι j) m' ▷ m ≫ r) ≫ (ρ_ x).hom := by
          simp only [comp_whiskerRight, Category.assoc]
          monoidal
      _ = (ρ_ x).inv ≫ (unitLeftMul (U.π j ≫ U.ι j) x ▷ 𝟙_ D ≫
            x ◁ (s ≫ unitRightMul (U.π j ≫ U.ι j) m' ▷ m ≫ r)) ≫ (ρ_ x).hom := by
          rw [whisker_exchange]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by rw [hr j]; simp
  calc _ = (ρ_ x).inv ≫ x ◁ s ≫ (α_ x m' m).inv ≫
        (centreUnit X' h (x ⊗ m') ≫ centreCounit X' h U (x ⊗ m')) ▷ m ≫
          (α_ x m' m).hom ≫ x ◁ r ≫ (ρ_ x).hom := by
        rw [comp_whiskerRight]
        simp only [shiftUnit, shiftCounit, Category.assoc]
    _ = ∑ j, unitLeftMul (U.π j ≫ U.ι j) x := by
        rw [show centreUnit X' h (x ⊗ m') ≫ centreCounit X' h U (x ⊗ m') = _ from
          MoritaCentre.inductionUnit_diagCounit X' h U (x ⊗ m'), sum_whiskerRight]
        simp only [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => hj j
    _ = _ := by
        rw [← unitLeftMul_sum, hsum]
        simp [unitLeftMul]

set_option backward.isDefEq.respectTransparency false in
/-- A functor over the centre is included in a free one. -/
def shiftIncl (G : ModFunctor k P) : G ⟶ G.toFunctor.obj m ⊙ₗ freeShift X' h m' :=
  homMk (fun x => G.toFunctor.map (shiftUnit X' h m m' s x) ≫
      (shiftValue G m (indCenter X' h (x ⊗ m'))).hom)
    (fun {x y} g => by
      change G.toFunctor.map g ≫ G.toFunctor.map (shiftUnit X' h m m' s y) ≫ _ =
        (_ ≫ _) ≫ G.toFunctor.obj m ◁ (value P).map (indMap X' h (g ▷ m'))
      rw [← G.toFunctor.map_comp_assoc, shiftUnit_naturality, G.toFunctor.map_comp_assoc,
        shiftValue_naturality, Category.assoc])
    (fun Z x => by
      calc _ = ((value P).obj Z ◁ G.toFunctor.map (shiftUnit X' h m m' s x)) ≫
            ((value P).obj Z ◁ (shiftValue G m (indCenter X' h (x ⊗ m'))).hom ≫ (α_ _ _ _).inv ≫
              (swap P Z (G.toFunctor.obj m)).hom ▷ (value P).obj (indCenter X' h (x ⊗ m')) ≫
                (α_ _ _ _).hom ≫ G.toFunctor.obj m ◁ μ (value P) Z (indCenter X' h (x ⊗ m'))) ≫
            G.toFunctor.obj m ◁ (value P).map (shiftTheta X' h Z x m').hom := by
            rw [action_iso_hom, freeShift_iso_hom]
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
            rfl
        _ = (G.iso Z x).hom ≫ G.toFunctor.map ((forget D).obj Z ◁ shiftUnit X' h m m' s x ≫
            (forgetAssoc Z _ m).inv ≫ (forget D).map (shiftTheta X' h Z x m').hom ▷ m) ≫
              (shiftValue G m (indCenter X' h (((forget D).obj Z ⊗ x) ⊗ m'))).hom := by
            rw [← shiftValue_tensor, Category.assoc, Category.assoc, ← shiftValue_naturality,
              reassoc_of% G.iso_naturality_right Z (shiftUnit X' h m m' s x),
              G.toFunctor.map_comp_assoc, G.toFunctor.map_comp_assoc]
        _ = _ := by
            rw [shiftUnit_theta])

set_option backward.isDefEq.respectTransparency false in
/-- A free functor over the centre projects onto a functor over the centre. -/
def shiftProj (G : ModFunctor k P) : G.toFunctor.obj m ⊙ₗ freeShift X' h m' ⟶ G :=
  homMk (fun x => (shiftValue G m (indCenter X' h (x ⊗ m'))).inv ≫
      G.toFunctor.map (shiftCounit X' h U m m' r x))
    (fun {x y} g => by
      change G.toFunctor.obj m ◁ (value P).map (indMap X' h (g ▷ m')) ≫ _ ≫ _ =
        (_ ≫ _) ≫ G.toFunctor.map g
      rw [Category.assoc, ← G.toFunctor.map_comp, ← shiftCounit_naturality, G.toFunctor.map_comp,
        ← cancel_epi (shiftValue G m (indCenter X' h (x ⊗ m'))).hom, Iso.hom_inv_id_assoc,
        ← shiftValue_naturality_assoc, Iso.hom_inv_id_assoc])
    (fun Z x => by
      have h2 : ((G.toFunctor.obj m ⊙ₗ freeShift (P := P) X' h m').iso Z x).hom ≫
            (shiftValue G m (indCenter X' h (((forget D).obj Z ⊗ x) ⊗ m'))).inv =
          (value P).obj Z ◁ (shiftValue G m (indCenter X' h (x ⊗ m'))).inv ≫
            (G.iso Z ((forget D).obj (indCenter X' h (x ⊗ m')) ⊗ m)).hom ≫
              G.toFunctor.map ((forgetAssoc Z _ m).inv ≫
                (forget D).map (shiftTheta X' h Z x m').hom ▷ m) := by
        rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, G.toFunctor.map_comp, Category.assoc,
          shiftValue_naturality, ← Category.assoc (G.toFunctor.map _),
          ← Category.assoc (G.iso Z ((forget D).obj (indCenter X' h (x ⊗ m')) ⊗ m)).hom]
        erw [shiftValue_tensor]
        rw [action_iso_hom, freeShift_iso_hom]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          whiskerLeft_inv_hom_assoc]
        rfl
      change (value P).obj Z ◁ ((shiftValue G m (indCenter X' h (x ⊗ m'))).inv ≫
          G.toFunctor.map (shiftCounit X' h U m m' r x)) ≫
          (G.iso Z x).hom = ((G.toFunctor.obj m ⊙ₗ freeShift X' h m').iso Z x).hom ≫
        (shiftValue G m (indCenter X' h (((forget D).obj Z ⊗ x) ⊗ m'))).inv ≫
          G.toFunctor.map (shiftCounit X' h U m m' r _)
      rw [reassoc_of% h2, ← G.toFunctor.map_comp, Category.assoc, shiftCounit_theta,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, G.iso_naturality_right])

/-- The evaluation of functors over the centre at an object. -/
def evalAt (m : D) : ModFunctor k P ⥤ C where
  obj G := G.toFunctor.obj m
  map f := app f m

instance : (evalAt (k := k) (P := P) m).Additive where
  map_add := rfl

instance : (evalAt (k := k) (P := P) m).Linear k where
  map_smul _ _ := rfl

include hr in
set_option backward.isDefEq.respectTransparency false in
/-- The retraction generator given by `m`, `m'`, `s` and `r`. -/
def shiftRetractGenerator : RetractGenerator k C (ModFunctor k P) where
  p := freeShift X' h m'
  coord := evalAt m
  coord_additive := inferInstance
  coord_linear := inferInstance
  coordIso c G := Iso.refl (c ⊗ G.toFunctor.obj m)
  incl := shiftIncl X' h m m' s
  proj := shiftProj X' h U m m' r
  incl_proj G := by
    refine hom_ext fun x => ?_
    change (G.toFunctor.map (shiftUnit X' h m m' s x) ≫ _) ≫ _ ≫
      G.toFunctor.map (shiftCounit X' h U m m' r x) = 𝟙 _
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← G.toFunctor.map_comp,
      shiftUnit_shiftCounit X' h U m m' s r hr, CategoryTheory.Functor.map_id]
  incl_naturality {G G'} f := by
    refine hom_ext fun x => ?_
    change app f x ≫ G'.toFunctor.map (shiftUnit X' h m m' s x) ≫
        (shiftValue G' m (indCenter X' h (x ⊗ m'))).hom =
      (G.toFunctor.map (shiftUnit X' h m m' s x) ≫
        (shiftValue G m (indCenter X' h (x ⊗ m'))).hom) ≫
          app f m ▷ (value P).obj (indCenter X' h (x ⊗ m'))
    rw [← app_naturality_assoc, Category.assoc, shiftValue_app]
  proj_naturality {G G'} f := by
    refine hom_ext fun x => ?_
    change app f m ▷ (value P).obj (indCenter X' h (x ⊗ m')) ≫
        (shiftValue G' m (indCenter X' h (x ⊗ m'))).inv ≫
          G'.toFunctor.map (shiftCounit X' h U m m' r x) =
      ((shiftValue G m (indCenter X' h (x ⊗ m'))).inv ≫
        G.toFunctor.map (shiftCounit X' h U m m' r x)) ≫ app f x
    rw [Category.assoc, app_naturality,
      ← cancel_epi (shiftValue G m (indCenter X' h (x ⊗ m'))).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% shiftValue_app f m (indCenter X' h (x ⊗ m')), Iso.hom_inv_id_assoc]
  incl_action c G := by
    refine hom_ext fun x => ?_
    change c ◁ (G.toFunctor.map (shiftUnit X' h m m' s x) ≫
        (shiftValue G m (indCenter X' h (x ⊗ m'))).hom) ≫
        (α_ _ _ _).inv ≫ 𝟙 (c ⊗ G.toFunctor.obj m) ▷ (value P).obj (indCenter X' h (x ⊗ m')) =
      c ◁ G.toFunctor.map (shiftUnit X' h m m' s x) ≫
        (shiftValue (c ⊙ₗ G) m (indCenter X' h (x ⊗ m'))).hom
    rw [← shiftValue_action]
    simp
  proj_action c G := by
    refine hom_ext fun x => ?_
    change (α_ _ _ _).inv ≫
        𝟙 (c ⊗ G.toFunctor.obj m) ▷ (value P).obj (indCenter X' h (x ⊗ m')) ≫
        (shiftValue (c ⊙ₗ G) m (indCenter X' h (x ⊗ m'))).inv ≫
          c ◁ G.toFunctor.map (shiftCounit X' h U m m' r x) =
      c ◁ ((shiftValue G m (indCenter X' h (x ⊗ m'))).inv ≫
        G.toFunctor.map (shiftCounit X' h U m m' r x))
    rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
      ← cancel_epi (c ◁ (shiftValue G m (indCenter X' h (x ⊗ m'))).hom),
      whiskerLeft_hom_inv_assoc,
      reassoc_of% shiftValue_action c G m (indCenter X' h (x ⊗ m')), Iso.hom_inv_id_assoc]

end Free

end ModFunctor

end TensorCat
