/-
The braided crossed structure of an extension with a central structure.
-/
import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralSection
import Canon.TensorCat.GCrossed

/-!
# Crossed structures from central structures

For an extension with a central structure and an anchor in every degree the translation by `g`
sends an object to the underlying object of its crossing of degree `g`, and the crossed braiding is
the isomorphism of the crossing. The axioms are those of the relative centre, restricted along the
section of the central structure.

* `TensorCat.GradedExtension.CentralStructure.translate`: the translations.
* `TensorCat.GradedExtension.CentralStructure.crossed`: the braided crossed structure.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {E : GradedExtension C G}

/-- The second hexagon from a crossing of a tensor product that is a pair of crossings. -/
private theorem hexagon_reverse_aux {A : Type*} [Category A] [MonoidalCategory A]
    {X Y Z P Q Q' R : A} (e₁ : Y ⊗ Z ⟶ P ⊗ Y) (e₂ : X ⊗ P ⟶ Q ⊗ X) (e₃ : X ⊗ P ⟶ Q' ⊗ X)
    (e : (X ⊗ Y) ⊗ Z ⟶ R ⊗ (X ⊗ Y)) (c : R ⟶ Q) (m : Q ⟶ Q')
    (h₁ : e ≫ c ▷ (X ⊗ Y) = (α_ X Y Z).hom ≫ X ◁ e₁ ≫ (α_ X P Y).inv ≫ e₂ ▷ Y ≫ (α_ Q X Y).hom)
    (h₂ : e₂ ≫ m ▷ X = e₃) :
    (α_ X Y Z).inv ≫ e ≫ (c ≫ m) ▷ (X ⊗ Y) ≫ (α_ Q' X Y).inv =
      X ◁ e₁ ≫ (α_ X P Y).inv ≫ e₃ ▷ Y := by
  rw [comp_whiskerRight, Category.assoc, reassoc_of% h₁, ← h₂, comp_whiskerRight]
  simp

/-- The first hexagon from a crossing of a tensor product of two objects. -/
private theorem hexagon_forward_aux {A : Type*} [Category A] [MonoidalCategory A]
    {X Y Z P Q R : A} (e₁ : X ⊗ Y ⟶ P ⊗ X) (e₂ : X ⊗ Z ⟶ Q ⊗ X) (e : X ⊗ (Y ⊗ Z) ⟶ R ⊗ X)
    (d : R ⟶ P ⊗ Q) (h : e ≫ d ▷ X = (α_ X Y Z).inv ≫ e₁ ▷ Z ≫ (α_ P X Z).hom ≫ P ◁ e₂ ≫
      (α_ P Q X).inv) :
    (α_ X Y Z).hom ≫ e ≫ d ▷ X ≫ (α_ P Q X).hom = e₁ ▷ Z ≫ (α_ P X Z).hom ≫ P ◁ e₂ := by
  rw [reassoc_of% h]
  simp

/-- A functor applied to a square, its tensor structure moved past a whiskered morphism. -/
private theorem map_absorb {A B : Type*} [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] {S T U V W Z : A} {K : B} (u : S ⟶ T)
    (v : T ⟶ U ⊗ Z) (w : U ⟶ V) (p : S ⟶ W) (q : W ⟶ V ⊗ Z) (c : F.obj V ⟶ K)
    (h : u ≫ v ≫ w ▷ Z = p ≫ q) :
    F.map u ≫ (F.map v ≫ δ F U Z) ≫ (F.map w ≫ c) ▷ F.obj Z =
      F.map p ≫ F.map q ≫ δ F V Z ≫ c ▷ F.obj Z := by
  rw [← F.map_comp_assoc p q, ← h]
  simp

/-- Splitting off the last factor of a whiskered composite. -/
private theorem whisker_split {A : Type*} [Category A] [MonoidalCategory A] {U V P Q R X : A}
    (a : U ⟶ V) (b : V ⟶ P ⊗ X) (c : P ⟶ Q) (d : Q ⟶ R) :
    a ≫ b ≫ (c ≫ d) ▷ X = (a ≫ b ≫ c ▷ X) ≫ d ▷ X := by
  simp

/-- A crossing followed by a whiskered composite whose first factor it absorbs. -/
private theorem crossing_absorb {A : Type*} [Category A] [MonoidalCategory A]
    {U V P Q R S X : A} (p : U ⟶ V) (q : V ⟶ P) (e : P ⟶ Q ⊗ X) (e' : P ⟶ R ⊗ X) (r : Q ⟶ R)
    (c : R ⟶ S) (h : e ≫ r ▷ X = e') :
    (p ≫ q) ≫ e ≫ (r ≫ c) ▷ X = p ≫ q ≫ e' ≫ c ▷ X := by
  rw [← h]
  simp

/-- Tensoring with an identity in front of a morphism does nothing. -/
private theorem whiskerLeft_id_comp {A : Type*} [Category A] [MonoidalCategory A] (W X : A) {Q : A}
    (f : W ⊗ X ⟶ Q) : W ◁ 𝟙 X ≫ f = f := by
  simp

namespace GradedExtension.CentralStructure

open Grading Grading.Crossing

variable (κ : E.CentralStructure) (a : ∀ g, Anchor k E.grading g)
  (cr : ∀ (g : G) (A : E.grading.GCentre), Crossing E.grading g A)

/-- The functor of `g` on the centre with its monoidal structure. -/
local instance (g : G) : (Crossing.functor a cr g).Monoidal :=
  Crossing.monoidal a cr g

/-- The translation by `g`. -/
def translate (g : G) : E.total.carrier ⥤ E.total.carrier :=
  κ.toGCentre ⋙ Crossing.functor a cr g ⋙ GCentre.forget E.grading

/-- The translations are monoidal. -/
instance translateMonoidal (g : G) : (κ.translate a cr g).Monoidal :=
  inferInstanceAs (κ.toGCentre ⋙ Crossing.functor a cr g ⋙ GCentre.forget E.grading).Monoidal

/-- The section after a translation is the functor on the centre. -/
def sectionIso (g : G) :
    κ.translate a cr g ⋙ κ.toGCentre ≅ κ.toGCentre ⋙ Crossing.functor a cr g :=
  NatIso.ofComponents (fun X => κ.crossingPtIso (a g) (cr g (κ.toGCentre.obj X)))
    fun {_ _} _ => GCentre.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- It is monoidal. -/
instance sectionIso_isMonoidal (g : G) : NatTrans.IsMonoidal (κ.sectionIso a cr g).hom where
  unit := by
    refine GCentre.hom_ext ?_
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
    change (𝟙 (𝟙_ E.total.carrier) ≫ (ε (κ.translate a cr g))) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
    change (ε (κ.toGCentre ⋙ Crossing.functor a cr g ⋙ GCentre.forget E.grading)) = _
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
    change (𝟙 (𝟙_ E.total.carrier) ≫ (ε (Crossing.functor a cr g)).f) ≫ _ = _
    exact congrArg (· ≫ _) (Category.id_comp _)
  tensor X Y := by
    refine GCentre.hom_ext ?_
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    change (𝟙 _ ≫ μ (κ.translate a cr g) X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    refine (Category.comp_id _).trans ((Category.id_comp _).trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
    change (μ (κ.toGCentre ⋙ Crossing.functor a cr g ⋙ GCentre.forget E.grading) X Y) = _
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    exact congrArg (· ≫ _) (Category.id_comp _)

/-- The composition isomorphism of the translations at an object. -/
def translateCompObj (g h : G) (X : E.total.carrier) :
    (κ.translate a cr g).obj ((κ.translate a cr h).obj X) ≅ (κ.translate a cr (g * h)).obj X :=
  (GCentre.forget E.grading).mapIso
    ((Crossing.functor a cr g).mapIso ((κ.sectionIso a cr h).app X) ≪≫
      compObjIso a cr g h (κ.toGCentre.obj X))

/-- The composition isomorphism of the translations. -/
def translateComp (g h : G) :
    κ.translate a cr h ⋙ κ.translate a cr g ≅ κ.translate a cr (g * h) :=
  NatIso.ofComponents (κ.translateCompObj a cr g h) fun {X Y} f => by
    have h₁ := (Functor.isoWhiskerRight (κ.sectionIso a cr h) (Crossing.functor a cr g) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft κ.toGCentre (compIso a cr g h)).hom.naturality f
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Category.id_comp, Functor.comp_map] at h₁
    exact congrArg RelativeCenter.Hom.f h₁

theorem translateComp_hom_app (g h : G) (X : E.total.carrier) :
    (κ.translateComp a cr g h).hom.app X =
      (GCentre.forget E.grading).map ((Crossing.functor a cr g).map
          ((κ.sectionIso a cr h).hom.app X) ≫ (compIso a cr g h).hom.app (κ.toGCentre.obj X)) :=
  rfl

/-- The composition isomorphisms are monoidal. -/
instance translateComp_isMonoidal (g h : G) :
    NatTrans.IsMonoidal (κ.translateComp a cr g h).hom := by
  have : NatTrans.IsMonoidal (compIso a cr g h).hom := compIso_monoidal a cr g h
  let θ : κ.translate a cr h ⋙ κ.toGCentre ⋙ Crossing.functor a cr g ⋙ GCentre.forget E.grading ⟶
      κ.toGCentre ⋙ Crossing.functor a cr (g * h) ⋙ GCentre.forget E.grading :=
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (κ.sectionIso a cr h).hom
        (Crossing.functor a cr g ⋙ GCentre.forget E.grading) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft κ.toGCentre ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (compIso a cr g h).hom (GCentre.forget E.grading))
  have hθ : (κ.translateComp a cr g h).hom = θ := NatTrans.ext (funext fun X => by
    rw [translateComp_hom_app, Functor.map_comp]
    simp [θ]
    rfl)
  rw [hθ]
  change NatTrans.IsMonoidal θ
  infer_instance

/-- The composition isomorphisms are associative. -/
theorem translateComp_assoc (g h l : G) (X : E.total.carrier) :
    (κ.translateComp a cr g h).hom.app ((κ.translate a cr l).obj X) ≫
        (κ.translateComp a cr (g * h) l).hom.app X =
      (κ.translate a cr g).map ((κ.translateComp a cr h l).hom.app X) ≫
        (κ.translateComp a cr g (h * l)).hom.app X ≫
          eqToHom (congrArg (fun m => (κ.translate a cr m).obj X) (mul_assoc g h l).symm) := by
  have key : κ.toGCentre.map ((κ.translateComp a cr h l).hom.app X) ≫
      (κ.sectionIso a cr (h * l)).hom.app X =
      (κ.sectionIso a cr h).hom.app ((κ.translate a cr l).obj X) ≫
        (Crossing.functor a cr h).map ((κ.sectionIso a cr l).hom.app X) ≫
          (compIso a cr h l).hom.app (κ.toGCentre.obj X) := by
    refine GCentre.hom_ext ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have e : eqToHom (congrArg (fun m => (κ.translate a cr m).obj X) (mul_assoc g h l).symm) =
      (GCentre.forget E.grading).map (eqToHom (congrArg
        (fun m => (Crossing.functor a cr m).obj (κ.toGCentre.obj X)) (mul_assoc g h l).symm)) :=
    (eqToHom_map (GCentre.forget E.grading) _).symm
  rw [e, translateComp_hom_app, translateComp_hom_app, translateComp_hom_app]
  change _ = (GCentre.forget E.grading).map ((Crossing.functor a cr g).map
    (κ.toGCentre.map _)) ≫ _
  refine ((GCentre.forget E.grading).map_comp _ _).symm.trans
    (Eq.trans (congrArg (GCentre.forget E.grading).map ?_)
      (((GCentre.forget E.grading).map_comp _ _).trans (congrArg
        ((GCentre.forget E.grading).map
          ((Crossing.functor a cr g).map
            (κ.toGCentre.map ((κ.translateComp a cr h l).hom.app X))) ≫ ·)
        (by rw [translateComp_hom_app]; exact (GCentre.forget E.grading).map_comp _ _))))
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, key, Functor.map_comp_assoc, Functor.map_comp_assoc]
  refine congrArg (_ ≫ ·) ?_
  have hn := (compIso a cr g h).hom.naturality ((κ.sectionIso a cr l).hom.app X)
  simp only [Functor.comp_map] at hn
  rw [← reassoc_of% hn]
  exact congrArg (_ ≫ ·) (compIso_assoc a cr g h l (κ.toGCentre.obj X))

/-- The translation by `1` is isomorphic to the identity. -/
def translateOne : κ.translate a cr 1 ≅ 𝟭 E.total.carrier :=
  (Functor.isoWhiskerLeft κ.toGCentre
    (Functor.isoWhiskerRight (oneIso a cr) (GCentre.forget E.grading))) ≪≫
    NatIso.ofComponents (fun X => Iso.refl X)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- Translations are equivalences. -/
theorem translate_isEquivalence (g : G) : (κ.translate a cr g).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (κ.translate a cr g) (κ.translate a cr g⁻¹)
    (κ.translateComp a cr g⁻¹ g ≪≫ eqToIso (congrArg (κ.translate a cr) (inv_mul_cancel g)) ≪≫
      κ.translateOne a cr).symm
    (κ.translateComp a cr g g⁻¹ ≪≫ eqToIso (congrArg (κ.translate a cr) (mul_inv_cancel g)) ≪≫
      κ.translateOne a cr)).isEquivalence_functor

/-- The action of the group by translations. -/
def translateAction : GroupAction G E.total.carrier where
  F := κ.translate a cr
  monoidal := κ.translateMonoidal a cr
  isEquivalence := κ.translate_isEquivalence a cr
  γ := κ.translateComp a cr
  γ_monoidal := κ.translateComp_isMonoidal a cr
  assoc := κ.translateComp_assoc a cr

/-- The inverse tensor structure of a translation is that of the crossings, after the section. -/
theorem δ_translate (g : G) (Y Z : E.total.carrier) :
    δ (κ.translate a cr g) Y Z =
      ((Crossing.functor a cr g).map (δ κ.toGCentre Y Z) ≫
        (μIso a cr g (κ.toGCentre.obj Y) (κ.toGCentre.obj Z)).inv).f := by
  change δ (κ.toGCentre ⋙ Crossing.functor a cr g ⋙ GCentre.forget E.grading) Y Z = _
  rw [Functor.OplaxMonoidal.comp_δ, Functor.OplaxMonoidal.comp_δ]
  change _ ≫ (δ (Crossing.functor a cr g) _ _).f ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

/-- The crossing at an object, followed by a translated morphism. -/
theorem e_translate (g : G) {X : E.total.carrier} {A : E.grading.GCentre}
    (f : κ.toGCentre.obj X ⟶ A) (W : E.total.carrier) (hW : E.grading.component g W) :
    ((cr g (κ.toGCentre.obj X)).e W hW).hom ≫ ((Crossing.functor a cr g).map f).f ▷ W =
      W ◁ f.f ≫ ((cr g A).e W hW).hom :=
  isOver_map a cr g f W hW

variable [IsIdempotentComplete E.total.carrier]

/-- The braided crossed structure of a central structure. -/
def crossedOfCrossings : BraidedGCrossed k G E.total.carrier where
  grading := E.grading
  action := κ.translateAction a cr
  braiding g X hX Y := (cr g (κ.toGCentre.obj Y)).e X hX
  map_add g {X Y} f f' := by
    change ((Crossing.functor a cr g).map (κ.toGCentre.map (f + f'))).f = _
    rw [show κ.toGCentre.map (f + f') = κ.toGCentre.map f + κ.toGCentre.map f' from
      GCentre.hom_ext rfl,
      (((isOver_map a cr g (κ.toGCentre.map f)).add (isOver_map a cr g (κ.toGCentre.map f'))).unique
        (a g) (isOver_map a cr g _)).symm]
    rfl
  map_smul g r {X Y} f := by
    change ((Crossing.functor a cr g).map (κ.toGCentre.map (r • f))).f = _
    rw [show κ.toGCentre.map (r • f) = r • κ.toGCentre.map f from GCentre.hom_ext rfl,
      (((isOver_map a cr g (κ.toGCentre.map f)).smul r).unique (a g) (isOver_map a cr g _)).symm]
    rfl
  map_component g h X hX :=
    (a g).component_of_iso hX ((cr g (κ.toGCentre.obj X)).e (a g).V (a g).mem)
  braiding_naturality_left g {X X'} hX hX' f Y :=
    (cr g (κ.toGCentre.obj Y)).natural hX hX' f
  braiding_naturality_right g X hX {Y Y'} f :=
    (isOver_map a cr g (κ.toGCentre.map f) X hX).symm
  hexagon_forward g X hX Y Z := by
    change (α_ X Y Z).hom ≫ ((cr g (κ.toGCentre.obj (Y ⊗ Z))).e X hX).hom ≫
        δ (κ.translate a cr g) Y Z ▷ X ≫ _ = _
    rw [δ_translate]
    have h₁ := (κ.e_translate a cr g (δ κ.toGCentre Y Z) X hX).trans
      (whiskerLeft_id_comp X (Y ⊗ Z) _)
    have h₂ := e_δ a cr g X hX (κ.toGCentre.obj Y) (κ.toGCentre.obj Z)
    rw [tensorE_hom] at h₂
    exact hexagon_forward_aux _ _ _ _
      ((congrArg (_ ≫ ·) (comp_whiskerRight _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans h₂)))
  hexagon_reverse g h X Y hX hY Z := by
    have hXY := E.grading.tensor_mem hX hY
    change (α_ X Y Z).inv ≫ ((cr (g * h) (κ.toGCentre.obj Z)).e (X ⊗ Y) hXY).hom ≫
        ((κ.translateComp a cr g h).inv.app Z) ▷ (X ⊗ Y) ≫ _ = _
    have hi : (κ.translateComp a cr g h).inv.app Z =
        (compObjIso a cr g h (κ.toGCentre.obj Z)).inv.f ≫
          ((Crossing.functor a cr g).map ((κ.sectionIso a cr h).inv.app Z)).f := rfl
    rw [hi]
    have hp := e_compInv a cr g h X Y hX hY hXY (κ.toGCentre.obj Z)
    rw [pairE_hom] at hp
    exact hexagon_reverse_aux _ _ _ _ _ _ hp
      ((isOver_map a cr g ((κ.sectionIso a cr h).inv.app Z) X hX).trans
        (whiskerLeft_id_comp X ((κ.translate a cr h).obj Z) _))
  braiding_action g h X hX Y := by
    have hT : E.grading.component (g * h * g⁻¹) ((κ.translate a cr g).obj X) :=
      (a g).component_of_iso hX ((cr g (κ.toGCentre.obj X)).e (a g).V (a g).mem)
    -- the equation in the relative centre
    have S := congrArg RelativeCenter.Hom.f
      ((structure' a cr).braiding_action g h (κ.toGCentre.obj X) hX (κ.toGCentre.obj Y))
    have hb : κ.toGCentre.map ((cr h (κ.toGCentre.obj Y)).e X hX).hom ≫
        δ κ.toGCentre ((κ.translate a cr h).obj Y) X ≫
          (κ.sectionIso a cr h).hom.app Y ▷ κ.toGCentre.obj X =
        δ κ.toGCentre X Y ≫ (Crossing.braiding (cr h (κ.toGCentre.obj Y))
          (κ.toGCentre.obj X) hX).hom := by
      refine GCentre.hom_ext ?_
      change ((cr h (κ.toGCentre.obj Y)).e X hX).hom ≫ 𝟙 _ ≫ 𝟙 _ ▷ X =
        𝟙 _ ≫ ((cr h (κ.toGCentre.obj Y)).e X hX).hom
      simp
    have hl : (κ.translate a cr g).map ((cr h (κ.toGCentre.obj Y)).e X hX).hom ≫
        δ (κ.translate a cr g) ((κ.translate a cr h).obj Y) X ≫
          ((κ.translateComp a cr g h).hom.app Y) ▷ (κ.translate a cr g).obj X =
        ((Crossing.functor a cr g).map (δ κ.toGCentre X Y)).f ≫
          ((Crossing.functor a cr g).map
              (Crossing.braiding (cr h (κ.toGCentre.obj Y)) (κ.toGCentre.obj X) hX).hom ≫
            (μIso a cr g ((cr h (κ.toGCentre.obj Y)).pt) (κ.toGCentre.obj X)).inv ≫
              (compIso a cr g h).hom.app (κ.toGCentre.obj Y) ▷
                (Crossing.functor a cr g).obj (κ.toGCentre.obj X)).f := by
      rw [δ_translate, translateComp_hom_app]
      refine Eq.trans (show _ =
        ((Crossing.functor a cr g).map (κ.toGCentre.map
            ((cr h (κ.toGCentre.obj Y)).e X hX).hom) ≫
          ((Crossing.functor a cr g).map (δ κ.toGCentre ((κ.translate a cr h).obj Y) X) ≫
            (μIso a cr g (κ.toGCentre.obj ((κ.translate a cr h).obj Y))
              (κ.toGCentre.obj X)).inv) ≫
          ((Crossing.functor a cr g).map ((κ.sectionIso a cr h).hom.app Y) ≫
            (compIso a cr g h).hom.app (κ.toGCentre.obj Y)) ▷
              (Crossing.functor a cr g).obj (κ.toGCentre.obj X)).f from rfl)
        ((congrArg RelativeCenter.Hom.f ?_).trans (GCentre.comp_f _ _))
      exact map_absorb (Crossing.functor a cr g) _ _ _ _ _ _ hb
    have hr : δ (κ.translate a cr g) X Y ≫
        ((cr (g * h * g⁻¹) (κ.toGCentre.obj ((κ.translate a cr g).obj Y))).e
          ((κ.translate a cr g).obj X) hT).hom ≫
          ((κ.translateComp a cr (g * h * g⁻¹) g).hom.app Y) ▷ (κ.translate a cr g).obj X =
        ((Crossing.functor a cr g).map (δ κ.toGCentre X Y)).f ≫
          ((μIso a cr g (κ.toGCentre.obj X) (κ.toGCentre.obj Y)).inv ≫
            (Crossing.braiding (cr (g * h * g⁻¹) ((Crossing.functor a cr g).obj (κ.toGCentre.obj Y)))
                ((Crossing.functor a cr g).obj (κ.toGCentre.obj X)) hT).hom ≫
              (compIso a cr (g * h * g⁻¹) g).hom.app (κ.toGCentre.obj Y) ▷
                (Crossing.functor a cr g).obj (κ.toGCentre.obj X)).f := by
      rw [δ_translate, translateComp_hom_app]
      exact crossing_absorb _ _ _ _ _ _
        ((κ.e_translate a cr (g * h * g⁻¹) ((κ.sectionIso a cr g).hom.app Y)
          ((κ.translate a cr g).obj X) hT).trans (whiskerLeft_id_comp _ _ _))
    have e : eqToHom (congrArg (fun m => (κ.translate a cr m).obj Y)
          (inv_mul_cancel_right (g * h) g)) =
        (eqToHom (congrArg (fun m => (Crossing.functor a cr m).obj (κ.toGCentre.obj Y))
          (inv_mul_cancel_right (g * h) g))).f :=
      (eqToHom_map (GCentre.forget E.grading) (congrArg
        (fun m => (Crossing.functor a cr m).obj (κ.toGCentre.obj Y))
          (inv_mul_cancel_right (g * h) g))).symm
    change (κ.translate a cr g).map _ ≫ δ (κ.translate a cr g) _ X ≫
        ((κ.translateComp a cr g h).hom.app Y) ▷ _ =
      δ (κ.translate a cr g) X Y ≫ _ ≫
        ((κ.translateComp a cr (g * h * g⁻¹) g).hom.app Y ≫ _) ▷ _
    refine hl.trans ((congrArg (_ ≫ ·) S).trans ?_)
    refine Eq.trans ?_ (whisker_split _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (· ≫ _) hr).symm
    refine Eq.trans (congrArg (_ ≫ ·) ((congrArg RelativeCenter.Hom.f
      (whisker_split _ _ _ _)).trans (GCentre.comp_f _ _))) ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) ?_)
    exact (congrArg (fun t => t ▷ (κ.translate a cr g).obj X) e).symm

/-- The braided crossed structure of a central structure, with the crossings cut out by the
anchors. -/
def crossed : BraidedGCrossed k G E.total.carrier :=
  κ.crossedOfCrossings a fun g A => Crossing.ofAnchor (a g) A

end GradedExtension.CentralStructure

end TensorCat

end
