/-
Conjugates of cells lying over cells.
-/
import Canon.Lemmas.Bicategory.OverCoherence
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.PointOver

/-!
# Conjugates over conjugates

Along a homomorphism units and counits of composite adjunctions lie over one another when those
of the factors do, and then conjugates of cells over cells are cells over cells. So the
pentagonator between inverse associativities lies over itself along a module 2-functor, and so
do the squares of the inverse associativity at a point.

* `FarTopology.Fusion.overCell_compUnit`,
  `FarTopology.Fusion.overCell_compCounit`,
  `FarTopology.Fusion.overCell_conjugateEquiv`: adjunctions and conjugates.
* `FarTopology.Fusion.overCell_actConj`, `FarTopology.Fusion.overCell_actInvMidNat`,
  `FarTopology.Fusion.overCell_actInvIdNat`: the cells of an action.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Adjunctions

open CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D} {z w x : D} {X Y Z : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
  {e'' : x ⟶ F.obj Z}
  {l₁ : z ⟶ w} {r₁ : w ⟶ z} {l₂ : w ⟶ x} {r₂ : x ⟶ w}
  {L₁ : X ⟶ Y} {R₁ : Y ⟶ X} {L₂ : Y ⟶ Z} {R₂ : Z ⟶ Y}
  {adj₁ : Bicategory.Adjunction l₁ r₁} {adj₂ : Bicategory.Adjunction l₂ r₂}
  {Adj₁ : Bicategory.Adjunction L₁ R₁} {Adj₂ : Bicategory.Adjunction L₂ R₂}
  {nl₁ : l₁ ≫ e' ≅ e ≫ F.map L₁} {nr₁ : r₁ ≫ e ≅ e' ≫ F.map R₁}
  {nl₂ : l₂ ≫ e'' ≅ e' ≫ F.map L₂} {nr₂ : r₂ ≫ e' ≅ e'' ≫ F.map R₂}

/-- The unit of a composite adjunction lies over one. -/
theorem overCell_compUnit
    (h₁ : F.OverCell (F.idOver e) (F.compOver nl₁ nr₁) adj₁.unit Adj₁.unit)
    (h₂ : F.OverCell (F.idOver e') (F.compOver nl₂ nr₂) adj₂.unit Adj₂.unit) :
    F.OverCell (F.idOver e) (F.compOver (F.compOver nl₁ nl₂) (F.compOver nr₂ nr₁))
      (adj₁.comp adj₂).unit (Adj₁.comp Adj₂).unit :=
  OverCell.bicategoricalComp h₁
    (OverCell.bicategoricalComp ((h₂.whiskerRight nr₁).whiskerLeft nl₁) (OverCell.refl _))

/-- The counit of a composite adjunction lies over one. -/
theorem overCell_compCounit
    (h₁ : F.OverCell (F.compOver nr₁ nl₁) (F.idOver e') adj₁.counit Adj₁.counit)
    (h₂ : F.OverCell (F.compOver nr₂ nl₂) (F.idOver e'') adj₂.counit Adj₂.counit) :
    F.OverCell (F.compOver (F.compOver nr₂ nr₁) (F.compOver nl₁ nl₂)) (F.idOver e'')
      (adj₁.comp adj₂).counit (Adj₁.comp Adj₂).counit :=
  OverCell.bicategoricalComp (OverCell.refl _)
    (OverCell.bicategoricalComp ((h₁.whiskerRight nl₂).whiskerLeft nr₂) h₂)

/-- A conjugate of a cell lies over a conjugate. -/
theorem overCell_conjugateEquiv {la lb : z ⟶ w} {ra rb : w ⟶ z} {La Lb : X ⟶ Y}
    {Ra Rb : Y ⟶ X} {adja : Bicategory.Adjunction la ra} {adjb : Bicategory.Adjunction lb rb}
    {Adja : Bicategory.Adjunction La Ra} {Adjb : Bicategory.Adjunction Lb Rb}
    {nla : la ≫ e' ≅ e ≫ F.map La} {nra : ra ≫ e ≅ e' ≫ F.map Ra}
    {nlb : lb ≫ e' ≅ e ≫ F.map Lb} {nrb : rb ≫ e ≅ e' ≫ F.map Rb}
    (hc : F.OverCell (F.compOver nra nla) (F.idOver e') adja.counit Adja.counit)
    (hu : F.OverCell (F.idOver e) (F.compOver nlb nrb) adjb.unit Adjb.unit)
    {t : lb ⟶ la} {s : Lb ⟶ La} (h : F.OverCell nlb nla t s) :
    F.OverCell nra nrb (Bicategory.conjugateEquiv adja adjb t)
      (Bicategory.conjugateEquiv Adja Adjb s) := by
  rw [Bicategory.conjugateEquiv_apply', Bicategory.conjugateEquiv_apply']
  exact (OverCell.rightUnitor_inv nra).comp <| (hu.whiskerLeft nra).comp <|
    ((h.whiskerRight nrb).whiskerLeft nra).comp <| (OverCell.associator_inv nra nla nrb).comp <|
      (hc.whiskerRight nrb).comp (OverCell.leftUnitor_hom nrb)

end Adjunctions

section Cells

/-- A cell between whiskered identities. -/
theorem eq_of_id_conj {D : Type u₂} [Bicategory.{w₂, v₂} D] {p q r s : D} {u : p ⟶ q} {v : r ⟶ s}
    {x : q ⟶ s} {y : p ⟶ r} {n : u ≫ x ⟶ y ≫ v} {i : u ⟶ u} (h : i = 𝟙 u) :
    i ▷ x ≫ n ≫ y ◁ 𝟙 v = n := by
  simp [h]

/-- A naturality cell corrected by the two images of a natural comparison. -/
theorem eq_of_naturality_inv {D : Type u₂} [Bicategory.{w₂, v₂} D] {p q r s : D} {u u' : p ⟶ q}
    {v v' : r ⟶ s} {x : q ⟶ s} {y : p ⟶ r} {n : u ≫ x ⟶ y ≫ v} {n' : u' ≫ x ⟶ y ≫ v'}
    {i : u ⟶ u'} {j : v ≅ v'} (h : i ▷ x ≫ n' = n ≫ y ◁ j.hom) :
    i ▷ x ≫ n' ≫ y ◁ j.inv = n := by
  rw [reassoc_of% h, whiskerLeft_hom_inv, Category.comp_id]

end Cells

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

section Image

variable (A)

/-- The image of an adjunction at a point has the image of its counit as counit. -/
theorem pointAdjunction_counit {a b : C} {f : a ⟶ b} {g : b ⟶ a} (y : M)
    (adj : Bicategory.Adjunction f g) (ε : 𝟙 b ≅ g ≫ f) (hε : ε.inv = adj.counit) :
    (A.act.mapAdjunction (adj.prod (Adjunction.id y))).counit =
      ((A.freePseudofunctor y).mapUnitIso ε).inv := by
  change (A.act.mapComp (g ×ₘ 𝟙 y) (f ×ₘ 𝟙 y)).inv ≫
    A.act.map₂ (adj.counit ×ₘ (ρ_ (𝟙 y)).hom) ≫ (A.act.mapId (b, y)).hom = _
  change _ = (((A.freePseudofunctor y).mapComp g f).inv ≫ A.act.map₂ (ε.inv ×ₘ 𝟙 (𝟙 y))) ≫
    ((A.freePseudofunctor y).mapId b).hom
  rw [show ((A.freePseudofunctor y).mapComp g f).inv =
      (A.act.mapComp (g ×ₘ 𝟙 y) (f ×ₘ 𝟙 y)).inv ≫ A.act.map₂ (f := (g ≫ f) ×ₘ (𝟙 y ≫ 𝟙 y))
        (g := (g ≫ f) ×ₘ 𝟙 y) (𝟙 (g ≫ f) ×ₘ (λ_ (𝟙 y)).hom) from rfl,
    A.freePseudofunctor_mapId]
  refine (congrArg (fun k => (A.act.mapComp (g ×ₘ 𝟙 y) (f ×ₘ 𝟙 y)).inv ≫ k ≫
    (A.act.mapId (b, y)).hom) ?_).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))
  erw [← PrelaxFunctor.map₂_comp, ← hε]
  exact congrArg _ (Prod.ext (Category.id_comp _).symm
    ((Category.comp_id _).trans unitors_equal).symm)

/-- The image of an adjunction under an object has the image of its counit as counit. -/
theorem objectAdjunction_counit (a : C) {y y' : M} {f : y ⟶ y'} {g : y' ⟶ y}
    (adj : Bicategory.Adjunction f g) (ε : 𝟙 y' ≅ g ≫ f) (hε : ε.inv = adj.counit) :
    (A.act.mapAdjunction ((Adjunction.id a).prod adj)).counit =
      ((A.actBy a).mapUnitIso ε).inv := by
  change (A.act.mapComp (𝟙 a ×ₘ g) (𝟙 a ×ₘ f)).inv ≫
    A.act.map₂ ((ρ_ (𝟙 a)).hom ×ₘ adj.counit) ≫ (A.act.mapId (a, y')).hom =
      (((A.act.mapComp (𝟙 a ×ₘ g) (𝟙 a ×ₘ f)).inv ≫ A.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ (g ≫ f))
          (g := 𝟙 a ×ₘ (g ≫ f)) ((ρ_ (𝟙 a)).hom ×ₘ 𝟙 (g ≫ f))) ≫
        A.act.map₂ (𝟙 (𝟙 a) ×ₘ ε.inv)) ≫ ((A.actBy a).mapId y').hom
  rw [show ((A.actBy a).mapId y').hom = (A.act.mapId (a, y')).hom from
    (congrArg (fun k => k ≫ (A.act.mapId (a, y')).hom) (A.act.map₂_id _)).trans
        (Category.id_comp _)]
  refine (congrArg (fun k => (A.act.mapComp (𝟙 a ×ₘ g) (𝟙 a ×ₘ f)).inv ≫ k ≫
    (A.act.mapId (a, y')).hom) ?_).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))
  erw [← PrelaxFunctor.map₂_comp, ← hε]
  exact congrArg _ (Prod.ext (Category.comp_id _).symm
    (Category.id_comp _).symm)

end Image

/-- The pentagonators between inverse associativities lie over one another. -/
theorem overCell_actConj (a b c : C) (m : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (liftCell F b c m))
          (liftCell F a (MC.tensorObj b c) m))
        (passNat F (MC.assocInvApp a b c) m))
      (F.toPseudofunctor.compOver (liftAt F a b (F.χApp c m))
        (liftCell F (MC.tensorObj a b) c m))
      (actConj B a b c (F.obj m)).hom (actConj A a b c m).hom := by
  refine overCell_conjugateEquiv
    (nla := F.toPseudofunctor.compOver (passNat F (MC.assocApp a b c) m)
      (F.toPseudofunctor.compOver (F.ω a (MC.tensorObj b c) m).symm
        (actSquare F (𝟙 a) (F.ω b c m).symm)))
    (nlb := F.toPseudofunctor.compOver (F.ω (MC.tensorObj a b) c m).symm
      (assocAt F a b (F.χApp c m)))
    (e := F.χApp (MC.tensorObj (MC.tensorObj a b) c) m)
    (e' := actEnd F a (actEnd F b (F.χApp c m)))
    ?_ ?_ (Pseudofunctor.OverCell.inv (overCell_pentagonator F a b m c))
  · refine overCell_compCounit ?_ (overCell_compCounit
      (overCell_assocCounit F a (MC.tensorObj b c) m) ?_)
    · rw [pointAdjunction_counit B (F.obj m) (MC.assocAdjunction a b c)
          (MC.assocCounitIso a b c).symm rfl,
        pointAdjunction_counit A m (MC.assocAdjunction a b c) (MC.assocCounitIso a b c).symm rfl]
      exact Pseudofunctor.OverCell.inv (overCell_pointUnit F m (MC.assocCounitIso a b c).symm)
    · rw [objectAdjunction_counit B a (actAdjunction B b c (F.obj m))
          (actCounit B b c (F.obj m)).symm rfl,
        objectAdjunction_counit A a (actAdjunction A b c m) (actCounit A b c m).symm rfl]
      exact Pseudofunctor.OverCell.inv (overCell_actByMapUnit F a
        (η := (actCounit B b c (F.obj m)).symm) (η' := (actCounit A b c m).symm)
        (Pseudofunctor.OverCell.inv (overCell_assocCounit F b c m)))
  · exact overCell_compUnit (overCell_assocUnit F (MC.tensorObj a b) c m)
      (overCell_assocUnit_at F a b (F.χApp c m))

/-- Reading the identity of an image as an image of the identity. -/
theorem overCell_passNat_chiNat {c c' : C} (f : c ⟶ c') (m : M) :
    F.toPseudofunctor.OverCell (passNat F f m) (F.χNat f (𝟙 m))
      (B.actHomIso (Iso.refl f) (F.toPseudofunctor.mapId m)).inv (𝟙 (A.actHom f (𝟙 m))) := by
  simp [Pseudofunctor.OverCell, LegsComm, passNat]

/-- The squares of the inverse associativities at a point lie over one another. -/
theorem overCell_actInvNat_point {a b a' b' : C} (f : a ⟶ a') (g : b ⟶ b') (m : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F f (passNat F g m)) (liftCell F a' b' m))
      (F.toPseudofunctor.compOver (liftCell F a b m) (passNat F (MC.tensorHom f g) m))
      (actInvNat B f g (𝟙 (F.obj m))).hom (actInvNat A f g (𝟙 m)).hom := by
  have hl := (overCell_actMap₂ F (𝟙 f) (overCell_passNat_chiNat F g m)).whiskerRight
    (liftCell F a' b' m)
  have hr := ((overCell_passNat_chiNat F (MC.tensorHom f g) m).whiskerLeft (liftCell F a b m))
  have h := hl.comp ((overCell_actInvNat F f g (𝟙 m)).comp
    (Pseudofunctor.OverCell.inv
      (t := whiskerLeftIso (B.assoc.inv.app ((a, b), F.obj m))
        (B.actHomIso (Iso.refl (MC.tensorHom f g)) (F.toPseudofunctor.mapId m)).symm)
      (s := whiskerLeftIso (A.assoc.inv.app ((a, b), m)) (Iso.refl _)) hr))
  refine LegsComm.of_eq h ?_ (congrArg F.map₂ ?_)
  · have hn := B.assoc.inv.naturality_naturality
      (f := ((f ×ₘ g) ×ₘ 𝟙 (F.obj m) : ((a, b), F.obj m) ⟶ ((a', b'), F.obj m)))
      (g := ((f ×ₘ g) ×ₘ F.map (𝟙 m) : ((a, b), F.obj m) ⟶ ((a', b'), F.obj m)))
      ((𝟙 f ×ₘ 𝟙 g) ×ₘ (F.toPseudofunctor.mapId m).inv)
    exact eq_of_naturality_inv (hn.trans
      (congrArg (fun k => (actInvNat B f g (𝟙 (F.obj m))).hom ≫
        B.assoc.inv.app ((a, b), F.obj m) ◁ k)
        (congrArg B.act.map₂ (Prod.ext (MC.tensor.map₂_id _) rfl))))
  · exact eq_of_id_conj (A.act.map₂_id _)

/-- The square of the inverse associativity at an identity and a 1-morphism lies over itself. -/
theorem overCell_actInvMidNat (a : C) {c c' : C} (g : c ⟶ c') (m : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (passNat F g m)) (liftCell F a c' m))
      (F.toPseudofunctor.compOver (liftCell F a c m) (passNat F (MC.tensorHom (𝟙 a) g) m))
      (actInvMidNat B a g (F.obj m)).hom (actInvMidNat A a g m).hom :=
  overCell_actInvNat_point F (𝟙 a) g m

/-- The square of the inverse associativity at a 1-morphism and an identity lies over itself. -/
theorem overCell_actInvIdNat {a a' : C} (g : a ⟶ a') (c : C) (m : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F g (F.toPseudofunctor.idOver (F.χApp c m)))
        (liftCell F a' c m))
      (F.toPseudofunctor.compOver (liftCell F a c m) (passNat F (MC.tensorHom g (𝟙 c)) m))
      (actInvIdNat B g c (F.obj m)).hom (actInvIdNat A g c m).hom := by
  have h0 := overCell_trans_mapId (F := F.toPseudofunctor)
    (H := A.freePseudofunctor m) (G := B.freePseudofunctor (F.obj m)) (F.evalTrans m) c
  rw [B.freePseudofunctor_mapId, A.freePseudofunctor_mapId] at h0
  exact ((overCell_actHomIso F (Iso.refl g) (t := (B.actIdIso c (F.obj m)).symm)
      (s := (A.actIdIso c m).symm) (Pseudofunctor.OverCell.inv h0)).whiskerRight _).comp
    (overCell_actInvNat_point F g (𝟙 c) m)

end FarTopology.Fusion

end
