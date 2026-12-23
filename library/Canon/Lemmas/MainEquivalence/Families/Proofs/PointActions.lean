import Canon.Lemmas.MainEquivalence.DegreeParts.ComposedActions
import Canon.Lemmas.MainEquivalence.Families.ActedPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadPositions

/-!
# Objects with an action as tuples of sheaves with an action

A group acts on a functor to operators and on a prestack, and the points of the prestack are points
of some spaces over the operations of the functor, moved alike.  An object of a family over these
operators on which the group acts is then read as a tuple of sheaves with an action, and so are some
of its positions.  Operations that respect the actions are read as maps that do.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Deck.ActedOver`: objects over an operator with an action.
* `SatakeTheory.MainEquivalence.Deck.PointAction`: the points.
* `SatakeTheory.MainEquivalence.Deck.PointAction.component`: the tuples of sheaves.
* `SatakeTheory.MainEquivalence.Deck.PointAction.isEquivariant_map`: the maps.
* `SatakeTheory.MainEquivalence.Deck.PointAction.isEquivariant_along`: the tuples are natural in the
  operators and in the prestack.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace Deck

variable {G : Type} [Group G]

section Positions

variable {S S' O : Type w} [Category.{0} S] [Category.{0} S'] [Category.{0} O] {F : S ⥤ O}
  (h : Action G F) {π : O ⥤ FinPtd.{w}} {Φ : S ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Φ (F ⋙ π) (𝟭 FinPtd.{w}))

/-- The action on the values of a functor. -/
@[simps]
def Action.along (T : S' ⥤ S) : Action G (T ⋙ F) where
  act σ := Functor.whiskerLeft T (h.act σ)
  act_one := by
    ext
    simp
  act_mul σ τ := by
    ext
    simp [h.act_mul]

variable (hπ : ∀ σ e, π.map ((h.act σ).app e) = 𝟙 _)

/-- The positions that are read. -/
def actedPositions : PositionEmbedding (CategoryTheory.Prod.snd (Deck.{w} G) S ⋙ Φ)
    (functor h ⋙ π) (𝟭 FinPtd.{w}) where
  toFun x := ι.toFun x.2
  strictMono x := ι.strictMono x.2
  map_eq_some {x y} f p b := by
    refine Iff.trans ?_ (ι.map_eq_some f.2 p b)
    have e : (functor h ⋙ π).map f = (F ⋙ π).map f.2 :=
      (π.map_comp _ _).trans ((congrArg (· ≫ _) (hπ _ _)).trans (Category.id_comp _))
    exact Eq.congr_left (congrFun e p)

end Positions

section Objects

variable {𝒴 O : Type*} [Category* 𝒴] [Category* O] (Q : 𝒴 ⥤ O)

/-- An object over an operator on which a group acts, with an action of the group. -/
structure ActedOver {o : O} (ρ : G → (o ⟶ o)) where
  /-- The object. -/
  obj : 𝒴
  obj_eq : Q.obj obj = o
  /-- The action. -/
  move (σ : G) : obj ≅ obj
  isHomLift_move (σ : G) : Q.IsHomLift (ρ σ) (move σ).hom
  move_mul (σ τ : G) : (move (σ * τ)).hom = (move σ).hom ≫ (move τ).hom

end Objects

section Lift

variable {S S' O : Type w} [Category.{0} S] [Category.{0} S'] [Category.{0} O] {F : S ⥤ O}
  {h : Action G F} {𝒴 : Type*} [Category* 𝒴] {Q : 𝒴 ⥤ O}

/-- It is an object over the elements of the group. -/
def ActedOver.lift {e : S} (X : ActedOver Q fun σ => (h.act σ).app e) :
    ActedObject (fun σ : G => moveBase (κ := functor h) (κ' := functor h) Q
      ((translate.{w} σ).prod (𝟭 S)) rfl) fun σ τ => moveBase_comp Q (translate_prod_comp σ τ) :=
  (start e).lift Q (κ := functor h) (fun _ => rfl) X.obj_eq X.move (fun σ => by
    have e : (functor h).map ((start e).move σ).hom = (h.act σ).app e :=
      (congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _)
    exact e ▸ X.isHomLift_move σ) X.move_mul

section

variable {x y : S} {X : ActedOver Q fun σ => (h.act σ).app x}
  {Y : ActedOver Q fun σ => (h.act σ).app y}

/-- Maps of such objects. -/
def ActedOver.liftMap (g : x ⟶ y) (φ : X.obj ⟶ Y.obj) (hφ : Q.IsHomLift (F.map g) φ) :
    X.lift.obj ⟶ Y.lift.obj where
  base := (𝟙 _, g)
  total := φ
  isHomLift := by
    have e : (functor h).map (Prod.mkHom (𝟙 (⟨1⟩ : Deck.{w} G)) g) = F.map g :=
      (congrArg (fun t => NatTrans.app t _ ≫ _) h.act_one).trans (Category.id_comp _)
    exact e ▸ hφ

theorem ActedOver.isEquivariant_liftMap {g : x ⟶ y} {φ : X.obj ⟶ Y.obj}
    (hφ : Q.IsHomLift (F.map g) φ) (h' : ∀ σ, (X.move σ).hom ≫ φ = φ ≫ (Y.move σ).hom) :
    X.lift.IsEquivariant Y.lift (X.liftMap g φ hφ) := fun σ => by
  refine BaseChange.Hom.ext (Prod.ext (Subsingleton.elim _ _) ?_) (h' σ)
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end

variable (T : S' ⥤ S) {x : S'} (X : ActedOver Q fun σ => (h.act σ).app (T.obj x))

/-- Objects with an action over values of a functor. -/
theorem ActedOver.isEquivariant_along :
    (X.lift (h := h)).IsEquivariant
      ((ActedOver.lift (h := h.along T) X).map (moveBase (κ := functor h)
        (κ' := functor (h.along T)) Q ((𝟭 (Deck.{w} G)).prod T) rfl) fun _ => rfl) (𝟙 _) :=
  fun σ => by
  let M := ActedOver.lift (h := h.along T) X
  let t := moveBase (κ := functor h) (κ' := functor (h.along T)) Q ((𝟭 (Deck.{w} G)).prod T) rfl
  have h₁ := (congrArg (t.map (M.move σ).hom ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id _)
  refine Eq.trans ?_ ((Category.id_comp _).trans h₁).symm
  refine BaseChange.Hom.ext (Prod.ext (Subsingleton.elim _ _) ?_) ?_
  · exact (Category.comp_id _).trans (T.map_id x).symm
  · exact Category.comp_id _

end Lift

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k}
  {S S' O : Type (u + 1)} [Category.{0} S] [Category.{0} S'] [Category.{0} O] {F : S ⥤ O}

section

variable (h : Action G F) {π : O ⥤ FinPtd.{u + 1}} {Φ : S ⥤ FinPtd.{u + 1}}
  (ι : PositionEmbedding Φ (F ⋙ π) (𝟭 FinPtd.{u + 1})) {W : SSet.{u + 1}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ DGAlgebra k) (s : G → (Y ⟶ Y))

/-- **Points over the operations of an action** whose output is read, at the points of a prestack on
which the group acts. -/
structure PointAction where
  act_positions (σ : G) (e : S) : π.map ((h.act σ).app e) = 𝟙 _
  /-- The points. -/
  points : nerve (KeptOperation (actedPositions h ι act_positions)) ⊗
    (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W
  points_operation : points ≫ ω = fst _ _ ≫ nerveMap
    (KeptOperation.toWhole (actedPositions h ι act_positions) ⋙ Operation.along (functor h) π)
  points_base : points ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y
  translate_points (σ : G) : nerveMap (KeptOperation.along (actedPositions h ι act_positions)
    ((translate σ).prod (𝟭 S))) ▷ _ ≫ points = _ ◁ Prestack.dgPointsMap (s σ) ≫ points

variable {h ω β s} {Φ' : S' ⥤ FinPtd.{u + 1}}

/-- Points over all operations are points over those between some operators whose output is read. -/
def PointAction.ofPoints {a : nerve (Operation (functor h ⋙ π)) ⊗
      (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along (functor h) π))
    (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    (ha : ∀ σ, nerveMap (translateOperation h π σ) ▷ _ ≫ a =
      _ ◁ Prestack.dgPointsMap (s σ) ≫ a)
    (hπ : ∀ σ e, π.map ((h.act σ).app e) = 𝟙 _) (T : S' ⥤ S)
    (ι : PositionEmbedding Φ' ((T ⋙ F) ⋙ π) (𝟭 FinPtd.{u + 1})) :
    PointAction (h.along T) ι ω β s where
  act_positions σ e := hπ σ (T.obj e)
  points := nerveMap (KeptOperation.toWhole (actedPositions (h.along T) ι fun σ e =>
    hπ σ (T.obj e)) ⋙ Operation.along ((𝟭 (Deck.{u + 1} G)).prod T) (functor h ⋙ π)) ▷ _ ≫ a
  points_operation := by
    rw [Category.assoc, hω, whiskerRight_fst_assoc]
    rfl
  points_base := by rw [Category.assoc, hβ, whiskerRight_snd_assoc]
  translate_points σ := by
    let A := nerveMap (KeptOperation.toWhole (actedPositions (h.along T) ι fun σ e =>
      hπ σ (T.obj e)) ⋙ Operation.along ((𝟭 (Deck.{u + 1} G)).prod T) (functor h ⋙ π))
    have e : nerveMap (KeptOperation.along (actedPositions (h.along T) ι fun σ e =>
        hπ σ (T.obj e)) ((translate σ).prod (𝟭 S'))) ≫ A =
      A ≫ nerveMap (translateOperation h π σ) := rfl
    have e' := (comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ (Prestack.dgPoints Y).toSSet)
      e).trans (comp_whiskerRight A _ _))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) e').trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (A ▷ _ ≫ ·) (ha σ)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) (whisker_exchange A _).symm).trans
      (Category.assoc _ _ _))

end

variable {h : Action G F} {π : O ⥤ FinPtd.{u + 1}} {Φ : S ⥤ FinPtd.{u + 1}}
  {ι : PositionEmbedding Φ (F ⋙ π) (𝟭 FinPtd.{u + 1})} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {s : G → (Y ⟶ Y)}
  (R : PointAction h ι ω β s) {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O}
  {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q)
  (hq : IsCoCartesianFibration q)

/-- The functor of readings. -/
@[reducible] def PointAction.read : BaseChange (functor h) (indexFunctor q) ⥤
    ((SSet.truncation 2).obj (valueTensor Y).total).HomotopyCategory :=
  readPositions hj (actedPositions h ι R.act_positions) R.points_operation R.points_base hq

/-- Readings at moved points. -/
theorem PointAction.moveBase_read (σ : G) :
    moveBase (indexFunctor q) ((translate σ).prod (𝟭 _)) rfl ⋙ R.read hj hq =
      R.read hj hq ⋙ mapHo (pullValues (s σ)) :=
  moveBase_readPositions hj (actedPositions h ι R.act_positions) R.points_operation R.points_base hq
    ((translate σ).prod (𝟭 S)) R.points_operation R.points_base (R.translate_points σ)

section Components

variable {x y : S} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ))

/-- **The components** of an object with an action. -/
def PointAction.component (X : ActedOver (indexFunctor q) fun σ => (h.act σ).app x) :
    ActedTuple hs :=
  X.lift.map (R.read hj hq) (R.moveBase_read hj hq)

variable {X : ActedOver (indexFunctor q) fun σ => (h.act σ).app x}
  {X' : ActedOver (indexFunctor q) fun σ => (h.act σ).app y}

/-- **Operations that respect the actions** are read as maps of components that do. -/
theorem PointAction.isEquivariant_map {g : x ⟶ y} {φ : X.obj ⟶ X'.obj}
    (hφ : (indexFunctor q).IsHomLift (F.map g) φ)
    (h' : ∀ σ, (X.move σ).hom ≫ φ = φ ≫ (X'.move σ).hom) :
    (R.component hj hq hs X).IsEquivariant (R.component hj hq hs X')
      ((R.read hj hq).map (X.liftMap g φ hφ)) :=
  (ActedOver.isEquivariant_liftMap hφ h').map _ _

end Components

variable {s' : G → (Y' ⟶ Y')} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {hs' : ∀ σ τ, s' σ ≫ s' τ = s' (σ * τ)} {t : Y ⟶ Y'}

/-- Inverse images of tuples of values with an action. -/
@[reducible] def _root_.SatakeTheory.MainEquivalence.ActedTuple.pull (M : ActedTuple hs')
    (ht : ∀ σ, s σ ≫ t = t ≫ s' σ) : ActedTuple hs :=
  M.map (mapHo (pullValues t)) fun σ => (pullValues_comp rfl).trans
    ((congrArg (fun f => mapHo (pullValues f)) (ht σ).symm).trans (pullValues_comp rfl).symm)

variable {R} {T : S' ⥤ S} {x : S'} (X : ActedOver (indexFunctor q) fun σ => (h.act σ).app (T.obj x))
  {R' : PointAction (h.along T) (ι.along T) ω β s'}
  (hR : nerveMap (KeptOperation.along (actedPositions h ι R.act_positions)
    ((𝟭 (Deck.{u + 1} G)).prod T)) ▷ _ ≫ R.points = _ ◁ Prestack.dgPointsMap t ≫ R'.points)
  (ht : ∀ σ, s σ ≫ t = t ≫ s' σ)

include hR in
/-- Readings are natural in the operators and in the prestack. -/
theorem PointAction.read_along :
    moveBase (κ := functor h) (κ' := functor (h.along T)) (indexFunctor q)
        ((𝟭 (Deck.{u + 1} G)).prod T) rfl ⋙ R.read hj hq =
      R'.read hj hq ⋙ mapHo (pullValues t) :=
  moveBase_readPositions hj (actedPositions h ι R.act_positions) R.points_operation R.points_base hq
    ((𝟭 (Deck.{u + 1} G)).prod T) R'.points_operation R'.points_base hR

include hR in
theorem PointAction.obj_component_along : (R.component hj hq hs X).obj =
    ((R'.component hj hq hs' X).pull (hs := hs) ht).obj := by
  have h₁ := Functor.congr_obj (R.read_along hj hq hR) (ActedOver.lift (h := h.along T) X).obj
  exact h₁

/-- **Components are natural** in the operators and in the prestack. -/
theorem PointAction.isEquivariant_along : (R.component hj hq hs X).IsEquivariant
    ((R'.component hj hq hs' X).pull (hs := hs) ht)
      (eqToHom (R.obj_component_along hj hq X hR ht)) := by
  have h₁ := (ActedOver.isEquivariant_along T X).map (R.read hj hq) (R.moveBase_read hj hq)
    (hQ := fun σ τ => pullValues_comp (hs σ τ))
  have h₂ := (ActedOver.lift (h := h.along T) X).isEquivariant_eqToHom_square
    (t := moveBase (κ := functor h) (κ' := functor (h.along T)) (indexFunctor q)
      ((𝟭 (Deck.{u + 1} G)).prod T) rfl)
    (hO := fun σ τ => moveBase_comp (indexFunctor q) (translate_prod_comp σ τ)) (fun _ => rfl)
    (R.moveBase_read hj hq) (hQ := fun σ τ => pullValues_comp (hs σ τ))
    (R'.moveBase_read hj hq) (hR := fun σ τ => pullValues_comp (hs' σ τ))
    (fun σ => (pullValues_comp rfl).trans
      ((congrArg (fun f => mapHo (pullValues f)) (ht σ).symm).trans (pullValues_comp rfl).symm))
    (R.read_along hj hq hR)
  have h₃ := h₁.comp h₂
  refine Eq.mp (congrArg _ ?_) h₃
  exact (congrArg (· ≫ _) ((R.read hj hq).map_id _)).trans (Category.id_comp _)

end Deck

end SatakeTheory.MainEquivalence

end
