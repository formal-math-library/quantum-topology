/-
Readings in a frame of a family are tuples of readings in frames of its members.
-/
import Canon.Lemmas.PrOperad.Reading.Members

/-!
# Tuples of readings

* `IsOperadic.toMember`: the projection of the frame of a family to that of a member.
* `IsOperadic.tuple r`: the reading with the components `r j`, which depend on different members;
  `tuple_comp_toMember`, and `hom_ext`: a reading is determined by its components.
* `IsOperadic.cellApp_cell`: the components of the isomorphism of a path.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hC → Prop} {k : Type w} [CommRing k]
  {D : CellMap k (familyPart Q : SSet.{w + 2})}

theorem cancel_iso_aux {A : Type*} [Category A] {P Q R : A} {c a : P ⟶ Q} {m : Q ⟶ R}
    (hm : IsIso m) {b : P ⟶ R} (h : c ≫ m = b ≫ 𝟙 R) (hb : b = a ≫ m) : c = a :=
  (cancel_mono m).1 (h.trans ((Category.comp_id b).trans hb))

theorem isIso_map_cellApp {X Y : PrOp.Fam.{w} k} {B : CategoryTheory.Pr.{w, w, w+1} k}
    {f g : X ⟶ Y} (a : f ⟶ g) (L : Y ⟶ single B) (x : X.total) :
    IsIso ((Hom.multi L).map (cellApp a x)) :=
  have := isIso_cellApp a x
  inferInstance

theorem MemberFrame.mk_congr {M : C} {B : CategoryTheory.Pr.{w, w, w+1} k} (A : MemberFrame D M B)
    {F : Frame D} {f : F.pt.1 ⟶ OperadicNerve.Fam.singleObj U hC M} {g g' : F.fam ⟶ single B}
    (e : g = g') {i : F.lift ≫ g ⟶ readHom D (Y := ⟨_, A.mem⟩) f ≫ A.lift}
    {i' : F.lift ≫ g' ⟶ readHom D (Y := ⟨_, A.mem⟩) f ≫ A.lift}
    (hi : ∀ x, HEq (cellApp i x 0) (cellApp i' x 0)) :
    (⟨f, g, i⟩ : F ⟶ A.frame) = ⟨f, g', i'⟩ := by
  subst e
  refine congrArg (Frame.Reading.mk (F := F) (G := A.frame) f g)
    (PrOp.Fam.cell_ext fun x => funext fun j => ?_)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact eq_of_heq (hi x)

namespace IsOperadic

variable (h : IsOperadic D) {X : {X : OperadicNerve.Fam U hC // Q X}}
  {B : Fin X.1.1 → CategoryTheory.Pr.{w, w, w+1} k} (A : ∀ j, MemberFrame D (X.1.2 j) (B j))

/-- The projection of the frame of a family to that of a member. -/
def toMember (j : Fin X.1.1) : h.frame X A ⟶ (A j).frame where
  hom := OperadicNerve.Fam.memberHom X.1 j
  read := Hom.proj (of B) j
  iso := tupleProj (Y := of B) (h.disjoint_lift X A) j

variable {A} {G : Frame D}

/-- The members of readings in different members depend on different variables. -/
structure IsApart (r : ∀ j, G ⟶ (A j).frame) : Prop where
  hom : ∀ i j j', OperadicNerve.Fam.Hom.index (r j).hom i = some 0 →
    OperadicNerve.Fam.Hom.index (r j').hom i = some 0 → j = j'
  read : ∀ i j j', Hom.index (r j).read i = some 0 → Hom.index (r j').read i = some 0 → j = j'

/-- The reading with given components. -/
def tuple (r : ∀ j, G ⟶ (A j).frame) (hr : IsApart r) : G ⟶ h.frame X A where
  hom := OperadicNerve.Fam.Hom.tuple fun j => (r j).hom
  read := Hom.tuple (Y := of B) (fun j => (r j).read) hr.read
  iso := tupleCell (Y := of B) hr.read (h.disjoint_lift X A) fun j => (r j).iso ≫
    whiskerRight (readComp D (Z := ⟨_, (A j).mem⟩) _ (OperadicNerve.Fam.memberHom X.1 j) _
      (OperadicNerve.Fam.Hom.tuple_comp_memberHom hr.hom j)) (A j).lift

theorem cellApp_tuple_iso (r : ∀ j, G ⟶ (A j).frame) (hr : IsApart r)
    (x : (readObj D G.pt).total) (j : Fin X.1.1) :
    cellApp (h.tuple r hr).iso x j = cellApp (r j).iso x 0 ≫
      (Hom.multi (A j).lift).map (cellApp (readComp D (Z := ⟨_, (A j).mem⟩) _
        (OperadicNerve.Fam.memberHom X.1 j) _
        (OperadicNerve.Fam.Hom.tuple_comp_memberHom hr.hom j)) x) := by
  exact congrArg (cellApp (r j).iso x 0 ≫ ·) (congrFun (cellApp_whiskerRight _ (A j).lift x) 0)

theorem tuple_comp_toMember (r : ∀ j, G ⟶ (A j).frame) (hr : IsApart r) (j : Fin X.1.1) :
    h.tuple r hr ≫ h.toMember A j = r j := by
  refine (Frame.Reading.mk_compIso (h.tuple r hr) (h.toMember A j)
    (OperadicNerve.Fam.Hom.tuple_comp_memberHom hr.hom j)).symm.trans
      ((A j).mk_congr (Hom.tuple_comp_proj (Y := of B) hr.read j) fun x => heq_of_eq ?_)
  exact cancel_iso_aux (isIso_map_cellApp _ (A j).lift x)
    (congrFun (Frame.cellApp_compIso (h.tuple r hr) (h.toMember A j) (r j).hom
      (OperadicNerve.Fam.Hom.tuple_comp_memberHom hr.hom j) x) 0) (h.cellApp_tuple_iso r hr x j)

/-- A reading in the frame of a family is determined by its components. -/
theorem hom_ext {f g : G ⟶ h.frame X A} (hfg : ∀ j, f ≫ h.toMember A j = g ≫ h.toMember A j) :
    f = g := by
  obtain ⟨f, f', i⟩ := f
  obtain ⟨g, g', i'⟩ := g
  obtain rfl : f = g := OperadicNerve.Fam.hom_ext_memberHom _ _ fun j =>
    congrArg Frame.Reading.hom (hfg j)
  obtain rfl : f' = g' := Hom.ext_proj (Y := of B) fun j => congrArg Frame.Reading.read (hfg j)
  refine congrArg (Frame.Reading.mk (F := G) (G := h.frame X A) f f')
    (PrOp.Fam.cell_ext fun x => funext fun j => ?_)
  have key : ∀ i : G.lift ≫ f' ⟶ readHom D f ≫ (h.frame X A).lift, cellApp i x j =
      (cellApp (Frame.compIso ⟨f, f', i⟩ (h.toMember A j) _ rfl) x ≫
        (Hom.functor (A j).lift).map (cellApp (readComp D f (h.toMember A j).hom _ rfl) x)) 0 :=
    fun i => ((congrFun (Frame.cellApp_compIso ⟨f, f', i⟩ (h.toMember A j) _ rfl x) 0).trans
      (Category.comp_id _)).symm
  have e : Frame.compIso ⟨f, f', i⟩ (h.toMember A j) _ rfl =
      Frame.compIso ⟨f, f', i'⟩ (h.toMember A j) _ rfl :=
    eq_of_heq (Frame.Reading.mk.inj (hfg j)).2.2
  rw [key i, key i', e]

/-- The components of the isomorphism of a path. -/
theorem cellApp_cell {f g : G ⟶ h.frame X A} (δ : Path f.hom g.hom) (x : G.fam.total)
    (j : Fin X.1.1) :
    cellApp (Frame.cell f g δ) x j = cellApp (Frame.cell (f ≫ h.toMember A j) (g ≫ h.toMember A j)
      (pathPostcomp (fullPart Q).continuous_comp δ (h.toMember A j).hom rfl rfl)) x 0 :=
  (congrFun ((congrArg (cellApp · x) (Frame.cell_postcomp (h.toMember A j) δ)).trans
    (cellApp_whiskerRight _ _ x)) 0).symm

end IsOperadic

end FactorizationHomology.Bridge

end
