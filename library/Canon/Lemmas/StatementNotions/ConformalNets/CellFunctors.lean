/-
Nets, defects and sectors as cells of a dicategory object.
-/
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory

/-!
# Nets, defects and sectors as cells of a dicategory object

When the categories of cells of a dicategory object are those of finite conformal nets, defects
and sectors, three functors name its cells, and a structure functor equal to one on nets, defects
and sectors is that one under the names.

## Main definitions

* `StatementNotions.ConformalNets.netCell`, `StatementNotions.ConformalNets.defectCell`,
  `StatementNotions.ConformalNets.sectorCell`: the three functors.
-/

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.Dicategory

noncomputable section

namespace StatementNotions.ConformalNets

section EqualCategories

universe u v

variable {A A' B B' D D' E E' : Type u} [Category.{v} A] [Category.{v} A'] [Category.{v} B]
  [Category.{v} B'] [Category.{v} D] [Category.{v} D'] [Category.{v} E] [Category.{v} E']

/-- The functor between equal categories. -/
def functorOfEq (h : Cat.of A = Cat.of A') : A' ⥤ A :=
  Eq.rec (motive := fun (Z : Cat.{v, u}) _ => Z ⥤ A) (𝟭 A) h

/-- The name of an object is the object. -/
theorem functorOfEq_obj_heq (h : Cat.of A = Cat.of A') (x : A') :
    HEq ((functorOfEq h).obj x) x := by
  cases h
  rfl

/-- The name of a morphism is the morphism. -/
theorem functorOfEq_map_heq (h : Cat.of A = Cat.of A') {x y : A'} (f : x ⟶ y) :
    HEq ((functorOfEq h).map f) f := by
  cases h
  rfl

/-- Equal functors between equal categories. -/
theorem functorOfEq_comp (hA : Cat.of A = Cat.of A') (hB : Cat.of B = Cat.of B') {F : A ⥤ B}
    {F' : A' ⥤ B'} (h : HEq F F') : functorOfEq hA ⋙ F = F' ⋙ functorOfEq hB := by
  cases hA
  cases hB
  cases h
  rfl

/-- Composites of equal functors are equal. -/
theorem comp_heq (hA : Cat.of A = Cat.of A') (hB : Cat.of B = Cat.of B')
    (hD : Cat.of D = Cat.of D') {F : A ⥤ B} {F' : A' ⥤ B'} {G : B ⥤ D} {G' : B' ⥤ D'}
    (h : HEq F F') (h' : HEq G G') : HEq (F ⋙ G) (F' ⋙ G') := by
  cases hA
  cases hB
  cases hD
  cases h
  cases h'
  rfl

variable (hA : Cat.of A = Cat.of A') (hB : Cat.of B = Cat.of B') (hD : Cat.of D = Cat.of D')
  (hE : Cat.of E = Cat.of E') {F : A ⥤ B} {F' : A' ⥤ B'} {G : D ⥤ B} {G' : D' ⥤ B'}
  (hF : HEq F F') (hG : HEq G G') {P : StrictPullback F G ⥤ E} {P' : StrictPullback F' G' ⥤ E'}
  (hP : HEq P P')

include hB hF hG hP

/-- Equal functors on pairs, at objects. -/
theorem functorOfEq_pair_obj (x : A') (y : D') (e : F'.obj x = G'.obj y)
    (e' : F.obj ((functorOfEq hA).obj x) = G.obj ((functorOfEq hD).obj y)) :
    P.obj ⟨(functorOfEq hA).obj x, (functorOfEq hD).obj y, e'⟩ =
      (functorOfEq hE).obj (P'.obj ⟨x, y, e⟩) := by
  cases hA
  cases hB
  cases hD
  cases hE
  cases hF
  cases hG
  cases hP
  rfl

/-- Equal functors on pairs, at morphisms. -/
theorem functorOfEq_pair_map {p q : StrictPullback F' G'} (f : p ⟶ q)
    (e : F.obj ((functorOfEq hA).obj p.fst) = G.obj ((functorOfEq hD).obj p.snd))
    (e' : F.obj ((functorOfEq hA).obj q.fst) = G.obj ((functorOfEq hD).obj q.snd))
    (w : F.map ((functorOfEq hA).map f.fst) ≫ eqToHom e' =
      eqToHom e ≫ G.map ((functorOfEq hD).map f.snd)) :
    IsEqUpTo (P.map (X := ⟨(functorOfEq hA).obj p.fst, (functorOfEq hD).obj p.snd, e⟩)
        (Y := ⟨(functorOfEq hA).obj q.fst, (functorOfEq hD).obj q.snd, e'⟩)
        ⟨(functorOfEq hA).map f.fst, (functorOfEq hD).map f.snd, w⟩)
      ((functorOfEq hE).map (P'.map f)) := by
  cases hA
  cases hB
  cases hD
  cases hE
  cases hF
  cases hG
  cases hP
  exact ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

end EqualCategories

section Cells

variable {K : ConcreteTwoCategory.{1, 0}} {C : Cells K} (h : HasNetCells C.forget)

/-- A net as a 0-cell. -/
def netCell : FiniteNet ⥤ C.C₀.carrier := functorOfEq h.eq.1.1

/-- A defect as a 1-cell. -/
def defectCell : DefectObj ⥤ C.C₁.carrier := functorOfEq h.eq.1.2.1

/-- A sector as a 2-cell. -/
def sectorCell : SectorObj ⥤ C.C₂.carrier := functorOfEq h.eq.1.2.2

/-- The source of a defect. -/
theorem defectCell_source : defectCell h ⋙ C.s₀.toFunctor = DefectObj.srcFunctor ⋙ netCell h :=
  functorOfEq_comp _ _ h.eq.2.1

/-- The target of a defect. -/
theorem defectCell_target : defectCell h ⋙ C.t₀.toFunctor = DefectObj.tgtFunctor ⋙ netCell h :=
  functorOfEq_comp _ _ h.eq.2.2.1

/-- The source of a sector. -/
theorem sectorCell_source :
    sectorCell h ⋙ C.s₁.toFunctor = SectorObj.upperFunctor ⋙ defectCell h :=
  functorOfEq_comp _ _ h.eq.2.2.2.1

/-- The target of a sector. -/
theorem sectorCell_target :
    sectorCell h ⋙ C.t₁.toFunctor = SectorObj.lowerFunctor ⋙ defectCell h :=
  functorOfEq_comp _ _ h.eq.2.2.2.2

variable {A B : FiniteNet} {D E : Defect A B}

@[simp]
theorem src_defectCell (D : Defect A B) :
    C.s₀.toFunctor.obj ((defectCell h).obj ⟨A, B, D⟩) = (netCell h).obj A :=
  Functor.congr_obj (defectCell_source h) _

@[simp]
theorem tgt_defectCell (D : Defect A B) :
    C.t₀.toFunctor.obj ((defectCell h).obj ⟨A, B, D⟩) = (netCell h).obj B :=
  Functor.congr_obj (defectCell_target h) _

@[simp]
theorem src_sectorCell (H : DefectSector D E) :
    C.s₁.toFunctor.obj ((sectorCell h).obj ⟨A, B, D, E, H⟩) = (defectCell h).obj ⟨A, B, D⟩ :=
  Functor.congr_obj (sectorCell_source h) _

@[simp]
theorem tgt_sectorCell (H : DefectSector D E) :
    C.t₁.toFunctor.obj ((sectorCell h).obj ⟨A, B, D, E, H⟩) = (defectCell h).obj ⟨A, B, E⟩ :=
  Functor.congr_obj (sectorCell_target h) _

end Cells

section Operations

variable {O : FieldTheoryResults.ConformalNets.Operations} {K : ConcreteTwoCategory.{1, 0}}
  {C : Dicategory.Operations K} (h : HasNetOperations O C) {A B B' : FiniteNet}

/-- The identity of a net is its identity defect. -/
theorem idCell₁_netCell (A : FiniteNet) : C.idCell₁ ((netCell h.cells).obj A) =
    (defectCell h.cells).obj ⟨A, A, Defect.identity A⟩ :=
  Functor.congr_obj (functorOfEq_comp h.cells.eq.1.1 h.cells.eq.1.2.1 h.id₁) A

/-- The composite of two defects is their fusion. -/
theorem compH_defectCell (D : Defect A B) (E : Defect B B')
    (e : C.tgt₀ ((defectCell h.cells).obj ⟨A, B, D⟩) =
      C.src₀ ((defectCell h.cells).obj ⟨B, B', E⟩)) :
    C.compH _ _ e = (defectCell h.cells).obj ⟨A, B', O.comp D E⟩ := by
  obtain ⟨F, hF, hO⟩ := h.hcomp
  obtain ⟨-, hX, -⟩ := hO.map_eq (𝟙 (⟨A, B, D⟩ : DefectObj)) (NetIso.id B'.net)
    (DefectIsoOver.id E.net)
  refine (functorOfEq_pair_obj h.cells.eq.1.2.1 h.cells.eq.1.1 h.cells.eq.1.2.1 h.cells.eq.1.2.1
    h.cells.eq.2.2.1 h.cells.eq.2.1 hF ⟨A, B, D⟩ ⟨B, B', E⟩ rfl e).trans ?_
  exact congrArg (defectCell h.cells).obj hX

/-- The identity of a defect is its vacuum sector. -/
theorem idCell₂_defectCell (D : Defect A B) :
    C.idCell₂ ((defectCell h.cells).obj ⟨A, B, D⟩) =
      (sectorCell h.cells).obj ⟨A, B, D, D, O.vacuum D⟩ := by
  obtain ⟨F, hF, hO⟩ := h.id₂
  obtain ⟨-, hX, -⟩ := hO.map_eq (𝟙 (⟨A, B, D⟩ : DefectObj))
  exact (Functor.congr_obj (functorOfEq_comp h.cells.eq.1.2.1 h.cells.eq.1.2.2 hF) _).trans
    (congrArg (sectorCell h.cells).obj hX)

/-- The composite of two sectors is their vertical fusion. -/
theorem compV_sectorCell {D E G : Defect A B} (H : DefectSector D E) (L : DefectSector E G)
    (e : C.tgt₁ ((sectorCell h.cells).obj ⟨A, B, D, E, H⟩) =
      C.src₁ ((sectorCell h.cells).obj ⟨A, B, E, G, L⟩)) :
    C.compV _ _ e = (sectorCell h.cells).obj ⟨A, B, D, G, O.vertical H L⟩ := by
  obtain ⟨F, hF, hO⟩ := h.vcomp
  have w : SectorObj.lowerFunctor.map (𝟙 (⟨A, B, D, E, H⟩ : SectorObj)) =
    SectorObj.upperFunctor.map (𝟙 (⟨A, B, E, G, L⟩ : SectorObj)) := rfl
  obtain ⟨-, hX, -⟩ := hO.map_eq _ _ w
  refine (functorOfEq_pair_obj h.cells.eq.1.2.2 h.cells.eq.1.2.1 h.cells.eq.1.2.2 h.cells.eq.1.2.2
    h.cells.eq.2.2.2.2 h.cells.eq.2.2.2.1 hF ⟨A, B, D, E, H⟩ ⟨A, B, E, G, L⟩ rfl e).trans ?_
  exact congrArg (sectorCell h.cells).obj hX

/-- The right whisker of a sector. -/
theorem whR_sectorCell {D D' : Defect A B} (H : DefectSector D D') (E : Defect B B')
    (e : C.tgt₀ (C.src₁ ((sectorCell h.cells).obj ⟨A, B, D, D', H⟩)) =
      C.src₀ ((defectCell h.cells).obj ⟨B, B', E⟩)) :
    C.whR _ _ e =
      (sectorCell h.cells).obj ⟨A, B', O.comp D E, O.comp D' E, O.whiskerRight H E⟩ := by
  obtain ⟨F, hF, hO⟩ := h.whiskerR
  obtain ⟨-, -, -, -, hX, -⟩ := hO.map_eq (𝟙 (⟨A, B, D, D', H⟩ : SectorObj)) (NetIso.id B'.net)
    (DefectIsoOver.id E.net)
  refine (functorOfEq_pair_obj (F := (C.t₁ ≫ C.t₀).toFunctor) (G := C.s₀.toFunctor)
    (F' := SectorObj.lowerFunctor ⋙ DefectObj.tgtFunctor) (G' := DefectObj.srcFunctor)
    h.cells.eq.1.2.2 h.cells.eq.1.1 h.cells.eq.1.2.1 h.cells.eq.1.2.2
    (comp_heq h.cells.eq.1.2.2 h.cells.eq.1.2.1 h.cells.eq.1.1 h.cells.eq.2.2.2.2
      h.cells.eq.2.2.1) h.cells.eq.2.1 hF ⟨A, B, D, D', H⟩ ⟨B, B', E⟩ rfl _).trans ?_
  exact congrArg (sectorCell h.cells).obj hX

/-- The left whisker of a sector. -/
theorem whL_sectorCell (D : Defect A B) {E E' : Defect B B'} (H : DefectSector E E')
    (e : C.tgt₀ ((defectCell h.cells).obj ⟨A, B, D⟩) =
      C.src₀ (C.src₁ ((sectorCell h.cells).obj ⟨B, B', E, E', H⟩))) :
    C.whL _ _ e = (sectorCell h.cells).obj ⟨A, B', O.comp D E, O.comp D E', O.whiskerLeft D H⟩ := by
  obtain ⟨F, hF, hO⟩ := h.whiskerL
  obtain ⟨-, -, -, -, hX, -⟩ := hO.map_eq (NetIso.id A.net) (𝟙 (⟨B, B', E, E', H⟩ : SectorObj))
    (DefectIsoOver.id D.net)
  refine (functorOfEq_pair_obj (F := C.t₀.toFunctor) (G := (C.s₁ ≫ C.s₀).toFunctor)
    (F' := DefectObj.tgtFunctor) (G' := SectorObj.upperFunctor ⋙ DefectObj.srcFunctor)
    h.cells.eq.1.2.1 h.cells.eq.1.1 h.cells.eq.1.2.2 h.cells.eq.1.2.2
    h.cells.eq.2.2.1 (comp_heq h.cells.eq.1.2.2 h.cells.eq.1.2.1 h.cells.eq.1.1
      h.cells.eq.2.2.2.1 h.cells.eq.2.1) hF ⟨A, B, D⟩ ⟨B, B', E, E', H⟩ rfl _).trans ?_
  exact congrArg (sectorCell h.cells).obj hX

/-- The upper left identity of a defect is its left identity sector. -/
theorem leftIdCell_defectCell (D : Defect A B) :
    C.leftIdCell ((defectCell h.cells).obj ⟨A, B, D⟩) =
      (sectorCell h.cells).obj ⟨A, B, O.comp (Defect.identity A) D, D, O.leftUnit D⟩ := by
  obtain ⟨_, _, _, F, _, hO, -, hF, -⟩ := h.identities
  obtain ⟨-, -, -, hX, -⟩ := hO.twist.2 (𝟙 (⟨A, B, D⟩ : DefectObj))
  exact (Functor.congr_obj (functorOfEq_comp h.cells.eq.1.2.1 h.cells.eq.1.2.2 hF) _).trans
    (congrArg (sectorCell h.cells).obj hX)

/-- The upper right identity of a defect is its right identity sector. -/
theorem rightIdCell_defectCell (D : Defect A B) :
    C.rightIdCell ((defectCell h.cells).obj ⟨A, B, D⟩) =
      (sectorCell h.cells).obj ⟨A, B, O.comp D (Defect.identity B), D, O.rightUnit D⟩ := by
  obtain ⟨_, _, _, _, F, -, hO, -, hF⟩ := h.identities
  obtain ⟨_, _, -, -, hu⟩ := hO.exists_twist
  obtain ⟨-, -, -, hX, -⟩ := hu (𝟙 (⟨A, B, D⟩ : DefectObj))
  exact (Functor.congr_obj (functorOfEq_comp h.cells.eq.1.2.1 h.cells.eq.1.2.2 hF) _).trans
    (congrArg (sectorCell h.cells).obj hX)

end Operations

end StatementNotions.ConformalNets
