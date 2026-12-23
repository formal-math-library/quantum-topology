/-
Rebracketings of rows among the classes of ribbon diagrams.
-/
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.Lemmas.RibbonGraph.RowSlide

/-!
# Rebracketings of rows among the classes of ribbon diagrams

The boundary of a row is the sequence of its entries placed by the strips of its bracketing. So the
slides between the boundaries of two rows with one sequence compose, and the slide of a rebracketing
is its class in the monoidal category of classes of ribbon diagrams.

## Main definitions and results

* `RibbonDiagramB.strips`: the strips of the entries of a row.
* `RibbonDiagramB.isPlaced_boundary`: the boundary is the sequence placed by them.
* `RibbonDiagramB.rowSlide`: the slide between two rows with one sequence.
* `RibbonDiagramB.toHom_struct`: it is the class of the drawings of a rebracketing.
* `RibbonDiagramB.associator_eq_slide`, `RibbonDiagramB.leftUnitor_eq_slide`,
  `RibbonDiagramB.rightUnitor_eq_slide`: associators and unitors are slides.
-/

universe w v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonDiagramB

variable {C : Type u}

/-- The strips in which the entries of a row lie. -/
def strips : FreeMonoidalCategory (C × Bool) → ℕ → Block
  | .of _ => fun _ => Block.one
  | .unit => fun _ => Block.one
  | .tensor X Y => Block.join (ends X).length (strips X) (strips Y)

/-- The strips of a row follow each other. -/
theorem isStrip_strips : ∀ X : FreeMonoidalCategory (C × Bool),
    Block.IsStrip fun j : Fin (ends X).length => strips X j
  | .of _ => ⟨fun _ => Block.isRect_one, fun i j h => absurd h (by
      have : ∀ i j : Fin 1, ¬ i < j := by decide
      exact this i j)⟩
  | .unit => ⟨fun j => j.elim0, fun i => i.elim0⟩
  | .tensor X Y => Block.isStrip_join (isStrip_strips X) (isStrip_strips Y) List.length_append

/-- The boundary of a row is the sequence of its entries placed by its strips. -/
theorem isPlaced_boundary : ∀ X : FreeMonoidalCategory (C × Bool),
    (boundary X).IsPlaced (ends X) (strips X)
  | .of a => by
    show (RibbonDiagramB.point a).pts =
      ⋃ j : Fin 1, Boundary.movePt Block.one '' (Boundary.centre ([a].get j)).pts
    simp only [image_congr fun _ _ => Boundary.movePt_one _, image_id', List.get_eq_getElem]
    exact (iUnion_const _).symm.trans (iUnion_congr fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl)
  | .unit => Boundary.isPlaced_empty _
  | .tensor X Y => (isPlaced_boundary X).tensor (isPlaced_boundary Y)

/-- The strips of a row are its places. -/
theorem strips_eq_places : ∀ (X : FreeMonoidalCategory (C × Bool)) (j : ℕ)
    (h : j < (ends X).length), strips X j = (places X)[j]'((length_places X).symm ▸ h)
  | .of _, j, h => by
    obtain rfl : j = 0 := by simpa [ends] using h
    rfl
  | .unit, _, h => absurd h (by simp [ends])
  | .tensor X Y, j, h => by
    simp only [places]
    show Block.join (ends X).length (strips X) (strips Y) j = _
    by_cases hj : j < (ends X).length
    · rw [Block.join_of_lt _ _ hj,
        List.getElem_append_left (by rw [List.length_map, length_places]; exact hj),
        List.getElem_map, strips_eq_places X j hj]
    · obtain ⟨i, rfl⟩ : ∃ i, j = (ends X).length + i := ⟨j - (ends X).length, by omega⟩
      have hi : i < (ends Y).length := by
        simp only [ends, List.length_append] at h
        omega
      rw [Block.join_add,
        List.getElem_append_right (by rw [List.length_map, length_places]; omega),
        List.getElem_map, strips_eq_places Y i hi]
      simp only [List.length_map, length_places, Nat.add_sub_cancel_left]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (k : Type w) [CommRing k]

/-- The slide from the boundary of a row to that of a row with the same sequence of entries. -/
def rowSlide (X Y : FreeMonoidalCategory (C × Bool)) (h : ends X = ends Y) :
    RibbonCat.Hom k (boundary X) (boundary Y) :=
  RibbonCat.lineHom k (ends X) (isStrip_strips X)
    (h.symm ▸ isStrip_strips Y) (isPlaced_boundary X) (h.symm ▸ isPlaced_boundary Y)

/-- A slide may be read off any list equal to the entries. -/
theorem rowSlide_eq {X Y : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    {L : List (C × Bool)} (hX : ends X = L) (hY : ends Y = L) :
    rowSlide k X Y h = RibbonCat.lineHom k L (hX ▸ isStrip_strips X) (hY ▸ isStrip_strips Y)
      (hX ▸ isPlaced_boundary X) (hY ▸ isPlaced_boundary Y) := by
  subst hX
  rfl

/-- A slide to the row itself is the identity. -/
theorem rowSlide_self (X : FreeMonoidalCategory (C × Bool)) :
    rowSlide k X X rfl = RibbonCat.idHom k (boundary X) :=
  RibbonCat.lineHom_self (isStrip_strips X) (isPlaced_boundary X)

/-- Slides compose. -/
theorem stackHom_rowSlide {X Y Z : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    (h' : ends Y = ends Z) :
    RibbonCat.stackHom k (rowSlide k X Y h) (rowSlide k Y Z h') =
      rowSlide k X Z (h.trans h') := by
  rw [rowSlide_eq k h' h.symm (h'.symm.trans h.symm)]
  exact RibbonCat.stackHom_lineHom _ _ _ _ _ _

/-- Slides of juxtaposed rows juxtapose. -/
theorem tensorHom_rowSlide {X Y X' Y' : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    (h' : ends X' = ends Y') :
    RibbonCat.tensorHom k (rowSlide k X Y h) (rowSlide k X' Y' h') =
      rowSlide k (X.tensor X') (Y.tensor Y') (congrArg₂ (· ++ ·) h h') := by
  refine (RibbonCat.tensorHom_lineHom _ _ _ _ _ _ _ _).trans ?_
  unfold rowSlide
  congr 1
  show Block.join (ends X).length (strips Y) (strips Y') =
    Block.join (ends Y).length (strips Y) (strips Y')
  rw [h]

attribute [local instance] RibbonCat.monoidalCategory

/-- The boundary of a row as an object of the category of classes of diagrams. -/
abbrev boundaryObject (X : FreeMonoidalCategory (C × Bool)) : RibbonCat k C := boundary X

/-- The slide of a rebracketing. -/
abbrev slide {X Y : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y) :
    boundaryObject k X ⟶ boundaryObject k Y :=
  rowSlide k X Y h

/-- Slides compose in the category of classes. -/
theorem slide_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    (h' : ends Y = ends Z) : slide k h ≫ slide k h' = slide k (h.trans h') :=
  stackHom_rowSlide k h h'

/-- A slide to a row with the same places is the identity. -/
theorem slide_self (X : FreeMonoidalCategory (C × Bool)) : slide k (rfl : ends X = ends X) = 𝟙 _ :=
  rowSlide_self k X

/-- Slides juxtapose in the category of classes. -/
theorem slide_tensor {X Y X' Y' : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    (h' : ends X' = ends Y') :
    slide k h ⊗ₘ slide k h' = slide k (X := X.tensor X') (Y := Y.tensor Y')
      (congrArg₂ (· ++ ·) h h') :=
  tensorHom_rowSlide k h h'

/-- The associator is a slide. -/
theorem associator_eq_slide (X Y Z : FreeMonoidalCategory (C × Bool)) :
    (α_ (boundaryObject k X) (boundaryObject k Y) (boundaryObject k Z)).hom =
      slide k (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z))
        (List.append_assoc _ _ _) := by
  have hT : ends (X.tensor (Y.tensor Z)) = (ends X ++ ends Y) ++ ends Z :=
    (List.append_assoc _ _ _).symm
  refine (RibbonCat.assocHom_eq_lineHom (isPlaced_boundary X) (isPlaced_boundary Y)
    (isPlaced_boundary Z) (isStrip_strips ((X.tensor Y).tensor Z))
    (hT ▸ isStrip_strips (X.tensor (Y.tensor Z)))
    (isPlaced_boundary ((X.tensor Y).tensor Z))
    (hT ▸ isPlaced_boundary (X.tensor (Y.tensor Z)))).trans ?_
  exact (rowSlide_eq k (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z))
    hT.symm rfl hT).symm

/-- The left unitor is a slide. -/
theorem leftUnitor_eq_slide (X : FreeMonoidalCategory (C × Bool)) :
    (λ_ (boundaryObject k X)).hom =
      slide k (X := FreeMonoidalCategory.unit.tensor X) (Y := X) (List.nil_append _) :=
  RibbonCat.leftUnitorHom_eq_lineHom (isStrip_strips X) (isPlaced_boundary X) _
    (isStrip_strips (FreeMonoidalCategory.unit.tensor X))
    (isPlaced_boundary (FreeMonoidalCategory.unit.tensor X))

/-- The right unitor is a slide. -/
theorem rightUnitor_eq_slide (X : FreeMonoidalCategory (C × Bool)) :
    (ρ_ (boundaryObject k X)).hom =
      slide k (X := X.tensor FreeMonoidalCategory.unit) (Y := X) (List.append_nil _) := by
  have hS : ends (X.tensor FreeMonoidalCategory.unit) = ends X := List.append_nil _
  have hs := isStrip_strips (X.tensor FreeMonoidalCategory.unit)
  have hp := isPlaced_boundary (X.tensor FreeMonoidalCategory.unit)
  rw [hS] at hs hp
  refine (RibbonCat.rightUnitorHom_eq_lineHom (isStrip_strips X) (isPlaced_boundary X) _
    hs hp).trans ?_
  exact (rowSlide_eq k (X := X.tensor FreeMonoidalCategory.unit) (Y := X) hS hS rfl).symm

/-- The inverse of a slide is the slide back. -/
theorem inv_eq_slide {X Y : FreeMonoidalCategory (C × Bool)}
    (a : boundaryObject k X ≅ boundaryObject k Y) (h : ends X = ends Y)
    (ha : a.hom = slide k h) : a.inv = slide k h.symm := by
  rw [← Category.comp_id a.inv, ← slide_self k X, ← slide_comp k h h.symm, ← ha,
    Iso.inv_hom_id_assoc]

/-- The slide is the class of every drawing of a rebracketing. -/
theorem toHom_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    {D : Diagram (boundary X) (boundary Y)}
    (hD : D.figure = (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure) :
    D.toHom k = rowSlide k X Y (ends_eq_of_hom s) := by
  have he := ends_eq_of_hom s
  unfold rowSlide RibbonCat.lineHom RibbonCat.slideHom
  refine (RibbonCat.pathHom_eq k _ _ _ (hD.trans ?_)).symm
  refine (iSup_mem_list_eq_iSup_fin (((places X).zip (places Y)).zip (ends X))
    (by rw [List.length_zip, List.length_zip, length_places, length_places, ← he, min_self,
      min_self])
    (fun z => (RibbonDiagramB.point z.2).tubeFigure (Block.slide z.1.1 z.1.2))).trans ?_
  refine iSup_congr fun j => ?_
  simp only [List.getElem_zip, List.get_eq_getElem]
  rw [strips_eq_places X j j.2, strips_eq_places Y j (he ▸ j.2)]
  rfl

end RibbonDiagramB
