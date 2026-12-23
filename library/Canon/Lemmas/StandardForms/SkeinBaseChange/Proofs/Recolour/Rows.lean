/-
Rows bracketed to the right: places, points, changed colours and rebracketings.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.TubeSystem

/-!
# Rows bracketed to the right

The entries of such a row sit at known places, and their rebracketing is the identity.

## Main results

* `StandardForms.SkeinBaseChange.places_listRow`, `rowY_listRow`: the places of the entries.
* `StandardForms.SkeinBaseChange.column_mapSigned`: the lines over recoloured rows.
* `StandardForms.SkeinBaseChange.arrow_rowIso_listRow`: the rebracketing is the identity.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u}

/-- The places of a row bracketed to the right. -/
theorem places_listRow : ∀ l : List (C × Bool),
    places (listRow l) = (List.range l.length).map (listPlace l.length)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := places_listRow (b :: l)
    simp only [listRow, places, List.map_cons, List.map_nil, List.singleton_append] at ih ⊢
    rw [ih, List.map_map]
    conv_rhs => rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- The second coordinates of the points of a row bracketed to the right. -/
theorem rowY_listRow (l : List (C × Bool)) (j : Fin (ends (listRow l)).length) :
    rowY (listRow l) j = ((listPlace l.length j).app (1 / 2, 1 / 2)).2 := by
  simp only [rowY, places_listRow, List.getElem_map, List.getElem_range]

/-- The entries of a row bracketed to the right. -/
theorem rowEnd_listRow (l : List (C × Bool)) (j : Fin (ends (listRow l)).length) :
    rowEnd (listRow l) j = l[j.1]'(lt_of_lt_of_eq j.2 (congrArg List.length (ends_listRow l))) := by
  simp only [rowEnd, ends_listRow]

/-- The lines over a row bracketed to the right stand over the places of its entries. -/
theorem exists_of_mem_column_listRow {l : List (C × Bool)}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (boundary (listRow l)).column) :
    ∃ i : Fin l.length, z.1.1 = 1 / 2 ∧
      z.1.2.1 = ((listPlace l.length i).app (1 / 2, 1 / 2)).2 := by
  obtain ⟨a, ha, -, -, -, -, h1, h2, -⟩ := hz
  obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 ha
  exact ⟨⟨j, lt_of_lt_of_eq j.2 (congrArg List.length (ends_listRow l))⟩, h1,
    h2.trans (rowY_listRow l j)⟩

section Map

variable [Category.{v} C] {V : Type u'} [Category.{v'} V] (F : C ⥤ V)

/-- A row bracketed to the right with the colours carried along. -/
theorem mapRow_listRow : ∀ l : List (C × Bool),
    (mapRow F).obj (listRow l) = listRow (l.map (mapSigned F))
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    change FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (mapSigned F a))
      ((mapRow F).obj (listRow (b :: l))) = _
    rw [mapRow_listRow (b :: l)]
    rfl

/-- A coloured point of space with the colour carried along. -/
def mapPoint (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V :=
  (z.1, z.2.1, z.2.2.1, F.obj z.2.2.2)

/-- The lines over carried points are the carried lines. -/
theorem column_of_pts {A : Boundary C} {B : Boundary V} (h : B.pts = mapPt F '' A.pts) :
    B.column = mapPoint F '' A.column := by
  ext z
  constructor
  · rintro ⟨_, hb, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩
    rw [h] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, c⟩ := z
    dsimp only [mapPt] at e1 e2 e3 e4 e5 e6 e7 e8
    subst e8
    exact ⟨((p1, p2, p3), (v1, v2, v3), (n1, n2, n3), a.2.2.1),
      ⟨a, ha, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨a, ha, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩, rfl⟩
    exact ⟨mapPt F a, h ▸ mem_image_of_mem _ ha, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7,
      congrArg F.obj e8⟩

/-- The lines over a row in carried colours. -/
theorem column_mapSigned (l : List (C × Bool)) :
    (boundary (listRow (l.map (mapSigned F)))).column =
      mapPoint F '' (boundary (listRow l)).column := by
  rw [← mapRow_listRow]
  exact column_of_pts F (pts_boundary_mapRow F _)

end Map

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The rebracketing of a row bracketed to the right is the identity. -/
theorem arrow_rowIso_listRow (l : List (C × Bool)) :
    Arrow.mk (rowIso (listRow l)).hom = Arrow.mk (𝟙 (RibbonDiagramB.obj (listRow l))) := by
  obtain ⟨r, hr⟩ := exists_rowMap_eq_rowIso (listRow l)
  have h : r = eqToHom (congrArg listRow (ends_listRow l)) := Subsingleton.elim _ _
  subst h
  refine hr.symm.trans ?_
  have key : ∀ {X X' : FreeMonoidalCategory (C × Bool)} (e : X = X'),
      Arrow.mk (rowMap (eqToHom e)) = Arrow.mk (𝟙 (RibbonDiagramB.obj X')) := by
    intro X X' e
    subst e
    exact congrArg Arrow.mk (rowMap_id _)
  exact key _

/-- The arrow of a coupon between rows bracketed to the right is its morphism. -/
theorem arrow_coupon_listRow (l l' : List (C × Bool))
    (f : RibbonDiagramB.obj (listRow l) ⟶ RibbonDiagramB.obj (listRow l')) :
    Arrow.mk ((rowIso (listRow l)).hom ≫ f ≫ (rowIso (listRow l')).inv) = Arrow.mk f := by
  have key : ∀ {A A' B B' : C} (i : A' ≅ A) (i' : B' ≅ B) (f : A ⟶ B),
      Arrow.mk i.hom = Arrow.mk (𝟙 A) → Arrow.mk i'.hom = Arrow.mk (𝟙 B) →
        Arrow.mk (i.hom ≫ f ≫ i'.inv) = Arrow.mk f := by
    intro A A' B B' i i' f h h'
    obtain rfl : A' = A := congrArg (fun φ : Arrow C => φ.left) h
    obtain rfl : B' = B := congrArg (fun φ : Arrow C => φ.left) h'
    obtain rfl : i = Iso.refl _ := Iso.ext (Arrow.mk_injective _ _ h)
    obtain rfl : i' = Iso.refl _ := Iso.ext (Arrow.mk_injective _ _ h')
    simp
  exact key _ _ f (arrow_rowIso_listRow l) (arrow_rowIso_listRow l')

end StandardForms.SkeinBaseChange

end
