import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPointTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SectionEquivalence
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Restriction
import Canon.Other.Proofs.HigherCategory.Morita.BimoduleFamily
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation

/-!
# Choices at a vertex

Over a bordism with one label, the values of a choice on the pieces over boxes are equivalent to
its family of composite algebras along the boxes, also after the family is made degenerate in a
last index.

## Main results

* `Canon.Bordism.PreChoice.isEquivalentTo_atVertex`
* `Canon.Bordism.choices.toSection_ofCell_intoAmbient`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

variable {n : ℕ}

namespace Bordism

/-- A family with last index `[0]`, degenerate in the last index and taken at a vertex, is the
family at the chains over its only vertex. -/
theorem app_atVertex_toSnocZero {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {v : MultiSimplex (n + 1)}
    (x : NerveSection (moritaProjection
      ((MultiSimplex.snocZero n).obj ((MultiSimplex.firstIndices n).obj v)) ⦋0⦌) F)
    (r : Fin ((v (Fin.last n)).len + 1)) {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ).obj d) :
    HEq (((x.transport (𝟙 F) (MultiSimplex.toSnocZero v) (𝟙 _)).atVertex r 0).app σ)
      (x.app ((toMoritaDomain ((MultiSimplex.firstIndices n).obj v) ⦋0⦌).app d
        (σ ⋙ (𝟭 _).prod' ((Functor.const _).obj (0 : Fin 1))))) := by
  refine NerveSection.app_heq x (Prod.ext ?_ (Prod.ext ?_ ?_))
  · have h : (MultiSimplex.firstIndices n).map (MultiSimplex.toSnocZero v) =
        MultiSimplex.toFirstSnoc ((MultiSimplex.firstIndices n).obj v) := funext fun i ↦ by
      simp [MultiSimplex.firstIndices, MultiSimplex.toSnocZero, MultiSimplex.toFirstSnoc]
    show σ ⋙ (Over.map ((MultiSimplex.firstIndices n).map (MultiSimplex.toSnocZero v))).op = _
    rw [h]
    rfl
  · refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ ?_)))
    have : Subsingleton (Fin (((MultiSimplex.snocZero n).obj
        ((MultiSimplex.firstIndices n).obj v) (Fin.last n)).len + 1)) := by
      rw [MultiSimplex.snocZero_obj_last]; exact inferInstanceAs (Subsingleton (Fin 1))
    exact Subsingleton.elim _ _
  · exact SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- A family with last index `[0]`, made degenerate in the last index, takes the same values at
all parameters. -/
theorem heq_app_toSnocZero {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {v : MultiSimplex (n + 1)}
    (x : NerveSection (moritaProjection
      ((MultiSimplex.snocZero n).obj ((MultiSimplex.firstIndices n).obj v)) ⦋0⦌) F)
    {m : SimplexCategoryᵒᵖ} (σ : (nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ).obj m)
    (u : (SSet.stdSimplex.obj (v (Fin.last n))).obj m) (w : (Δ[0] : SSet.{0}).obj m)
    (p : (SSet.stdSimplex.obj (v (Fin.last n))).obj m × (Δ[0] : SSet.{0}).obj m) :
    HEq ((x.transport (𝟙 F) (MultiSimplex.toSnocZero v) (𝟙 _)).app (m := m) (σ, u, w))
      ((x.transport (𝟙 F) (MultiSimplex.toSnocZero v) (𝟙 _)).app (m := m) (σ, p)) := by
  have : Subsingleton (Fin (((MultiSimplex.snocZero n).obj
      ((MultiSimplex.firstIndices n).obj v) (Fin.last n)).len + 1)) := by
    rw [MultiSimplex.snocZero_obj_last]; exact inferInstanceAs (Subsingleton (Fin 1))
  refine NerveSection.app_heq x (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)))
  · exact SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

variable {S : SymmetricMonoidalQuasicategory.{u}} {k : MultiSimplex n}

/-- The boxes with their only label. -/
abbrev labelled (I : IntervalGrid (fun i ↦ (k i).len) 0) :
    FamilyBoxes k (a := ⦋0⦌) I ⥤ FamilyBoxes k (a := ⦋0⦌) I × Under (SegalGamma.mk 1) :=
  (𝟭 _).prod' ((Functor.const _).obj (Under.mk (𝟙 _)))

/-- The identification of one copy of the edges with the edges. -/
def oneLabel (I : IntervalGrid (fun i ↦ (k i).len) 0) :
    labelled I ⋙ boxesIndex (SegalGamma.mk 1) k I ⟶
      FamilyBoxes.toOver k I ⋙ CategoryTheory.Prod.fst _ _ ⋙ (Over.forget k).op ⋙
        SegalGamma.ofSimplices n where
  app _ := SegalGamma.oneSmash _
  naturality _ _ _ := SegalGamma.oneSmash_naturality _

/-- The arrows from labelled boxes to the bottom. -/
def unitArrow (I : IntervalGrid (fun i ↦ (k i).len) 0) :
    labelled (k := k) I ⋙ boxesIncl (SegalGamma.mk 1) k I ⟶
      labelled I ⋙ (FamilyBoxes.toOver k I).prod (𝟭 _) ⋙ bottomIncl (SegalGamma.mk 1) k I where
  app X := ((FunctorCollage.unit (FamilyBoxes.toOver k I)).app X, 𝟙 _)
  naturality _ _ f := Prod.ext ((FunctorCollage.unit (FamilyBoxes.toOver k I)).naturality f)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem unitArrow_index (I : IntervalGrid (fun i ↦ (k i).len) 0) :
    Functor.uncurry.obj (ComposableArrows.mk₁ (unitArrow (k := k) I)) ⋙
        choiceIndex (SegalGamma.mk 1) k (a := ⦋0⦌) I =
      CategoryTheory.Prod.snd (Fin 2) _ ⋙ labelled I ⋙ boxesIndex (SegalGamma.mk 1) k I := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, X⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 =>
      exact heq_of_eq ((congrArg (choiceIndex (SegalGamma.mk 1) k I).map
        (Category.id_comp _)).trans rfl)
    | 0, 1 =>
      refine heq_of_eq (congrArg (bottomIndex (SegalGamma.mk 1) k _).map ?_)
      refine Prod.ext ?_ (Category.id_comp _)
      exact (congrArg ((collapse k I).map) (FunctorCollage.unit_comp _)).trans (Category.id_comp _)
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 =>
      exact heq_of_eq ((congrArg (choiceIndex (SegalGamma.mk 1) k I).map
        (Category.id_comp _)).trans rfl)

/-- At a vertex, the values on the pieces of a choice are equivalent to its family along the
boxes, degenerate in the last index. -/
theorem PreChoice.isEquivalentTo_atVertex {V : PieceValues n S} {v : MultiSimplex (n + 1)}
    {b : StructuredFamily (framingStructure n) 1
      (fun i ↦ ((MultiSimplex.firstIndices n).obj v i).len) ⦋0⦌}
    (P : PreChoice (m := SegalGamma.mk 1) (k := (MultiSimplex.firstIndices n).obj v)
      (a := ⦋0⦌) V b) (r : Fin ((v (Fin.last n)).len + 1)) :
    (NerveSection.pushAlong (K := 𝟭 SegalGamma)
        ((V.value b).restrictAlong (labelled b.family.intervals) rfl)
        (oneLabel b.family.intervals)).IsEquivalentTo
      fun {d} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app d
        (((P.toFamily.transport (𝟙 _) (MultiSimplex.toSnocZero v) (𝟙 _)).atVertex r 0).app (m := d)
          (c ⋙ FamilyBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals ⋙
            CategoryTheory.Prod.fst _ _)) := by
  refine NerveSection.IsEquivalentTo.pushAlong (F := S.diagram) (K := 𝟭 SegalGamma)
    (G₀ := labelled b.family.intervals ⋙ boxesIndex (SegalGamma.mk 1) _ b.family.intervals)
    (t := fun {d} c ↦
        ((P.toFamily.transport (𝟙 _) (MultiSimplex.toSnocZero v) (𝟙 _)).atVertex r 0).app (m := d)
          (c ⋙ FamilyBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals ⋙
            CategoryTheory.Prod.fst _ _)) ?_ (oneLabel b.family.intervals)
  refine NerveSection.isEquivalentTo_of_natTrans P.toSection
    (L := labelled b.family.intervals ⋙ boxesIncl _ _ _)
    (R := labelled b.family.intervals ⋙ (FamilyBoxes.toOver _ _).prod (𝟭 _) ⋙
      bottomIncl _ _ b.family.intervals)
    (unitArrow b.family.intervals) (unitArrow_index _) (fun c ↦ ?_) _ (fun σ ↦ ?_) _ (fun σ ↦ ?_)
  · refine (congrArg (fun x ↦ SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (P.toSection.app (m := op ⦋1⦌) x))) ?_).mpr
      (P.isEquivalenceEdge_unit c (Under.mk (𝟙 _)))
    rfl
  · exact ((V.value b).restrictAlong_app _ _ σ).trans (P.app_boxes _).symm
  · refine (app_atVertex_toSnocZero P.toFamily r _).trans ?_
    refine (heq_of_eq (bottomSection_app_unit P.toFamily _).symm).trans
      ((P.app_bottom _).symm.trans (NerveSection.app_heq _ ?_))
    have h : FamilyBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals ⋙
        CategoryTheory.Prod.fst _ (Fin (⦋0⦌.len + 1)) ⋙
          (𝟭 _).prod' ((Functor.const _).obj (0 : Fin 1)) =
        FamilyBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals :=
      CategoryTheory.Functor.ext (fun i ↦ Prod.ext rfl (Subsingleton.elim (α := Fin 1) _ _))
        fun i j f ↦ Prod.ext ?_ (Subsingleton.elim _ _)
    exact congrArg (fun G ↦ (nerveMap (G ⋙ bottomUnit (SegalGamma.mk 1) _ ⦋0⦌ ⋙
      bottomIncl (SegalGamma.mk 1) _ b.family.intervals)).app _ σ) h
    simp

/-- The cell of the ambient Morita space given by a choice is its family, degenerate in the last
index. -/
theorem choices.toSection_ofCell_intoAmbient (V : PieceValues n S) (v : MultiSimplex (n + 1))
    (c : ((choices V).obj
      (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌) :
    (BimoduleFamily.ofCell (v := v) (((GammaSpace.intoAmbient (choices.toMorita V)).app
        (SegalGamma.mk 1, op v)).app (op ⦋0⦌) c)).toSection =
      c.2.1.toFamily.transport (𝟙 _) (MultiSimplex.toSnocZero v) (𝟙 _) := by
  show c.2.1.toFamily.transport ((S.gridDiagram n).map (𝟙 _)) (MultiSimplex.toSnocZero v)
    (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]

end Bordism

end Canon
