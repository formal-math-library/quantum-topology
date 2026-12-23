import Canon.Lemmas.HigherCat.MonoidalFunEval
import Canon.Lemmas.StandardForms.AnySize.FamilyValues
import Canon.Lemmas.StandardForms.AnySize.PairComponents

/-!
# Values of theories on 1-manifolds with families of 2-morphisms, in any universe

The theory and the family of a pair of `StandardForms.AnySize.fillingPairs` have values on the round
discs and on their faces.  A natural transformation on the noncompact part gives a pair of natural
transformations, and its family can be replaced by any other one with the same faces.

## Main definitions

* `StandardForms.AnySize.pairWith α ψ h`: the theory of a natural transformation `α` with another
  natural family `ψ`.

## Main results

* `StandardForms.AnySize.theoryRestrict_ofNatTrans`, `StandardForms.AnySize.discValues_ofNatTrans`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

/-- Restriction takes the vertex of a natural transformation to that of the restriction. -/
theorem reindex_ofNatTrans {D D' : Type} [SmallCategory D] [SmallCategory D'] (Φ : D' ⥤ D)
    {F G : D ⥤ SSet.{w}} (α : F ⟶ G) :
    (coherentNat.reindex Φ F G).app _ (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (Functor.whiskerLeft Φ α) :=
  rfl

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1))
  (k : (roundDiscs E : SSet.{0}) _⦋0⦌)

/-- The map from a 2-morphism to its source, in the shape of such a 2-morphism. -/
def topToSource : discTop ⟶ discEnd 0 :=
  Prod.mkHom (Limits.WidePushoutShape.Hom.init 0) (𝟙 _)

/-- The value of a family of 2-morphisms on a disc, at a place of its shape. -/
abbrev discValue (u : Ends × UnitalArrowShape) :
    cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
      (unitalCellIndex ⋙ Functor.uncurry.obj C).obj u :=
  familyAt C (K := liftSSet.{w} (roundDiscs E : SSet.{0})) u (ULift.up k)

/-- The face of a family of 2-morphisms, at a disc, is its value on that face. -/
theorem cellEnds_evalAt (j : Fin 2) (v : UnitalArrowShape) :
    cellEnds C (liftSSet.{w} (roundDiscs E : SSet.{0})) j ≫ coherentNat.evalAt
        (F := (Functor.const UnitalArrowShape).obj (liftSSet.{w} (roundDiscs E : SSet.{0})))
        (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) v (ULift.up k) =
      discValue E C k (some j, v) := by
  have e1 := coherentNat.postcomp_evalAt
    (F := Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙
      (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})))
    (Functor.whiskerRight (heightFace j) (Functor.uncurry.obj C)) v (ULift.up k)
  have e2 := coherentNat.reindex_evalAt (Prod.sectR (C := Ends) (some j) UnitalArrowShape)
    ((Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})))
    (unitalCellIndex ⋙ Functor.uncurry.obj C) v (ULift.up k)
  refine (Category.assoc _ _ _).trans ((congrArg (fun t => coherentNat.reindex
    (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫ t) e1).trans
      ((Category.assoc _ _ _).symm.trans ?_))
  refine (congrArg (fun t => t ≫ (Functor.uncurry.obj C).map ((heightFace j).app v)) e2).trans ?_
  exact (congrArg (_ ≫ ·) ((Functor.uncurry.obj C).map_id _)).trans (Category.comp_id _)

/-- The values of a theory on a face of the discs are its values on that face of a disc. -/
theorem boundaryValues_evalAt (j : Fin 2) (v : UnitalArrowShape) :
    boundaryValues E C j ≫ coherentNat.evalAt
        (F := (Functor.const UnitalArrowShape).obj (liftSSet.{w} (roundDiscs E : SSet.{0})))
        (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) v (ULift.up k) =
      coherentNat.evalAt (F := objectsDiagram (liftGamma.{w} (oneDimensional E)))
        (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) (unitalArrowIndex.obj v)
        (withCell (A := liftGamma.{w} (oneDimensional E)) (d := unitalArrowIndex.obj v)
          (ULift.up (((discFace E j).app v).app _ k))) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun t => _ ≫ _ ≫ t) (coherentNat.precomp_evalAt _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (coherentNat.reindex_evalAt _ _ _ _ _)).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

section Ends

variable {E C}

/-- Where the family of the ends of the 2-morphisms is the one of the values of a theory they end on
each disc at the value of the theory. -/
theorem discValue_end_of_eq
    {Z₀ : (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core _⦋0⦌}
    {η : (cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0}))) _⦋0⦌} {i j : Fin 2}
    (h : (boundaryValues E C i).app _ Z₀ = (cellEnds C _ j).app _ η) :
    (discValue E C k (discEnd j)).app _ η =
      (symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
        (op fun _ => ⦋1⦌) (ULift.up (discArrow E i k))).app _ Z₀ :=
  (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) η)
    (cellEnds_evalAt E C k j arrowTop)).symm.trans ((congrArg (fun t => (ConcreteCategory.hom
      ((coherentNat.evalAt (F := (Functor.const UnitalArrowShape).obj
          (liftSSet.{w} (roundDiscs E : SSet.{0})))
        (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) arrowTop
          (ULift.up k)).app (op ⦋0⦌))) t) h.symm).trans
            (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z₀)
              (boundaryValues_evalAt E C k i arrowTop)))

/-- The 2-morphism of a pair goes on each disc from the value of its theory on the boundary circle
(`j = 0`) to its value on the empty 1-manifold (`j = 1`). -/
theorem discValue_end (j : Fin 2) (x : (fillingPairs E C) _⦋0⦌) :
    (discValue E C k (discEnd j)).app _ x.1.2 =
      (symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
        (op fun _ => ⦋1⦌) (ULift.up (discArrow E j k))).app _ x.1.1 :=
  discValue_end_of_eq k (x.2 j)

end Ends

section Natural

variable {E C}

/-- The theory on 1-manifolds of a natural transformation is its truncation. -/
theorem theoryRestrict_ofNatTrans (α : liftGamma.{w} (ncPart E) ⟶ C) :
    (theoryRestrict E C).app _ (symmMonoidalFun.ofNatTrans α) =
      symmMonoidalFun.ofNatTrans (A := liftGamma.{w} (oneDimensional E)) (B := C ⋙ truncation 1 1)
        (Functor.whiskerRight α (truncation 1 1)) := by
  show (coherentNat.precomp
      (fst _ _ : objectsDiagram (liftGamma.{w} (oneDimensional E)) ⟶ _) _).app _
    ((coherentNat.reindex lowIndex _ _).app _
      ((coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (ncPart E))) _).app _
        (coherentNat.ofNatTrans _))) = _
  rw [coherentNat.precomp_ofNatTrans]
  rfl

variable (E) in
/-- The lifted round discs and their faces. -/
def liftedDiscFaces :
    (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj (liftGamma.{w} (ncPart E)) :=
  Functor.whiskerRight (roundDiscFaces E) SSet.uliftFunctor.{w, 0}

/-- The family of a natural transformation is natural. -/
theorem discValues_ofNatTrans (α : liftGamma.{w} (ncPart E) ⟶ C) :
    (discValues E C).app _ (symmMonoidalFun.ofNatTrans α) =
      coherentNat.ofNatTrans (liftedDiscFaces E ≫
        Functor.whiskerLeft unitalCellIndex (Functor.uncurry.map α)) := by
  show (coherentNat.precomp (liftedDiscFaces E) _).app _
    ((coherentNat.reindex unitalCellIndex _ _).app _
      ((coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (ncPart E))) _).app _
        (coherentNat.ofNatTrans _))) = _
  rw [coherentNat.precomp_ofNatTrans, reindex_ofNatTrans, coherentNat.precomp_ofNatTrans]
  rfl

/-- The top face of a lifted disc is the disc. -/
theorem liftedDiscFaces_top (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    ((liftedDiscFaces.{w} E).app discTop).app (op ⦋0⦌) (ULift.up k) = ULift.up k.1 := by
  have h : topHom discTop = 𝟙 cellTop := Prod.ext rfl (squareIndex.map_id _)
  show ULift.up (((Functor.uncurry.obj (ncPart E)).map (topHom discTop)).app (op ⦋0⦌) k.1) = _
  rw [h, CategoryTheory.Functor.map_id]
  rfl

/-- The faces of a natural family depend only on its values on the faces. -/
theorem cellEnds_ofNatTrans_congr {K : SSet.{w}}
    {ψ ψ' : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj C} (j : Fin 2)
    (h : ∀ v : UnitalArrowShape, ψ.app ((some j : Ends), v) = ψ'.app ((some j : Ends), v)) :
    (cellEnds C K j).app _ (coherentNat.ofNatTrans ψ) =
      (cellEnds C K j).app _ (coherentNat.ofNatTrans ψ') := by
  show (coherentNat.postcomp _ _).app _ ((coherentNat.reindex _ _ _).app _ _) =
    (coherentNat.postcomp _ _).app _ ((coherentNat.reindex _ _ _).app _ _)
  rw [reindex_ofNatTrans, reindex_ofNatTrans]
  exact congrArg _ (congrArg coherentNat.ofNatTrans (NatTrans.ext (funext h)))

/-- The pair of the theory of a natural transformation with another natural family of 2-morphisms
between its values on the boundaries of the discs. -/
def pairWith (α : liftGamma.{w} (ncPart E) ⟶ C)
    (ψ : (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj C)
    (h : ∀ (j : Fin 2) (v : UnitalArrowShape), ψ.app ((some j : Ends), v) =
      (liftedDiscFaces E ≫ Functor.whiskerLeft unitalCellIndex (Functor.uncurry.map α)).app
        ((some j : Ends), v)) : (fillingPairs E C) _⦋0⦌ :=
  ⟨((theoryRestrict E C).app _ (symmMonoidalFun.ofNatTrans α), coherentNat.ofNatTrans ψ), fun j =>
    (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (symmMonoidalFun.ofNatTrans α))
      (theoryRestrict_boundaryValues E C j)).trans ((congrArg ((cellEnds C _ j).app _)
        (discValues_ofNatTrans α)).trans (cellEnds_ofNatTrans_congr j (h j)).symm)⟩

end Natural

end StandardForms.AnySize
