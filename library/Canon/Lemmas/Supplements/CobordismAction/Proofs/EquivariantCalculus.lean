import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CalculusValues
import Canon.Lemmas.Supplements.CobordismAction.PictureSimplices

/-!
# Equivariant families of graphical calculi

Let the rotations of `ℝ³` act on a space `X`.  A diagram on the simplices of `X` over boxes whose
values on cells are those of rigid braided categories is a family of graphical calculi over every
simplex of `X`.  So it is a map from `X` to the ∞-groupoid of these categories, and by construction
this map respects the rotations.

## Main results

* `Supplements.exists_calculus_of_cells`: a diagram on framed pictures with the values of a rigid
  braided category on cells is its graphical calculus.
* `Supplements.pictureSimplices.exists_isCalculusFamily`: diagrams with such values on cells are
  families of calculi.
* `Supplements.pictureSimplices.exists_isModHom_brd`: families of calculi are an equivariant map.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- **A diagram on framed pictures with the values of a rigid braided category on cells is the
graphical calculus of that category.** -/
theorem exists_calculus_of_cells {Y : NUpleSimplicialSpace.{0} 3} (hY : IsKMonoidal 2 0 Y)
    (ha : HasAdjoints Y) {G : FramedPictureCellᵒᵖ ⥤ SSet.{0}} (hG : ∀ J, SSet.KanComplex (G.obj J))
    (h : AreEquivalent (BoxCell.toFramed.op ⋙ G) (BoxCell.toIndex.op ⋙ Y)) :
    ∃ Γ : FramedPictureKanExtension Y, Γ.G = G := by
  have kY (k) : SSet.KanComplex (Y.obj k) := hY.1.2.1 k.unop
  obtain ⟨c, hc⟩ := (areEquivalent_iff_exists_component
    (F' := BoxCell.toIndex.op ⋙ Y) fun _ => kY _).1 h
  exact ⟨⟨G, hG, c, hc, (isHomotopyRightKanExtension_id_iff hG).2 fun K =>
    isWeakEquivalence_reindex_of_cells kY hG c hc
      (fun J => hasCalculusAt_of_isKMonoidal hY ha J.unop) _⟩, rfl⟩

/-- An arrow that goes to a weak equivalence in a diagram does so in every equivalent one. -/
theorem AreEquivalent.isWeakEquivalence_map {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{0}}
    (h : AreEquivalent F F') {d d' : D} {f : d ⟶ d'} (hf : IsWeakEquivalence (F'.map f)) :
    IsWeakEquivalence (F.map f) := by
  obtain ⟨M, a, a', -, ha, ha'⟩ := h
  have hM : IsWeakEquivalence (M.map f) := .of_comp_left (ha' d) ((a'.naturality f).symm ▸
    hf.comp (ha' d'))
  exact .of_comp_right (ha d') ((a.naturality f).symm ▸ (ha d).comp hM)

namespace pictureSimplices

variable {X : SSet.{0}} [ModObj smallRotations X] {p : SimplexCategory}

/-- The simplices of `X` over boxes, with the operators of cells. -/
abbrev ofBoxes : (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements ⥤
    (pictureSimplices X).Elements :=
  Functor.Elements.precomp _ _

/-- The boxes over a vertex of `X`. -/
def boxesAt (v : X _⦋0⦌) : BoxCellᵒᵖ ⥤ (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements where
  obj J := ⟨J, (cells ⋙ CategoryOfElements.map (ofSimplex v)).obj J |>.2⟩
  map f := ⟨f, ((cells ⋙ CategoryOfElements.map (ofSimplex v)).map f).2⟩

variable {H : (pictureSimplices X).Elements ⥤ SSet.{0}}

/-- An injectively fibrant diagram on the simplices of `X` over boxes that is locally constant and
has the values of rigid braided categories over the vertices is a family of calculi over each
simplex. -/
theorem isCalculusFamily_ofSimplex (hH : Published3.IsInjectivelyFibrant H)
    (hc : ∀ {w w' : (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements} (f : w ⟶ w'),
      IsIso (BoxCell.toIndex.map f.1.unop) →
      IsWeakEquivalence (H.map (ofBoxes.map f)))
    (hv : ∀ v : X _⦋0⦌, ∃ Y : NUpleSimplicialSpace.{0} 3, IsKMonoidal 2 0 Y ∧ HasAdjoints Y ∧
      AreEquivalent (boxesAt v ⋙ ofBoxes ⋙ H) (BoxCell.toIndex.op ⋙ Y))
    (x : X.obj (op p)) : IsCalculusFamily (CategoryOfElements.map (ofSimplex x) ⋙ H) := by
  refine ⟨isInjectivelyFibrant_elements hH, fun {J K} e he y z f hf => ?_, fun i g => ?_⟩
  · have hf' : (pictureSimplices X).map (BoxCell.toPicture.map e).op ((ofSimplex x).app _ y) =
        (ofSimplex x).app _ z := by
      rw [← hf]
      exact ((CategoryOfElements.map (ofSimplex x)).map f).2
    have h := hc (w := ⟨op K, (ofSimplex x).app _ y⟩) (w' := ⟨op J, (ofSimplex x).app _ z⟩)
      ⟨e.op, hf'⟩ he
    refine (congrArg (fun f => IsWeakEquivalence (H.map f)) (Subtype.ext ?_)).mp h
    exact hf.symm
  let v : X _⦋0⦌ := smulApp smallRotations X (n := op ⦋0⦌) (ContinuousMap.const _ g)
    (X.map (SimplexCategory.const ⦋0⦌ p i).op x)
  obtain ⟨Y, hY, ha, h⟩ := hv v
  obtain ⟨Γ, hΓ⟩ := exists_calculus_of_cells hY ha
    (G := solidFramings.atVertex 0 1 ⋙ CategoryOfElements.map (ofSimplex v) ⋙ H)
    (fun J => kanComplex_of_isInjectivelyFibrant hH _) h
  have e : ofSimplex v = solidFramings.turn (ContinuousMap.const _ g) ≫
      solidFramings.map (SimplexCategory.const ⦋0⦌ p i) ≫ ofSimplex x :=
    (ofSimplex_smul _ _).trans (congrArg _ (ofSimplex_map _ x))
  have hv' (J : PictureCell) : (ofSimplex v).app (op J)
      (ContinuousMap.const _ 1, OrderHom.const _ 0) =
        (ofSimplex x).app (op J) (ContinuousMap.const _ g, OrderHom.const _ i) := by
    rw [e]
    exact congrArg ((ofSimplex x).app (op J)) (Prod.ext (ContinuousMap.ext fun _ => one_mul g) rfl)
  refine ⟨Y, Γ, hY, ha, ⟨eqToIso hΓ ≪≫ NatIso.ofComponents (fun J => H.mapIso
    (CategoryOfElements.isoMk _ _ (Iso.refl _)
      (((pictureSimplices X).map_id_apply _ _).trans (hv' _)))) fun {J K} f => ?_⟩⟩
  refine (H.map_comp _ _).symm.trans (Eq.trans (congrArg H.map (Subtype.ext ?_)) (H.map_comp _ _))
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The values on cells suffice.** Let a diagram `H` of Kan complexes on the simplices of `X` over
boxes be equivalent on the operators of cells to a diagram `W` that is locally constant and has the
values of rigid braided categories over the vertices.  Then `H` may be replaced by a diagram that is
a family of calculi over each simplex of `X`. -/
theorem exists_isCalculusFamily (hH : ∀ x, SSet.KanComplex (H.obj x))
    {W : (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements ⥤ SSet.{0}}
    (h : AreEquivalent (ofBoxes ⋙ H) W)
    (hc : ∀ {w w' : (BoxCell.toPicture.op ⋙ pictureSimplices X).Elements} (f : w ⟶ w'),
      IsIso (BoxCell.toIndex.map f.1.unop) → IsWeakEquivalence (W.map f))
    (hv : ∀ v : X _⦋0⦌, ∃ Y : NUpleSimplicialSpace.{0} 3, IsKMonoidal 2 0 Y ∧ HasAdjoints Y ∧
      AreEquivalent (boxesAt v ⋙ W) (BoxCell.toIndex.op ⋙ Y)) :
    ∃ H' : (pictureSimplices X).Elements ⥤ SSet.{0},
      (∀ {p : SimplexCategory} (x : X.obj (op p)),
        IsCalculusFamily (CategoryOfElements.map (ofSimplex x) ⋙ H')) ∧
      AreEquivalent (ofBoxes ⋙ H') W := by
  have h' : AreEquivalent (ofBoxes ⋙ cobar H) W := ((AreEquivalent.of_isWeakEquivalence
    (fun _ => coherentNat.kanComplex_of_kanComplex hH) (cobar.unit H)
      (cobar.isWeakEquivalence_unit_app H)).symm.restrict ofBoxes).trans h
  refine ⟨cobar H, fun x => isCalculusFamily_ofSimplex (isInjectivelyFibrant_cobar hH)
    (fun f hf => h'.isWeakEquivalence_map (hc f hf)) (fun v => ?_) x, h'⟩
  obtain ⟨Y, hY, ha, e⟩ := hv v
  exact ⟨Y, hY, ha, (h'.restrict (boxesAt v)).trans e⟩

/-- **Families of calculi are an equivariant map.** A diagram on the simplices of `X` over boxes
that is a family of calculi over each simplex is a map from `X` to the ∞-groupoid of rigid braided
categories that respects the rotations. -/
theorem exists_isModHom_brd (hH : ∀ {p : SimplexCategory} (x : X.obj (op p)),
      IsCalculusFamily (CategoryOfElements.map (ofSimplex x) ⋙ H)) :
    ∃ Φ : CobordismLurie.liftSSet.{1} X ⟶ Brd, IsModHom rotations Φ ∧
      ∀ {p : SimplexCategory} (x : X.obj (op p)),
        (Φ.app (op p) (ULift.up x)).1 = CategoryOfElements.map (ofSimplex x) ⋙ H := by
  refine ⟨{ app := fun n => ↾fun x => ⟨CategoryOfElements.map (ofSimplex (p := n.unop)
              (ULift.down x)) ⋙ H, hH _⟩
            naturality := fun n m θ => ?_ }, (isModHom_iff_smulApp _ _ _ _).2 fun _ h x => ?_,
    fun _ => rfl⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun α => CategoryOfElements.map α ⋙ H)
      (ofSimplex_map θ.unop (ULift.down x)))
  · exact Subtype.ext (congrArg (fun α => CategoryOfElements.map α ⋙ H)
      (ofSimplex_smul (ULift.down h) (ULift.down x)))

end pictureSimplices

end Supplements
