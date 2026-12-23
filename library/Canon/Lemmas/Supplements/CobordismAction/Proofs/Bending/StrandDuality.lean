import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Duality
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.HalfAnnuli
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.PictureTheories
import Canon.Lemmas.Supplements.CobordismAction.RoundSides
import Canon.Lemmas.Supplements.CobordismAction.StraightenedStrip

/-!
# Strips and half annuli with strands

The first part of the annulus with a strand is a left arc without strand, followed by two strips of
which the first has the strand.  When theories take the arc to a coevaluation and the second strip
to something invertible, attaching the strips with strands is attaching the first parts of the
annuli.

## Main definitions

* `Supplements.arcPlane len`, `Supplements.endsPlane len`, `Supplements.sidePlane len`: the
  arcs, the strips at their end and the second strip, without strand.

## Main results

* `Supplements.areAttached_strip_iff_half`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherFusion
open HigherCat (SegalGamma NUpleSimplicialSpace IsSymmetricMonoidalComplete HoArrow cutIndex)
open CobordismGeneral.Values (consIndex)
open CobordismLow.DimensionTwo.DualPart (cellIndex IsUnitSquare)
open CobordismLow.Local (Index part unitIndex)
open CobordismSingularities (AreAttached loopedFaces)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

section Faces

/-- A bordism without points of the picture has the empty picture. -/
theorem mem_range_emptyPictures {d : Index 3} {l : SimplexCategoryᵒᵖ}
    (x : PictureTuple (Cell.standard len) d.1 (fun i => (d.2.unop i).len) l.unop.len)
    (h : ∀ β, x.1.2.2 β = ∅) : x ∈ Set.range (((emptyPictures len).app d).app l) :=
  ⟨((Functor.uncurry.map (forgetPicture.app (PictureCell.mk (Cell.standard len)))).app d).app l x,
    PictureTuple.ext rfl rfl (funext fun β => (h β).symm)⟩

/-- Faces with one vertex in one of the first two directions have the empty picture. -/
theorem map_mem_range_of_vertex {d d' : Index 3} (f : d ⟶ d') {i : Fin 3}
    (hi : i ∈ Set.Iic (1 : Fin 3)) (h : (d'.2.unop i).len = 0)
    (x : ((pictureDiagram len).obj d) _⦋0⦌) : ((pictureDiagram len).map f).app (op ⦋0⦌) x ∈
      Set.range (((emptyPictures len).app d').app (op ⦋0⦌)) :=
  mem_range_emptyPictures (d := d') (l := op ⦋0⦌) (((pictureDiagram len).map f).app (op ⦋0⦌) x)
    (PictureTuple.eq_empty_of_constant (((pictureDiagram len).map f).app (op ⦋0⦌) x :
      PictureTuple (Cell.standard len) d'.1 (fun i => (d'.2.unop i).len) 0) hi fun s =>
        congrArg (fun v => (_ : IntSimplex _ _).b v s) (Fin.ext h.symm))

/-- A bordism with the empty picture is its framed bordism. -/
theorem emptyPictures_constantFamily {d : Index 3} {x : ((pictureDiagram len).obj d) _⦋0⦌}
    (h : x ∈ Set.range (((emptyPictures len).app d).app (op ⦋0⦌)))
    {p : FramedTuple d.1 (fun i => (d.2.unop i).len) 0}
    (h₀ : (x : PictureTuple (Cell.standard len) d.1 (fun i => (d.2.unop i).len) 0).1.1 =
      toVertex len 0)
    (hp : (x : PictureTuple (Cell.standard len) d.1 (fun i => (d.2.unop i).len) 0).1.2.1 = p) :
    ((emptyPictures len).app d).app (op ⦋0⦌) ((((constantFamily (PictureCell.mk
      (Cell.standard len))).app d.1).app d.2).app (op ⦋0⦌) p) = x := by
  obtain ⟨y, rfl⟩ := h
  exact PictureTuple.ext h₀.symm hp.symm rfl

variable {a b : ℕ} (ha : a < len 0) (hb : b < len 1) {K K' : Fin 3 → SimplexCategory}
  {g : ∀ i, Fin ((K i).len + 1) →o Fin (roundLength (len 2) i + 1)} (hg : IsInnerSelection g)
  {g' : ∀ i, Fin ((K' i).len + 1) →o Fin (roundLength (len 2) i + 1)} (hg' : IsInnerSelection g')

/-- The faces of the two sides are their parts at fewer cuts. -/
theorem map_roundSides_eq_gamma {m : ℕ} (f : Index.mk 2 K ⟶ Index.mk m K')
    (h : ∀ i j, g i ((f.2.unop i).toOrderHom j) = g' i j) :
    ((pictureDiagram len).map f).app (op ⦋0⦌) (roundSides ha hb hg) =
      (roundSides ha hb hg').gamma f.1.hom.toFun := by
  obtain rfl : (fun i => (g i).comp (f.2.unop i).toOrderHom) = g' :=
    funext fun i => OrderHom.ext _ _ (funext (h i))
  exact (PictureTuple.gamma_reindex _ _ _).symm.trans
    (congrArg (PictureTuple.gamma f.1.hom.toFun) (roundSides_reindex ha hb _ hg))

/-- The framed bordism under a part of the two sides. -/
theorem framed_map_roundSides {m : ℕ} (f : Index.mk 2 K ⟶ Index.mk m K')
    (h : ∀ i j, g i ((f.2.unop i).toOrderHom j) = g' i j) :
    (((pictureDiagram len).map f).app (op ⦋0⦌) (roundSides ha hb hg) :
      PictureTuple (Cell.standard len) m (fun i => (K' i).len) 0).1.2.1 =
        (roundHalves 0 hg').gamma f.1.hom.toFun := by
  rw [map_roundSides_eq_gamma ha hb hg hg' f h]
  exact congrArg (StableStrTuple.gamma f.1.hom.toFun) (framed_roundSides ha hb hg')

/-- The strip with the strand at fewer cuts. -/
theorem map_roundStrip (f : Index.mk 1 K ⟶ Index.mk 1 K') (h₁ : f.1.hom.toFun 1 = 1)
    (h : ∀ i j, g i ((f.2.unop i).toOrderHom j) = g' i j) :
    ((pictureDiagram len).map f).app (op ⦋0⦌) (roundStrip ha hb hg) = roundStrip ha hb hg' := by
  obtain rfl : (fun i => (g i).comp (f.2.unop i).toOrderHom) = g' :=
    funext fun i => OrderHom.ext _ _ (funext (h i))
  have e : f.1.hom.toFun = id := funext fun x => match x with
    | 0 => f.1.hom.map_point
    | 1 => h₁
  change (((roundSides ha hb hg).gamma _).gamma f.1.hom.toFun).reindex _ = _
  rw [e, PictureTuple.gamma_id, ← PictureTuple.gamma_reindex, roundSides_reindex]
  rfl

end Faces

variable {K : Fin 2 → SimplexCategory}

variable (len) in
/-- The intervals selected in the first direction, with those on both sides of the annulus in the
second one and all of the last one. -/
def cubeCuts (α : Fin ((K 1).len + 1) →o Fin 4) :
    ∀ i, Fin (((cubeEntries ⦋len 2⦌).obj ((consIndex ⦋1⦌ 2).obj K) i).len + 1) →o
      Fin (roundLength (len 2) i + 1) := fun i => match i with
  | 0 => α
  | 1 => annulusEnds
  | 2 => .id

/-- Over the annulus every selection is allowed. -/
theorem isRoundSelection_cubeCuts (α : Fin ((K 1).len + 1) →o Fin 4) :
    IsRoundSelection (cubeCuts len α) :=
  Or.inr (Or.inl (one_ne_zero (α := Fin 3)))

/-- Selections of the inner intervals. -/
theorem isInnerSelection_cubeCuts {α : Fin ((K 1).len + 1) →o Fin 4} (h₀ : 1 ≤ α 0)
    (h₁ : α (Fin.last _) ≤ 2) : IsInnerSelection (cubeCuts len α) :=
  ⟨h₀, h₁, one_ne_zero (α := Fin 3)⟩

/-- The first three intervals of the first direction. -/
def arcCut : Fin 3 →o Fin 4 := ⟨![0, 1, 2], by decide⟩

/-- The inner intervals of the first direction. -/
def innerEnds : Fin 2 →o Fin 4 := ⟨![1, 2], by decide⟩

/-- The first part of the annulus with a strand, cut before the strand. -/
def arcCell (g : Fin (len 0) × Fin (len 1)) :
    (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).obj
      (op (cellIndex 1 2))) _⦋0⦌ :=
  roundStrand g.1.2 g.2.2 (isRoundSelection_cubeCuts (K := cellIndex 1 2) arcCut)

/-- The two sides of the annulus between the inner intervals, the first with a strand. -/
def sidesCell (g : Fin (len 0) × Fin (len 1)) :
    (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).obj
      (op (cellIndex 2 1))) _⦋0⦌ :=
  roundSides g.1.2 g.2.2 (isInnerSelection_cubeCuts (K := cellIndex 2 1) (α := innerEnds)
    (by decide) (by decide))

/-- The strand over fewer intervals of the first direction. -/
theorem map_arcCell (g : Fin (len 0) × Fin (len 1)) {n : ℕ} (β : ⦋n⦌ ⟶ ⦋2⦌) :
    (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).map
      (planeMap (K := cellIndex 1 n) (𝟙 ⦋1⦌) β).op).app (op ⦋0⦌) (arcCell g) =
        roundStrand g.1.2 g.2.2 (isRoundSelection_cubeCuts (K := cellIndex 1 n)
          (arcCut.comp β.toOrderHom)) :=
  (map_roundStrand g.1.2 g.2.2 ((tensorCube ⦋len 2⦌).map ((consIndex ⦋1⦌ 2).map
    (planeMap (K := cellIndex 1 n) (𝟙 ⦋1⦌) β)).op) rfl _).trans
      (roundStrand_congr _ _ _ _ (funext fun i => match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl))

/-- The two sides together are the strand over the inner intervals. -/
theorem isStacked_arcCell (g : Fin (len 0) × Fin (len 1)) :
    IsStacked (arcCell g) (sidesCell g) := by
  refine (map_arcCell g _).trans ((map_roundSides g.1.2 g.2.2 ((tensorCube ⦋len 2⦌).map
    ((consIndex ⦋1⦌ 2).map (planeMap (K := cellIndex 1 1) (SimplexCategory.δ (1 : Fin 3))
      (𝟙 ⦋1⦌))).op) rfl rfl _).trans (roundStrand_congr _ _ _ _ (funext fun i => ?_))).symm
  match i with
  | 0 => exact (by decide : innerEnds = arcCut.comp (SimplexCategory.δ (0 : Fin 3)).toOrderHom)
  | 1 => rfl
  | 2 => rfl

/-- Only the first side and the first part of the annulus have a strand inside. -/
theorem isFilled_arcCell (g : Fin (len 0) × Fin (len 1)) :
    IsFilled (arcCell g) (sidesCell g) (Functor.whiskerLeft (consIndex ⦋1⦌ 2).op
      (Functor.whiskerLeft (tensorCube ⦋len 2⦌) (emptyPictures len))) where
  lower := exists_emptyPicture_eq_map_roundStrand g.1.2 g.2.2 ((tensorCube ⦋len 2⦌).map
    ((consIndex ⦋1⦌ 2).map (planeMap (K := cellIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.δ (2 : Fin 3)))).op) _ (Or.inl (le_refl (1 : Fin 4)))
  first := mem_range_emptyPictures (d := (tensorCube ⦋len 2⦌).obj
    (op ((consIndex ⦋1⦌ 2).obj (cellIndex 0 2)))) (l := op ⦋0⦌) _ fun β => Fin.elim0 β
  last := mem_range_emptyPictures (d := (tensorCube ⦋len 2⦌).obj
    (op ((consIndex ⦋1⦌ 2).obj (cellIndex 0 2)))) (l := op ⦋0⦌) _ fun β => Fin.elim0 β
  bottom := map_mem_range_of_vertex ((tensorCube ⦋len 2⦌).map ((consIndex ⦋1⦌ 2).map
    (planeMap (K := cellIndex 2 0) (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op) (i := 0)
      (Fin.zero_le _) rfl (sidesCell g)
  top := map_mem_range_of_vertex ((tensorCube ⦋len 2⦌).map ((consIndex ⦋1⦌ 2).map
    (planeMap (K := cellIndex 2 0) (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).op) (i := 0)
      (Fin.zero_le _) rfl (sidesCell g)
  right := exists_emptyPicture_eq_map_roundSides g.1.2 g.2.2 ((tensorCube ⦋len 2⦌).map
    ((consIndex ⦋1⦌ 2).map (planeMap (K := cellIndex 1 1) (SimplexCategory.δ (0 : Fin 3))
      (𝟙 ⦋1⦌))).op) _ rfl

/-- Over one level there is no strand. -/
theorem edgeEnd_mem_range {k : (Fin 2 → SimplexCategory)ᵒᵖ} (x : Fin 2)
    (y : (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).obj k) _⦋0⦌) :
    (edgeEnd (tensorCube ⦋len 2⦌ ⋙ pictureDiagram len) x k).app (op ⦋0⦌) y ∈
      Set.range (((emptyPictures len).app _).app (op ⦋0⦌)) :=
  map_mem_range_of_vertex ((tensorCube ⦋len 2⦌).map ((consIndexMap
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ x) 2).app k.unop).op) (i := 1) (Set.mem_Iic.2 le_rfl) rfl y

variable (len) in
/-- The left arcs of the annulus. -/
def arcPlane : (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ baseDiagram len).obj
    (op (cellIndex 1 1))) _⦋0⦌ :=
  (((constantFamily (PictureCell.mk (Cell.standard len))).app (1 : ℕ)).app (op _)).app (op ⦋0⦌)
    (roundPlane 0 (isRoundSelection_cubeCuts (len := len) (K := cellIndex 1 1)
      (arcCut.comp (SimplexCategory.δ (2 : Fin 3)).toOrderHom)))

variable (len) in
/-- The two sides of the annulus at the end of the left arcs. -/
def endsPlane : (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ baseDiagram len).obj
    (op (cellIndex 2 0))) _⦋0⦌ :=
  (((constantFamily (PictureCell.mk (Cell.standard len))).app (2 : ℕ)).app (op _)).app (op ⦋0⦌)
    (roundHalves 0 (isInnerSelection_cubeCuts (len := len) (K := cellIndex 2 0)
      (α := innerEnds.comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom) (by decide) (by decide)))

variable (len) in
/-- The second side of the annulus. -/
def sidePlane : (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ baseDiagram len).obj
    (op (cellIndex 1 1))) _⦋0⦌ :=
  (((constantFamily (PictureCell.mk (Cell.standard len))).app (1 : ℕ)).app (op _)).app (op ⦋0⦌)
    ((roundHalves 0 (isInnerSelection_cubeCuts (len := len) (K := cellIndex 1 1) (α := innerEnds)
      (by decide) (by decide))).gamma (cutIndex (SimplexCategory.δ (0 : Fin 3)).toOrderHom))

/-- The left arcs have no strand. -/
theorem emptyPictures_arcPlane (g : Fin (len 0) × Fin (len 1)) :
    ((emptyPictures len).app _).app _ (arcPlane len) =
      (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).map
        (planeMap (K := cellIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌)
          (arcCell g) :=
  (emptyPictures_roundPlane g.1.2 g.2.2 _ (Or.inl (le_refl (1 : Fin 4)))).trans
    (map_arcCell g _).symm

/-- At the end of the left arcs the two sides have no strand. -/
theorem emptyPictures_endsPlane (g : Fin (len 0) × Fin (len 1)) :
    ((emptyPictures len).app _).app _ (endsPlane len) =
      (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).map
        (planeMap (K := cellIndex 2 0) (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌)
          (sidesCell g) :=
  emptyPictures_constantFamily (isFilled_arcCell g).bottom rfl
    ((framed_map_roundSides g.1.2 g.2.2 _ _ _ fun i _ => match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl).trans ((congrArg (fun f => StableStrTuple.gamma f (roundHalves 0 _))
        (funext HigherCat.cutIndex_id)).trans (StableStrTuple.gamma_id _)))

/-- The second side has no strand. -/
theorem emptyPictures_sidePlane (g : Fin (len 0) × Fin (len 1)) :
    ((emptyPictures len).app _).app _ (sidePlane len) =
      (((consIndex ⦋1⦌ 2).op ⋙ tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).map
        (planeMap (K := cellIndex 1 1) (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌)
          (sidesCell g) :=
  emptyPictures_constantFamily (isFilled_arcCell g).right rfl
    (framed_map_roundSides g.1.2 g.2.2 _ _ _ fun i _ => match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl)

/-- The first of the two sides is the strip with the strand. -/
theorem firstBox_sidesCell (g : Fin (len 0) × Fin (len 1)) :
    firstBox (sidesCell g) = roundStrip g.1.2 g.2.2 (isInnerSelection_cubeCuts (K := unitIndex)
      (α := innerEnds) (by decide) (by decide)) :=
  (map_roundSides_eq_gamma g.1.2 g.2.2 _ _ _ fun i _ => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl).trans (congrArg (fun f => PictureTuple.gamma f (roundSides g.1.2 g.2.2 _))
      (by decide : cutIndex (SimplexCategory.δ (2 : Fin 3)).toOrderHom = ![0, 1, 0]))

/-- The arcs and the strip with the strand together are the first part of the annulus. -/
theorem longBox_arcCell (g : Fin (len 0) × Fin (len 1)) :
    longBox (arcCell g) = roundStrand g.1.2 g.2.2 (isRoundSelection_cubeCuts (K := unitIndex)
      (arcCut.comp (SimplexCategory.δ (1 : Fin 3)).toOrderHom)) :=
  map_arcCell g (n := 1) (SimplexCategory.δ (1 : Fin 3))

/-- The inner intervals with both sides of the annulus. -/
theorem isInnerSelection_roundCuts :
    IsInnerSelection (roundCuts len (K := unitIndex) innerEnds annulusEnds) :=
  ⟨le_refl (1 : Fin 4), le_refl (2 : Fin 4), one_ne_zero (α := Fin 3)⟩

/-- **Strips and half annuli.**  If every theory of framed bordisms takes the left arcs, with the
two sides at their end, to a coevaluation and the second side to something invertible, then the
strips with strands are attached if and only if the first parts of the annuli with strands are. -/
theorem areAttached_strip_iff_half {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C)
    (hu : ∀ z : (mapSpace (baseDiagram len) (CobordismLow.Local.model C)) _⦋0⦌,
      IsUnitSquare (isPlane_cubeTarget ⦋len 2⦌ hC ⦋1⦌).isSegalSpace_row
        (isPlane_cubeTarget ⦋len 2⦌ hC ⦋1⦌).isSegalSpace_column
          (((cubeTargetUnit C ⦋len 2⦌).app _).app (op ⦋0⦌) (pointValue z (arcPlane len)))
            (((cubeTargetUnit C ⦋len 2⦌).app _).app (op ⦋0⦌) (pointValue z (endsPlane len))))
    (hi : ∀ z : (mapSpace (baseDiagram len) (CobordismLow.Local.model C)) _⦋0⦌,
      (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1
        ((consIndex ⦋1⦌ 2).op ⋙ cubeTarget C ⦋len 2⦌)) _⦋1⦌)
          (((cubeTargetUnit C ⦋len 2⦌).app _).app (op ⦋0⦌) (pointValue z (sidePlane len)))).IsIso) :
    AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (boxIndex ⦋len 2⦌))).ι
        (fun g : Fin (len 0) × Fin (len 1) => CobordismLow.Slices.elementMap
          (F := pictureDiagram len) (d := Index.mk 1 (boxIndex ⦋len 2⦌))
            (roundStrip g.1.2 g.2.2 isInnerSelection_roundCuts)) ↔
      AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (boxIndex ⦋len 2⦌))).ι
        (fun g => CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex ⦋len 2⦌))
          (roundCell isRoundPair_half g)) := by
  have : Mono (emptyPictures len) := mono_emptyPicture _
  choose s₁ hs₁ using fun g : Fin (len 0) × Fin (len 1) => exists_comp_emptyPicture
    (J := Cell.standard len) (c := boxIndex ⦋len 2⦌)
      (roundStrip g.1.2 g.2.2 isInnerSelection_roundCuts)
  choose s₂ hs₂ using fun g => exists_comp_emptyPicture (J := Cell.standard len)
    (c := boxIndex ⦋len 2⦌) (roundCell isRoundPair_half g)
  refine areAttached_label_iff_long hC isStacked_arcCell isFilled_arcCell
    (fun _ _ => edgeEnd_mem_range _ _) (fun _ _ => edgeEnd_mem_range _ _)
    emptyPictures_arcPlane emptyPictures_endsPlane emptyPictures_sidePlane (fun _ => hu)
    (fun _ => hi) hs₁ hs₂ (fun g => ?_) fun g => ?_
  · refine (map_roundStrip g.1.2 g.2.2 _ (isInnerSelection_cubeCuts (len := len) (K := unitIndex)
      (α := innerEnds) (by decide) (by decide)) (boxToCube _) rfl fun i _ => match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl).trans ?_
    refine ((congrArg (((tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).map overEdge).app (op ⦋0⦌))
      (firstBox_sidesCell g)).trans (map_roundStrip g.1.2 g.2.2 _ _
        ((tensorCube ⦋len 2⦌).map overEdge) rfl fun i _ => match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl)).symm
  · refine (map_roundStrand g.1.2 g.2.2 (boxToCube _) rfl _).trans (Eq.symm ?_)
    refine (congrArg (((tensorCube ⦋len 2⦌ ⋙ pictureDiagram len).map overEdge).app (op ⦋0⦌))
      (longBox_arcCell g)).trans ((map_roundStrand g.1.2 g.2.2 ((tensorCube ⦋len 2⦌).map overEdge)
        rfl _).trans (roundStrand_congr _ _ _ _ (funext fun i => ?_)))
    match i with
    | 0 => exact OrderHom.ext _ _ (by decide : arcCut ∘ (SimplexCategory.δ (1 : Fin 3)).toOrderHom =
        ![0, 2])
    | 1 => rfl
    | 2 => rfl

end Supplements
