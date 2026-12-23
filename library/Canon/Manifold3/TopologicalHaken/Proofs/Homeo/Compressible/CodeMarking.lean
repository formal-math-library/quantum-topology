/-
The marking of a decomposition by its pieces, their classes and the colours.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.MarkingGroups
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BallPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ClassGroups
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeMatch
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ColourCut
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CutPieceTree

/-!
# The marking of a decomposition

A decomposed manifold is marked: its pieces are the components of the list that are no balls, its
colours those of the code, and the parts of a colour the classes of sides of the pieces of that
colour.  So it has a piece tree.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.IsPieced`, `LowDimensionalTopology.DiscDatum.isPieced_of_isDecomposition`.
* `LowDimensionalTopology.DiscDatum.pieceStart`: the first member of a piece.
* `LowDimensionalTopology.DiscDatum.marking`: the marking.
-/

open Set Topology Metric MulAction
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace IsTetrahedronList IsTopologicalHaken)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList)
open Canon.CharacterVariety (pi1Image)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable {D : DiscDatum}

/-- What the pieces of a decomposition of a Haken manifold satisfy. -/
structure IsPieced (D : DiscDatum) : Prop where
  /-- The members are tetrahedra. -/
  list : IsTetrahedronList D.1
  /-- The bands are bands. -/
  bands : isBands D.1 D.2.1 = true
  /-- The banded list is signed. -/
  signed : isSigned (bandedList D) D.2.2.1 = true
  /-- The banded space is a Haken manifold. -/
  isHaken : IsTopologicalHaken (tetrahedraSpace (bandedList D))
  /-- The components taken for balls are balls. -/
  isBall : ∀ r ∈ componentStarts (D.1.1, tetraList D.1), isBallLike (pieceAt D r) = true →
    Nonempty (tetrahedraSpace (pieceAt D r) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- The others are pieces. -/
  isPiece : ∀ r ∈ componentStarts (D.1.1, tetraList D.1), isBallLike (pieceAt D r) = false →
    IsPiece (pieceOf D r)

/-- **A decomposition of a Haken manifold is pieced.** -/
theorem isPieced_of_isDecomposition {c : ℕ × List (List ℕ)}
    (hc : IsTopologicalHaken (tetrahedraSpace c)) (hD : isDecomposition c D = true) :
    IsPieced D := by
  obtain ⟨hP, hB, hs, hX, -⟩ := exists_banded_of_isDecomposition hc hD
  have hM := isTopologicalManifold_list hc hD
  exact
    { list := hP, bands := hB, signed := hs, isHaken := hX
      isBall := fun r hr hb =>
        nonempty_homeomorph_closedBall_of_isBallLike hc hD hM (mem_of_mem_componentStarts hr) hb
      isPiece := fun r hr hb => isPiece_of_mem_code hc hD hM (List.mem_map.2
        ⟨pieceAt D r, List.mem_filter.2 ⟨List.mem_map_of_mem hr, by simpa using hb⟩, rfl⟩) }

/-- The first member of a piece. -/
def pieceStart (D : DiscDatum) (i : Fin (pieceLists D).length) : List ℕ :=
  (exists_componentStart i).choose

theorem pieceStart_mem (i : Fin (pieceLists D).length) :
    pieceStart D i ∈ componentStarts (D.1.1, tetraList D.1) :=
  (exists_componentStart i).choose_spec.1

theorem pieceStart_mem_tetraList (i : Fin (pieceLists D).length) :
    pieceStart D i ∈ tetraList D.1 :=
  mem_of_mem_componentStarts (pieceStart_mem i)

theorem getElem_pieceLists_eq (i : Fin (pieceLists D).length) :
    (pieceLists D)[i] = pieceAt D (pieceStart D i) :=
  (exists_componentStart i).choose_spec.2.1

theorem isBallLike_pieceStart (i : Fin (pieceLists D).length) :
    isBallLike (pieceAt D (pieceStart D i)) = false :=
  (exists_componentStart i).choose_spec.2.2

/-- A piece has one first member. -/
theorem pieceStart_injective : Function.Injective (pieceStart D) := fun i j h =>
  Fin.ext (((nodup_map_componentStarts (d := (D.1.1, tetraList D.1))
    (NormalSurfaces.nodup_tetraList _)).filter fun e => !isBallLike e).getElem_inj_iff.1
      ((getElem_pieceLists_eq i).trans ((congrArg (pieceAt D) h).trans
        (getElem_pieceLists_eq j).symm) : (pieceLists D)[(i : ℕ)] = (pieceLists D)[(j : ℕ)]))

/-- A component that is no ball is a piece. -/
theorem exists_pieceStart_eq {r : List ℕ} (hr : r ∈ componentStarts (D.1.1, tetraList D.1))
    (hb : isBallLike (pieceAt D r) = false) : ∃ i, pieceStart D i = r := by
  have hmem : pieceAt D r ∈ pieceLists D :=
    List.mem_filter.2 ⟨List.mem_map_of_mem hr, by simpa using hb⟩
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
  exact ⟨⟨i, hi⟩, List.inj_on_of_nodup_map (nodup_map_componentStarts (d := (D.1.1, tetraList D.1))
    (NormalSurfaces.nodup_tetraList _)) (pieceStart_mem _) hr
      ((getElem_pieceLists_eq ⟨i, hi⟩).symm.trans hie)⟩

namespace IsPieced

variable (h : IsPieced D)
include h

theorem isPiece_pieceStart (i : Fin (pieceLists D).length) :
    LowDimensionalTopology.IsPiece (pieceOf D (pieceStart D i)) :=
  h.isPiece _ (pieceStart_mem i) (isBallLike_pieceStart i)

theorem locallyPathConnectedSpace : LocallyPathConnectedSpace (tetrahedraSpace (bandedList D)) :=
  h.isHaken.2.2.1.toOther.locallyPathConnectedSpace

theorem pathConnectedSpace : PathConnectedSpace (tetrahedraSpace (bandedList D)) :=
  have := h.isHaken.2.1
  have := h.locallyPathConnectedSpace
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

theorem isCutColour (b : Fin (colourComponents D).length) :
    IsCutColour (middleCut h.list h.bands) (colourSet D b) :=
  isCutColour_colourSet h.list h.bands h.isHaken.2.2.1 b

theorem prismMap_mem_colour (b : Fin (colourComponents D).length) {i z s s'}
    (hm : prismMap h.list h.bands (i, z, s) ∈ colourSet D b) :
    prismMap h.list h.bands (i, z, s') ∈ colourSet D b :=
  prismMap_mem_colourSet h.list h.bands h.isHaken.2.2.1 b hm

end IsPieced

variable (h : IsPieced D)

/-- A point of a piece. -/
def piecePoint (i : Fin (pieceLists D).length) : tetrahedraSpace (pieceAt D (pieceStart D i)) :=
  ((h.isPiece_pieceStart i).isHaken.2.1.toNonempty).some

theorem pieceToBanded_mem_compl {r : List ℕ} (hr : r ∈ tetraList D.1)
    (p : tetrahedraSpace (pieceAt D r)) :
    pieceToBanded h.list hr p ∈ (middleCut h.list h.bands).surfaceᶜ := fun hs =>
  middleCut_surface_disjoint h.list h.bands hs
    ((tetrahedraSpace_tetraList h.list).subset
      (NormalSurfaces.Haken.tetrahedraSpace_componentList_subset
        (d := (D.1.1, tetraList D.1)) hr p.2))

variable {k : Fin (pieceLists D).length → ℕ} {w : ∀ i, Fin (k i) → ℕ}
  (hw : ∀ i j, SameMember (pieceOf D (pieceStart D i)).sides (w i j) (w i j))
  (hall : ∀ i v, SameMember (pieceOf D (pieceStart D i)).sides v v →
    ∃! j, ∃ l, isWalk (pieceOf D (pieceStart D i)).sides (w i j) v l)

include h hw in
theorem exists_colour_class (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    ∃ b : Fin (colourComponents D).length, (colours D).getD (w i j) 0 = b :=
  exists_colour_of_sameMember
    (sameMember_bandedSides h.list h.bands (pieceStart_mem_tetraList i) (hw i j))

/-- The colour of a class. -/
def classColour (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    Fin (colourComponents D).length :=
  (exists_colour_class h hw i j).choose

theorem classColour_spec (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    (colours D).getD (w i j) 0 = classColour h hw i j :=
  (exists_colour_class h hw i j).choose_spec

/-- The classes of a colour are those of that colour. -/
theorem classColour_eq_iff (i : Fin (pieceLists D).length) (j : Fin (k i))
    (b : Fin (colourComponents D).length) :
    classColour h hw i j = b ↔ (colours D).getD (w i j) 0 = b := by
  rw [classColour_spec h hw i j]
  exact ⟨fun e => e ▸ rfl, fun e => Fin.ext e⟩

/-- The point of a class off the discs, in its colour. -/
theorem classPoint_mem_classColour (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    classPoint h.list (pieceStart_mem_tetraList i) (hw i j) ∈
      colourSet D (classColour h hw i j) \ (middleCut h.list h.bands).surface :=
  classPoint_mem h.list h.bands _ (hw i j) (classColour_spec h hw i j)

variable (x₀ : tetrahedraSpace (bandedList D))

/-- The path to the point of a piece. -/
def markPath (i : Fin (pieceLists D).length) :
    Path x₀ (pieceToBanded h.list (pieceStart_mem_tetraList i) (piecePoint h i)) :=
  (h.pathConnectedSpace.joined _ _).somePath

/-- The path inside a piece to the label of a class. -/
def markInPieceSpace (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    Path (piecePoint h i) ((pieceOf D (pieceStart D i)).classToSpace (w i j)
      ((pieceOf D (pieceStart D i)).classVertex (hw i j))) :=
  have := (h.isPiece_pieceStart i).isTopologicalManifold.toOther.locallyPathConnectedSpace
  have := (h.isPiece_pieceStart i).isHaken.2.1
  have : PathConnectedSpace (tetrahedraSpace (pieceAt D (pieceStart D i))) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  PathConnectedSpace.somePath (piecePoint h i)
    ((pieceOf D (pieceStart D i)).classToSpace _ ((pieceOf D (pieceStart D i)).classVertex
      (hw i j)))

/-- The path in a piece to the point of a class. -/
def markInPiece (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    Path (pieceToBanded h.list (pieceStart_mem_tetraList i) (piecePoint h i))
      (classPoint h.list (pieceStart_mem_tetraList i) (hw i j)) :=
  (markInPieceSpace h hw i j).map (pieceToBanded h.list (pieceStart_mem_tetraList i)).continuous

theorem markInPiece_mem (i : Fin (pieceLists D).length) (j : Fin (k i)) (t : unitInterval) :
    markInPiece h hw i j t ∈ (middleCut h.list h.bands).surfaceᶜ :=
  pieceToBanded_mem_compl h (pieceStart_mem_tetraList i) _

/-- The point of a colour. -/
def colourBase (b : Fin (colourComponents D).length) : tetrahedraSpace (bandedList D) :=
  (h.isCutColour b).isPathConnected.nonempty.some

theorem colourBase_mem (b : Fin (colourComponents D).length) :
    colourBase h b ∈ colourSet D b :=
  (h.isCutColour b).isPathConnected.nonempty.some_mem

/-- The path to the point of a colour. -/
def markBasePath (b : Fin (colourComponents D).length) : Path x₀ (colourBase h b) :=
  (h.pathConnectedSpace.joined _ _).somePath

/-- The path along a colour to the point of a class. -/
def markInColour (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    Path (colourBase h (classColour h hw i j))
      (classPoint h.list (pieceStart_mem_tetraList i) (hw i j)) :=
  ((h.isCutColour _).isPathConnected.joinedIn _ (colourBase_mem h _) _
    (classPoint_mem_classColour h hw i j).1).somePath

/-- The group of a class is read injectively. -/
theorem pathHom_classMap_injective (i : Fin (pieceLists D).length) (j : Fin (k i))
    (γ : Path x₀ (classPoint h.list (pieceStart_mem_tetraList i) (hw i j))) :
    Function.Injective (pathHom (classMap h.list (pieceStart_mem_tetraList i) (w i j))
      ((pieceOf D (pieceStart D i)).classVertex (hw i j)) γ) :=
  (pi1Image_class h.list h.bands h.prismMap_mem_colour _ (h.isPiece_pieceStart i) (hw i j)
    (classColour_spec h hw i j)
    (classPoint_mem_classColour h hw i j) γ).2

include hall in
/-- **The marking of a decomposition.** -/
def marking : CutMarking (middleCut h.list h.bands) x₀ (Fin (pieceLists D).length)
    (fun i => Fin (k i)) (Fin (colourComponents D).length) where
  point i := pieceToBanded h.list (pieceStart_mem_tetraList i) (piecePoint h i)
  point_mem i := pieceToBanded_mem_compl h _ _
  path := markPath h x₀
  piece_ne_bot i := by
    obtain ⟨he, hinj⟩ := pi1Image_piece h.list h.bands (pieceStart_mem_tetraList i)
      (piecePoint h i) (pieceToBanded_mem_compl h _ _) (markPath h x₀ i)
    have := (h.isPiece_pieceStart i).nontrivial_fundamentalGroup (piecePoint h i)
    rw [he, Ne, MonoidHom.range_eq_bot_iff]
    intro h1
    obtain ⟨a, ha⟩ := exists_ne (1 : FundamentalGroup (pieceOf D (pieceStart D i)).space
      (piecePoint h i))
    exact ha (hinj ((DFunLike.congr_fun h1 a).trans (map_one _).symm))
  piece_fixes i := by
    obtain ⟨he, hinj⟩ := pi1Image_piece h.list h.bands (pieceStart_mem_tetraList i)
      (piecePoint h i) (pieceToBanded_mem_compl h _ _) (markPath h x₀ i)
    rw [he]
    exact ((h.isPiece_pieceStart i).fixesVertexInTrees (piecePoint h i)).of_mulEquiv
      (MonoidHom.ofInjective hinj)
  piece_cover x hx q hne := by
    obtain ⟨r, hr, hb, hrT, p, hp⟩ :=
      exists_piece_or_bot h.list h.bands h.isBall hx q hne
    obtain ⟨i, rfl⟩ := exists_pieceStart_eq hr hb
    exact ⟨i, ((joinedIn_compl_iff h.list h.bands hr hr (pieceStart_mem_tetraList i) hrT
      (piecePoint h i) p).2 rfl).trans hp.symm⟩
  piece_unique i i' hj := pieceStart_injective ((joinedIn_compl_iff h.list h.bands
    (pieceStart_mem i) (pieceStart_mem i') _ _ _ _).1 hj)
  col := colourSet D
  isColour := h.isCutColour
  base := colourBase h
  base_mem := colourBase_mem h
  basePath := markBasePath h x₀
  colour := classColour h hw
  compPoint i j := classPoint h.list (pieceStart_mem_tetraList i) (hw i j)
  compPoint_mem := classPoint_mem_classColour h hw
  inPiece := markInPiece h hw
  inPiece_mem := markInPiece_mem h hw
  inColour := markInColour h hw
  inColour_mem i j t := (((h.isCutColour _).isPathConnected.joinedIn _ (colourBase_mem h _) _
    (classPoint_mem_classColour h hw i j).1).somePath_mem t)
  comp_ne_bot i j := by
    rw [(pi1Image_class h.list h.bands h.prismMap_mem_colour _ (h.isPiece_pieceStart i) (hw i j)
      (classColour_spec h hw i j) (classPoint_mem_classColour h hw i j) _).1, Ne,
      MonoidHom.range_eq_bot_iff]
    intro h1
    have := ((h.isPiece_pieceStart i).fixesVertexInTrees_classSpace (hw i j)
      ((pieceOf D (pieceStart D i)).classVertex (hw i j))).2
    obtain ⟨a, ha⟩ := exists_ne (1 : FundamentalGroup _
      ((pieceOf D (pieceStart D i)).classVertex (hw i j)))
    exact ha (pathHom_classMap_injective h hw x₀ i j _
      ((DFunLike.congr_fun h1 a).trans (map_one _).symm))
  comp_fixes i j := by
    rw [(pi1Image_class h.list h.bands h.prismMap_mem_colour _ (h.isPiece_pieceStart i) (hw i j)
      (classColour_spec h hw i j) (classPoint_mem_classColour h hw i j) _).1]
    exact ((h.isPiece_pieceStart i).fixesVertexInTrees_classSpace (hw i j) _).1.of_mulEquiv
      (MonoidHom.ofInjective (pathHom_classMap_injective h hw x₀ i j _))
  comp_cover b x hx q hne := by
    obtain ⟨r, hr, hball, hrT, v, hv, hb, hj⟩ :=
      exists_class_or_bot h.list h.bands h.prismMap_mem_colour h.isBall hx q hne
    obtain ⟨i, rfl⟩ := exists_pieceStart_eq hr hball
    obtain ⟨j, ⟨l, hl⟩, -⟩ := hall i v hv
    have hcol : (colours D).getD (w i j) 0 = b :=
      (colours_eq_of_isWalk h.bands h.list hrT hl).trans hb
    have hij : JoinedIn (colourSet D b \ (middleCut h.list h.bands).surface)
        (classPoint h.list (pieceStart_mem_tetraList i) (hw i j)) x :=
      ((joinedIn_colour_iff h.list h.bands h.prismMap_mem_colour hr hr (pieceStart_mem_tetraList i)
        hrT (hw i j) hv hcol).2 ⟨rfl, l, hl⟩).trans hj.symm
    refine ⟨⟨i, j⟩, ⟨(classColour_eq_iff h hw i j b).2 hcol, hij⟩, ?_⟩
    rintro ⟨i', j'⟩ ⟨hb', hj'⟩
    obtain ⟨he, l', hl'⟩ := (joinedIn_colour_iff h.list h.bands h.prismMap_mem_colour
      (pieceStart_mem i') (pieceStart_mem i) (pieceStart_mem_tetraList i')
        (pieceStart_mem_tetraList i) (hw i' j')
      (hw i j) ((classColour_eq_iff h hw i' j' b).1 hb')).1 (hj'.trans hij.symm)
    obtain rfl := pieceStart_injective he
    obtain rfl : j' = j := (hall i' (w i' j) (hw i' j)).unique ⟨l', hl'⟩
      ⟨[w i' j], isWalk_singleton.2 ⟨rfl, rfl, hw i' j⟩⟩
    rfl

end LowDimensionalTopology.DiscDatum

end
