/-
The forms of the colours and the classes of a decomposition.
-/
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.Pairing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeMarking
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ColourPairing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PathLoops

/-!
# The forms of a decomposition

Each colour of a decomposed manifold carries the pairing of its component of the banded list, and
each class of a piece the pairing of the class, both on the groups of the piece tree of the
marking.  The forms of the colours are the sums of those of their classes.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.codeTree`: the piece tree of the marking.
* `LowDimensionalTopology.DiscDatum.colourHom`, `LowDimensionalTopology.DiscDatum.classHom`: the loops of colours and
  classes in it.
* `LowDimensionalTopology.DiscDatum.colourForm`, `LowDimensionalTopology.DiscDatum.classForm`,
  `LowDimensionalTopology.DiscDatum.isSum_forms`.
-/

open Set Topology MulAction
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (mem_componentList_iff)
open Canon.CharacterVariety (pi1Image)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable {D : DiscDatum}

/-- A colour has a label. -/
theorem exists_colourLabel (hR : IsTetrahedronList (bandedList D))
    (b : Fin (colourComponents D).length) :
    ∃ v, SameMember (bandedInput D).sides v v ∧ (colours D).getD v 0 = b := by
  obtain ⟨r, hr, ha⟩ := exists_colourComponent b
  have hrS := mem_of_mem_componentStarts hr
  obtain ⟨-, h3, hle, -⟩ := (mem_sideList_iff hR).1 hrS
  have hv := BoundarySign.getD_mem h3 0
  refine ⟨_, ⟨hle _ hv, hle _ hv, r, hrS, hv, hv⟩,
    colours_getD_eq (u := r) (hle _ hv) ?_ hv⟩
  rw [ha]
  exact (mem_componentList_iff hrS).2 .refl

/-- A class of the sides of the banded list lies in its colour. -/
theorem classToSpace_mem_colourSet (hR : IsTetrahedronList (bandedList D)) {v : ℕ}
    {b : Fin (colourComponents D).length} (hb : (colours D).getD v 0 = b)
    (p : classSpace D.1.1 (sideList (bandedList D)) v) :
    (bandedInput D).classToSpace v p ∈ colourSet D b := by
  refine ⟨(classInclusion D.1.1 (sideList (bandedList D)) v p).2, fun z hz => ?_⟩
  obtain ⟨u, hu, -, hsupp⟩ := exists_closedFace_of_mem p.2
  obtain ⟨huU, y, hyu, l, hl⟩ := mem_classList.1 hu
  have hwalk : (colours D).getD v 0 = (colours D).getD y 0 := by
    clear hb hyu hsupp hu hz p
    induction hl using walk_induction with
    | base hy => rfl
    | step a x r ha hax hr ih =>
      obtain ⟨-, -, u', hu', hau, hxu⟩ := hax
      exact (colours_eq_of_side hR hu' hau hxu).trans ih
  exact ((colours_eq_of_side hR huU (hsupp z hz) hyu).trans hwalk.symm).trans hb

variable (h : IsPieced D)

namespace IsPieced

include h

theorem isTetrahedronList_banded : IsTetrahedronList (bandedList D) :=
  isTetrahedronList_bandedList h.list h.bands

theorem isSignedSurface :
    IsSignedSurface D.1.1 (tetraList (bandedList D)) D.2.2.1 (sideList (bandedList D)) := by
  have hs := h.signed
  simp only [isSigned, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hs
  exact isSignedSurface_sideList h.isHaken.2.2.1 hs.1 hs.2

end IsPieced

variable {k : Fin (pieceLists D).length → ℕ} {w : ∀ i, Fin (k i) → ℕ}
  (hw : ∀ i j, SameMember (pieceOf D (pieceStart D i)).sides (w i j) (w i j))
  (hall : ∀ i v, SameMember (pieceOf D (pieceStart D i)).sides v v →
    ∃! j, ∃ l, isWalk (pieceOf D (pieceStart D i)).sides (w i j) v l)
  (x₀ : tetrahedraSpace (bandedList D))

/-- **The piece tree of a decomposition.** -/
def codeTree : PieceTree (FundamentalGroup (tetrahedraSpace (bandedList D)) x₀)
    (Fin (pieceLists D).length) (fun i => Fin (k i)) (Fin (colourComponents D).length) :=
  haveI := h.pathConnectedSpace
  haveI := h.locallyPathConnectedSpace
  (marking h hw hall x₀).toPieceTree
    (exists_loops_null h.isHaken.2.2.1)
    (fun _ _ η ζ hη hζ => homotopic_of_mem_middleCut_surface h.list h.bands η ζ hη hζ)

/-- The label of a colour. -/
def colourLabel (b : Fin (colourComponents D).length) : ℕ :=
  (exists_colourLabel h.isTetrahedronList_banded b).choose

theorem sameMember_colourLabel (b : Fin (colourComponents D).length) :
    SameMember (bandedInput D).sides (colourLabel h b) (colourLabel h b) :=
  (exists_colourLabel h.isTetrahedronList_banded b).choose_spec.1

theorem colours_colourLabel (b : Fin (colourComponents D).length) :
    (colours D).getD (colourLabel h b) 0 = b :=
  (exists_colourLabel h.isTetrahedronList_banded b).choose_spec.2

/-- The point of the label of a colour. -/
abbrev colourPoint (b : Fin (colourComponents D).length) : tetrahedraSpace (bandedList D) :=
  (bandedInput D).classToSpace (colourLabel h b)
    ((bandedInput D).classVertex (sameMember_colourLabel h b))

theorem colourPoint_mem (b : Fin (colourComponents D).length) :
    colourPoint h b ∈ colourSet D b :=
  classToSpace_mem_colourSet h.isTetrahedronList_banded (colours_colourLabel h b) _

/-- The path along a colour to its label. -/
def labelPath (b : Fin (colourComponents D).length) :
    Path (colourBase h b) (colourPoint h b) :=
  ((h.isCutColour b).isPathConnected.joinedIn _ (colourBase_mem h b) _
    (colourPoint_mem h b)).somePath

theorem labelPath_mem (b : Fin (colourComponents D).length) (t : unitInterval) :
    labelPath h b t ∈ colourSet D b :=
  ((h.isCutColour b).isPathConnected.joinedIn _ (colourBase_mem h b) _
    (colourPoint_mem h b)).somePath_mem t

/-- The path to the label of a colour. -/
def colourPath (b : Fin (colourComponents D).length) : Path x₀ (colourPoint h b) :=
  (markBasePath h x₀ b).trans (labelPath h b)

/-- The loops of a colour in its group. -/
def colourHom (b : Fin (colourComponents D).length) :
    FundamentalGroup (classSpace D.1.1 (sideList (bandedList D)) (colourLabel h b))
      ((bandedInput D).classVertex (sameMember_colourLabel h b)) →*
      (codeTree h hw hall x₀).sub b :=
  (pathHom ((bandedInput D).classToSpace (colourLabel h b)) _ (colourPath h x₀ b)).codRestrict _
    fun p => pathHom_mem (colourBase_mem h b) _
      (classToSpace_mem_colourSet h.isTetrahedronList_banded (colours_colourLabel h b))
      (markBasePath h x₀ b) (labelPath h b) (labelPath_mem h b) p

/-- The path to the point of a class through its piece. -/
def classPath (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    Path x₀ (classPoint h.list (pieceStart_mem_tetraList i) (hw i j)) :=
  (markPath h x₀ i).trans (markInPiece h hw i j)

/-- The loops of a class in its group. -/
def classHom (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    FundamentalGroup (classSpace D.1.1 (sideList (pieceAt D (pieceStart D i))) (w i j))
      ((pieceOf D (pieceStart D i)).classVertex (hw i j)) →*
      (codeTree h hw hall x₀).surf i j :=
  (pathHom (classMap h.list (pieceStart_mem_tetraList i) (w i j)) _
      (classPath h hw x₀ i j)).codRestrict _ fun p =>
    ((pi1Image_class h.list h.bands h.prismMap_mem_colour _ (h.isPiece_pieceStart i) (hw i j)
      (classColour_spec h hw i j)
      (classPoint_mem_classColour h hw i j) (classPath h hw x₀ i j)).1).ge ⟨p, rfl⟩

/-- Every element of the group of a class is a loop of the class. -/
theorem classHom_surjective (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    Function.Surjective (classHom h hw hall x₀ i j) := fun g => by
  obtain ⟨p, hp⟩ := ((pi1Image_class h.list h.bands h.prismMap_mem_colour _
    (h.isPiece_pieceStart i) (hw i j)
    (classColour_spec h hw i j) (classPoint_mem_classColour h hw i j)
    (classPath h hw x₀ i j)).1).le g.2
  exact ⟨p, Subtype.ext hp⟩

/-- The carrier of a class is the loop of its two paths. -/
theorem carry_eq (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    (codeTree h hw hall x₀).carry i j = pathLoop (classPath h hw x₀ i j)
      ((markBasePath h x₀ (classColour h hw i j)).trans (markInColour h hw i j)) :=
  eq_pathLoop ((marking h hw hall x₀).carry_spec i j)

/-- Chosen paths in the component of a colour. -/
def colourChosen (b : Fin (colourComponents D).length) :
    ∀ p, Path ((bandedInput D).classVertex (sameMember_colourLabel h b)) p :=
  haveI : PathConnectedSpace (classSpace D.1.1 (sideList (bandedList D)) (colourLabel h b)) :=
    (exists_isOrientation_classChain h.isSignedSurface (sameMember_colourLabel h b)).1
  fun p => PathConnectedSpace.somePath
    (X := classSpace D.1.1 (sideList (bandedList D)) (colourLabel h b)) _ p

/-- Chosen paths in a class. -/
def classChosen (i : Fin (pieceLists D).length) (j : Fin (k i)) :
    ∀ p, Path ((pieceOf D (pieceStart D i)).classVertex (hw i j)) p :=
  haveI : PathConnectedSpace
      (classSpace D.1.1 (sideList (pieceAt D (pieceStart D i))) (w i j)) :=
    (exists_isOrientation_classChain (h.isPiece_pieceStart i).isSignedSurface (hw i j)).1
  fun p => PathConnectedSpace.somePath _ p

/-- The form of a colour. -/
def colourForm (b : Fin (colourComponents D).length)
    (c e : (codeTree h hw hall x₀).sub b →* Multiplicative ℤ) : ℤ :=
  cupPairing (tetraList (bandedList D)) D.2.2.1 (sideList (bandedList D))
    (classLabel (colourChosen h b)) (c.comp (colourHom h hw hall x₀ b))
    (e.comp (colourHom h hw hall x₀ b))

/-- The form of a class. -/
def classForm (i : Fin (pieceLists D).length) (j : Fin (k i))
    (c e : (codeTree h hw hall x₀).surf i j →* Multiplicative ℤ) : ℤ :=
  cupPairing (tetraList (pieceAt D (pieceStart D i))) (signsOn D (pieceAt D (pieceStart D i)))
    (sideList (pieceAt D (pieceStart D i))) (classLabel (classChosen h hw i j))
    (c.comp (classHom h hw hall x₀ i j)) (e.comp (classHom h hw hall x₀ i j))

/-- The form of a class vanishes on the trivial homomorphism. -/
theorem classForm_one (i : Fin (pieceLists D).length) (j : Fin (k i))
    (e : (codeTree h hw hall x₀).surf i j →* Multiplicative ℤ) :
    classForm h hw hall x₀ i j 1 e = 0 := by
  simp [classForm, cupPairing_eq_pairing, pairing, cupValue, chainEval]

/-- **The form of a colour is the sum of those of its classes.** -/
theorem isSum_forms :
    (codeTree h hw hall x₀).IsSum (colourForm h hw hall x₀) (classForm h hw hall x₀) := by
  classical
  intro b c e
  let A := codeTree h hw hall x₀
  have := h.pathConnectedSpace
  let δ : ∀ i j, Path (colourPoint h b)
      (classPoint h.list (pieceStart_mem_tetraList i) (hw i j)) := fun i j =>
    if hb : classColour h hw i j = b then
      (labelPath h b).symm.trans ((markInColour h hw i j).cast (by rw [hb]) rfl)
    else PathConnectedSpace.somePath _ _
  let part : (A.sub b →* Multiplicative ℤ) → ∀ i j,
      FundamentalGroup _ ((pieceOf D (pieceStart D i)).classVertex (hw i j)) →*
        Multiplicative ℤ := fun c i j =>
    if hb : classColour h hw i j = b then
      (c.comp (A.toSub b ⟨⟨i, j⟩, hb⟩)).comp (classHom h hw hall x₀ i j)
    else 1
  have hpart : ∀ (c : A.sub b →* Multiplicative ℤ) i j, (colours D).getD (w i j) 0 = b → ∀ g p,
      pathHom (classMap h.list (pieceStart_mem_tetraList i) (w i j)) _
          ((colourPath h x₀ b).trans (δ i j)) g =
        pathHom ((bandedInput D).classToSpace (colourLabel h b)) _ (colourPath h x₀ b) p →
        part c i j g = (c.comp (colourHom h hw hall x₀ b)) p := by
    intro c i j hcol g p hgp
    obtain rfl : classColour h hw i j = b := (classColour_eq_iff h hw i j b).2 hcol
    simp only [part, dif_pos rfl, MonoidHom.comp_apply]
    refine congrArg c (Subtype.ext (Eq.trans ?_ hgp))
    show A.carry i j * pathHom (classMap h.list (pieceStart_mem_tetraList i) (w i j)) _
      (classPath h hw x₀ i j) g * (A.carry i j)⁻¹ = _
    rw [show A.carry i j = _ from carry_eq h hw hall x₀ i j]
    refine (pathHom_eq_conj (classMap h.list (pieceStart_mem_tetraList i) (w i j))
      (classPath h hw x₀ i j) _ g).symm.trans ?_
    refine (DFunLike.congr_fun (pathHom_congr _ (γ := _) (δ := _) ?_) g).symm
    simp only [colourPath, δ, dif_pos rfl, Path.cast_rfl_rfl]
    refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (labelPath h _)),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have hker : ∀ (c : A.sub b →* Multiplicative ℤ) p,
      pathHom ((bandedInput D).classToSpace (colourLabel h b)) _ (colourPath h x₀ b) p = 1 →
        (c.comp (colourHom h hw hall x₀ b)) p = 1 := fun c p hp => by
    exact (congrArg c (show colourHom h hw hall x₀ b p = 1 from Subtype.ext hp)).trans (map_one c)
  have hsum := cupPairing_colour_eq_sum h.list h.bands h.signed h.isBall
    pieceStart_mem_tetraList getElem_pieceLists_eq hw hall (sameMember_colourLabel h b)
    (colours_colourLabel h b) (colourChosen h b) (colourPath h x₀ b) (classChosen h hw) δ
    (fun i j hcol t => by
      obtain rfl : classColour h hw i j = b := (classColour_eq_iff h hw i j b).2 hcol
      simp only [δ, dif_pos rfl, Path.cast_rfl_rfl, Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [labelPath_mem h _ _, (marking h hw hall x₀).inColour_mem i j _])
    (hker c) (hker e) (hpart c) (hpart e)
  show cupPairing _ _ _ _ _ _ = _
  refine hsum.trans ?_
  rw [finsum_eq_sum_of_fintype]
  show _ = ∑ p : {p : Σ i, Fin (k i) // classColour h hw p.1 p.2 = b},
    classForm h hw hall x₀ p.1.1 p.1.2 (c.comp (A.toSub b p)) (e.comp (A.toSub b p))
  rw [Finset.sum_sigma',
    Finset.univ_sigma_univ, ← Finset.sum_filter]
  refine (Finset.sum_subtype (p := fun p : Σ i, Fin (k i) => classColour h hw p.1 p.2 = b) _
    (fun p => ?_) _).trans (Finset.sum_congr rfl fun p _ => ?_)
  · simp [classColour_eq_iff]
  · simp only [part, dif_pos p.2]
    rfl

end LowDimensionalTopology.DiscDatum

end
