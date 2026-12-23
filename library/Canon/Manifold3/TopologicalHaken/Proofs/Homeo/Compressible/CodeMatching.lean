/-
Homeomorphic manifolds have matched pieces.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeForms
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ColourDegree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Forward
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceMatchingStep

/-!
# The pieces of homeomorphic manifolds match

A homeomorphism of banded lists carries the groups of the colours to conjugates and multiplies
their pairings by its sign.  So their piece trees pair pieces and classes with the pairings of the
classes in that ratio, and each pair of pieces has a homeomorphism that keeps the colours and has
the sign.

## Main results

* `LowDimensionalTopology.DiscDatum.pieceMatching`.
* `LowDimensionalTopology.DiscDatum.isMatched_code_of_homeomorph`: homeomorphic manifolds have matched codes.
-/

open Set Topology MulAction
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace IsTetrahedronList IsTopologicalHaken)
open NormalSurfaces (tetraList)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon.CharacterVariety (pi1Image)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable {D E : DiscDatum}

/-- An entry of the code is the piece of its first member. -/
theorem code_getElem_eq (i : Fin (pieceLists D).length) (hi : (i : ℕ) < (code D).2.length) :
    (code D).2[(i : ℕ)] = pieceOf D (pieceStart D i) := by
  have h : (code D).2[(i : ℕ)] =
      ((pieceLists D)[i], signsOn D (pieceLists D)[i], colours D) := by simp [code]
  rw [h, getElem_pieceLists_eq]

/-- With a colour every piece has a side. -/
theorem exists_sameMember_pieceSide (h : IsPieced D) (hpos : 0 < (colourComponents D).length)
    (i : Fin (pieceLists D).length) :
    ∃ v, SameMember (pieceOf D (pieceStart D i)).sides v v := by
  have hr := pieceStart_mem_tetraList i
  suffices hne : ∃ u, u ∈ sideList (pieceAt D (pieceStart D i)) by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨-, h3, hle, -⟩ := (mem_sideList_iff (isTetrahedronList_pieceAt h.list hr)).1 hu
    have hv := BoundarySign.getD_mem h3 0
    exact ⟨_, hle _ hv, hle _ hv, u, hu, hv, hv⟩
  by_contra! hno
  set S : Set (tetrahedraSpace (bandedList D)) :=
    Subtype.val ⁻¹' tetrahedraSpace (pieceAt D (pieceStart D i))
  have hfr : frontier S = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
    obtain ⟨u, hu, -⟩ := exists_mem_endTriangles_of_frontier h.list h.bands hr hx
    exact hno u hu
  have := h.pathConnectedSpace
  have huniv : S = univ := (isClopen_iff_frontier_eq_empty.2 hfr).eq_univ
    ⟨pieceToBanded h.list hr (piecePoint h i), (piecePoint h i).2⟩
  have hp : colourPoint h ⟨0, hpos⟩ ∈ S := huniv ▸ mem_univ _
  obtain ⟨u, hu, -⟩ := exists_closedFace_of_mem (mem_sides_of_mem_bandedSides h.list h.bands hr hp
    (colourPoint_mem h ⟨0, hpos⟩).1)
  exact hno u hu

/-- **The pieces match along a homeomorphism of the banded lists.** -/
theorem pieceMatching : PieceMatching := by
  intro c d D E hc hd hD hE H τ e hpos hcol hsign
  have h := isPieced_of_isDecomposition hc hD
  have h' := isPieced_of_isDecomposition hd hE
  choose k w hw hall using fun i => exists_classReps (pieceOf D (pieceStart D i)).1
    (sideList (pieceOf D (pieceStart D i)).1)
  choose k' w' hw' hall' using fun i => exists_classReps (pieceOf E (pieceStart E i)).1
    (sideList (pieceOf E (pieceStart E i)).1)
  replace hall := fun i => (hall i).1
  replace hall' := fun i => (hall' i).1
  have := h.pathConnectedSpace
  obtain ⟨x₀⟩ := (PathConnectedSpace.nonempty : Nonempty (tetrahedraSpace (bandedList D)))
  let A := codeTree h hw hall x₀
  let B := codeTree h' hw' hall' (H x₀)
  let HC : C(tetrahedraSpace (bandedList D), tetrahedraSpace (bandedList E)) := ⟨H, H.continuous⟩
  let φ : FundamentalGroup (tetrahedraSpace (bandedList D)) x₀ ≃*
      FundamentalGroup (tetrahedraSpace (bandedList E)) (H x₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map HC x₀)
      (FundamentalGroup.map_homeomorph_bijective H x₀)
  -- the colours
  have himage : ∀ b, ∀ p ∈ colourSet D b, H p ∈ colourSet E (τ b) :=
    fun b p hp => (hcol b).subset (mem_image_of_mem H hp)
  have hα : ∀ b, JoinedIn (colourSet E (τ b)) (H (colourBase h b)) (colourBase h' (τ b)) :=
    fun b => (h'.isCutColour (τ b)).isPathConnected.joinedIn _ (himage b _ (colourBase_mem h b)) _
      (colourBase_mem h' (τ b))
  let t : Fin (colourComponents D).length → FundamentalGroup _ (H x₀) := fun b =>
    pathLoop (markBasePath h' (H x₀) (τ b))
      (((markBasePath h x₀ b).map H.continuous).trans (hα b).somePath)
  have hsub : ∀ b, (A.sub b).map φ.toMonoidHom =
      (B.sub (τ b)).map (MulAut.conj (t b)).toMonoidHom := fun b => by
    show (pi1Image (colourSet D b) ⟨_, colourBase_mem h b⟩ (markBasePath h x₀ b)).map
        (FundamentalGroup.map HC x₀) =
      (pi1Image (colourSet E (τ b)) ⟨_, colourBase_mem h' (τ b)⟩
        (markBasePath h' (H x₀) (τ b))).map (MulAut.conj (t b)).toMonoidHom
    have hset : ∀ {W W' : Set (tetrahedraSpace (bandedList E))} (hW : W = W') {y} (hy : y ∈ W)
        (β : Path (H x₀) y), pi1Image W ⟨y, hy⟩ β = pi1Image W' ⟨y, hW ▸ hy⟩ β := by
      rintro W _ rfl y hy β
      rfl
    exact (map_pi1Image (x₀ := x₀) H (colourSet D b) (colourBase_mem h b)
      (markBasePath h x₀ b)).trans ((hset (hcol b) _ _).trans
        (pi1Image_eq_conj (himage b _ (colourBase_mem h b)) (colourBase_mem h' (τ b))
          ((markBasePath h x₀ b).map H.continuous) (markBasePath h' (H x₀) (τ b))
          (hα b).somePath (hα b).somePath_mem))
  -- the pairings of the colours
  have hdeg : ∀ b (Φ : A.sub b →* B.sub (τ b)), (∀ x, (Φ x : FundamentalGroup _ (H x₀)) =
      (t b)⁻¹ * φ x * t b) → ∀ c' e', colourForm h hw hall x₀ b (c'.comp Φ) (e'.comp Φ) =
        signOf e * colourForm h' hw' hall' (H x₀) (τ b) c' e' := by
    intro b Φ hΦ c' e'
    let δ := ((labelPath h b).map H.continuous).symm.trans
      ((hα b).somePath.trans (labelPath h' (τ b)))
    have hδ : ∀ s, δ s ∈ colourSet E (τ b) := fun s => by
      simp only [δ, Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply]
      split_ifs
      exacts [himage b _ (labelPath_mem h b _), (hα b).somePath_mem _, labelPath_mem h' _ _]
    have hloop : pathLoop (colourPath h' (H x₀) (τ b))
        (((colourPath h x₀ b).map H.continuous).trans δ) = t b := by
      refine (pathLoop_congr (Path.Homotopic.refl _) (δ' :=
        (((markBasePath h x₀ b).map H.continuous).trans (hα b).somePath).trans
          (labelPath h' (τ b))) ?_).trans (pathLoop_trans_right _ _ _)
      refine Path.Homotopic.Quotient.eq.1 ?_
      simp only [δ, colourPath, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (qmk ((labelPath h b).map H.continuous)),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    have key : ∀ (f : B.sub (τ b) →* Multiplicative ℤ) p p',
        FundamentalGroup.map HC x₀
            (pathHom ((bandedInput D).classToSpace (colourLabel h b)) _ (colourPath h x₀ b) p) =
          pathHom ((bandedInput E).classToSpace (colourLabel h' (τ b))) _
            (((colourPath h x₀ b).map H.continuous).trans δ) p' →
        (f.comp Φ).comp (colourHom h hw hall x₀ b) p =
          f.comp (colourHom h' hw' hall' (H x₀) (τ b)) p' := fun f p p' hp => by
      refine congrArg f (Subtype.ext ((hΦ _).trans ?_))
      show (t b)⁻¹ * FundamentalGroup.map HC x₀ (pathHom _ _ _ p) * t b =
        pathHom _ _ (colourPath h' (H x₀) (τ b)) p'
      rw [hp, pathHom_eq_conj _ (colourPath h' (H x₀) (τ b)), hloop]
      group
    exact cupPairing_colour_of_hasSign h.signed h.isHaken h'.signed h'.isHaken H hsign
      (sameMember_colourLabel h b) (sameMember_colourLabel h' (τ b)) (colourChosen h b)
      (colourChosen h' (τ b)) (colourPath h x₀ b) δ (fun s => (hδ s).1) (key c') (key e')
  obtain ⟨π, σ, a, s, hstab, hcolour, hs, hsurf, hforms⟩ :=
    PieceTree.exists_correspondence_pairing (A := A) (A' := B) φ τ t hsub (isSum_forms h hw hall x₀)
      (isSum_forms h' hw' hall' (H x₀)) (classForm_one h hw hall x₀)
      (classForm_one h' hw' hall' (H x₀)) (signOf e) hdeg
  refine ⟨π, fun i => ?_⟩
  show SignedHomeo (((code D).2[(i : ℕ)]'(by simp [code])).recolour
    (List.ofFn fun a => (τ a : ℕ))) ((code E).2[(π i : ℕ)]'(by simp [code])) e
  rw [code_getElem_eq, code_getElem_eq]
  obtain ⟨v, hv⟩ := exists_sameMember_pieceSide h hpos i
  obtain ⟨j₀, -⟩ := (hall i v hv).exists
  have : NeZero (k i) := ⟨fun h0 => (Fin.cast h0 j₀).elim0⟩
  have hr := pieceStart_mem_tetraList i
  have hr' := pieceStart_mem_tetraList (π i)
  obtain ⟨hrange, hinj⟩ := pi1Image_piece h.list h.bands hr (piecePoint h i)
    (pieceToBanded_mem_compl h _ _) (markPath h x₀ i)
  obtain ⟨hrange', hinj'⟩ := pi1Image_piece h'.list h'.bands hr' (piecePoint h' (π i))
    (pieceToBanded_mem_compl h' _ _) (markPath h' (H x₀) (π i))
  have hvert : stabilizer _ (A.vertex i) = (pathHom (pieceToBanded h.list hr) _
      (markPath h x₀ i)).range := (stabilizer_of _ _).trans hrange
  have hvert' : stabilizer _ (B.vertex (π i)) = (pathHom (pieceToBanded h'.list hr') _
      (markPath h' (H x₀) (π i))).range := (stabilizer_of _ _).trans hrange'
  refine signedHomeo_of_mulEquiv_ambient ((h.isPiece_pieceStart i).recolour _)
    (h'.isPiece_pieceStart (π i)) (hw i) (fun j => hw' (π i) (σ i j)) (hall i)
    (fun v hv => ?_) (pieceToBanded h.list hr) (pieceToBanded h'.list hr') (markPath h x₀ i)
    (markPath h' (H x₀) (π i)) hinj hinj' φ (a i)
    ((congrArg (Subgroup.map φ.toMonoidHom) hvert.symm).trans
      ((hstab i).trans (congrArg (Subgroup.map (MulAut.conj (a i)).toMonoidHom) hvert')))
    (fun j => (pieceOf D (pieceStart D i)).classVertex (hw i j))
    (fun j => (pieceOf E (pieceStart E (π i))).classVertex (hw' (π i) (σ i j)))
    (markInPieceSpace h hw i) (fun j => markInPieceSpace h' hw' (π i) (σ i j)) (s i)
    (fun j => (SetLike.ext_iff.1 hvert' _).1 (hs i j)) (fun j => ?_) (classChosen h hw i)
    (fun j => classChosen h' hw' (π i) (σ i j)) (fun j => ?_) (fun j Ψ hΨ cc cc' => ?_)
  · exact (σ i).bijective.existsUnique_iff.1 (hall' (π i) v hv)
  · have hD' := (pi1Image_class h.list h.bands h.prismMap_mem_colour _ (h.isPiece_pieceStart i)
      (hw i j) (classColour_spec h hw i j) (classPoint_mem_classColour h hw i j)
      (classPath h hw x₀ i j)).1
    have hE' := (pi1Image_class h'.list h'.bands h'.prismMap_mem_colour _
      (h'.isPiece_pieceStart (π i)) (hw' (π i) (σ i j)) (classColour_spec h' hw' _ _)
      (classPoint_mem_classColour h' hw' _ _) (classPath h' hw' (H x₀) (π i) (σ i j))).1
    exact ((congrArg (Subgroup.map φ.toMonoidHom) hD').symm.trans (hsurf i j)).trans
      (congrArg (Subgroup.map (MulAut.conj (a i * s i j)).toMonoidHom) hE')
  · -- the colours
    have hc1 := classColour_spec h hw i j
    have hc2 := classColour_spec h' hw' (π i) (σ i j)
    have hc3 : classColour h' hw' (π i) (σ i j) = τ (classColour h hw i j) := hcolour i j
    show ((pieceOf D (pieceStart D i)).recolour _).2.2.getD (w i j) 0 =
      (colours E).getD (w' (π i) (σ i j)) 0
    rw [PieceInput.getD_recolour _ _ (hw i j).1, hc1, hc2, hc3,
      List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · -- the pairings
    let ι' := MulEquiv.ofBijective (classHom h' hw' hall' (H x₀) (π i) (σ i j))
      ⟨fun p q hpq => pathHom_classMap_injective h' hw' (H x₀) (π i) (σ i j) _
        (congrArg Subtype.val hpq), classHom_surjective h' hw' hall' (H x₀) (π i) (σ i j)⟩
    have hmem : ∀ g : A.surf i j,
        (a i * s i j)⁻¹ * φ g * (a i * s i j) ∈ B.surf (π i) (σ i j) := fun g =>
      mem_map_conj_iff.1 ((hsurf i j).le ⟨g, g.2, rfl⟩)
    let Ψt : A.surf i j →* B.surf (π i) (σ i j) :=
      MonoidHom.mk' (fun g => ⟨_, hmem g⟩) fun g g' =>
        Subtype.ext (by simp only [Subgroup.coe_mul, map_mul]; group)
    have hcomp : ∀ f : FundamentalGroup _
          ((pieceOf E (pieceStart E (π i))).classVertex (hw' (π i) (σ i j))) →* Multiplicative ℤ,
        ((f.comp ι'.symm.toMonoidHom).comp Ψt).comp (classHom h hw hall x₀ i j) =
            f.comp Ψ ∧
          (f.comp ι'.symm.toMonoidHom).comp (classHom h' hw' hall' (H x₀) (π i) (σ i j)) = f :=
      fun f => ⟨MonoidHom.ext fun p => congrArg f (ι'.symm_apply_eq.2 (Subtype.ext (hΨ p).symm)),
        MonoidHom.ext fun p => congrArg f (ι'.symm_apply_apply p)⟩
    have key := hforms i j Ψt (fun g => rfl) (cc.comp ι'.symm.toMonoidHom)
      (cc'.comp ι'.symm.toMonoidHom)
    rw [classForm, classForm, (hcomp cc).1, (hcomp cc).2, (hcomp cc').1, (hcomp cc').2] at key
    exact key

/-- **Homeomorphic manifolds have matched codes.** -/
theorem isMatched_code_of_homeomorph {c d : ℕ × List (List ℕ)}
    (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hd : IsTopologicalHaken (tetrahedraSpace d)) (hD : isDecomposition c D = true)
    (hE : isDecomposition d E = true) (h : tetrahedraSpace c ≃ₜ tetrahedraSpace d) :
    ColouredCode.IsMatched RecolouredHomeo (code D) (code E) :=
  isMatched_of_homeomorph pieceMatching hc hd hD hE h

end LowDimensionalTopology.DiscDatum

end
