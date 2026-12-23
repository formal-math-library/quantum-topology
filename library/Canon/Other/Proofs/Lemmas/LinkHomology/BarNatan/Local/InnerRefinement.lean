import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ApartRefinement
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RefinedColumnCuts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section

/-!
# The cuts of a column inside a disc refine those of sections

At the times of two sections of a column the holes of a pair of cuts of a smaller column inside the
disc refine the pieces of the sections along one family of arc diagrams. The disc of the smaller is
in the piece over the larger, and all other pieces are cut alike at the two times. Over the larger
disc the fillings are cut by places, the places at the later time being those that a motion of the
smaller column which keeps the larger disc carries from the earlier ones.

## Main results

* `LinkCobordism.ColumnCut.Section.exists_innerRefinement`.
-/

noncomputable section

open Set Function

namespace Canon

namespace LinkCobordism.ColumnCut.Section

open BarNatan

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b s t : ℝ}
  {X Y W W' : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}

/-- **The cuts of a column inside refine those of the sections**, alike off the disc. -/
theorem exists_innerRefinement (S : K.Section s W) (S' : K.Section t W') (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hcol' : T.IsColumn c' r' s t)
    (hin : roundDisc c' r' ⊆ openRoundDisc c r)
    (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) :
    ∃ (n : Fin (1 + K.numOutside) → ℕ) (ξ : ∀ i, Fin (n i + 1) → Fin (1 + K'.numOutside))
      (E : ∀ i, ArcCode (fun j => K'.numEnds (ξ i j)) (K.numEnds i))
      (hbij : Bijective fun p : Fin (∑ i, (n i + 1)) =>
        ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
      (cE : ∀ i, Cut (E i) (fun j => K'.tangle (ξ i j)) (S.tangle i))
      (cE' : ∀ i, Cut (E i) (fun j => K'.tangle' (ξ i j)) (S'.tangle i))
      (cC : Cut (K.code.comp E) (flatPieces fun i j => K'.tangle (ξ i j))
        (VirtualTangleDiagram.ofLinkDiagram W.diagram))
      (cC' : Cut (K.code.comp E) (flatPieces fun i j => K'.tangle' (ξ i j))
        (VirtualTangleDiagram.ofLinkDiagram W'.diagram))
      (R : ArcCode.Reindexing (Equiv.ofBijective _ hbij) (K.code.comp E) K'.code),
      ξ K.discHole 0 = K'.discHole ∧ (∀ i, i ≠ K.discHole → ∀ j, ξ i j ≠ K'.discHole) ∧
        (∀ j, j ≠ 0 → ξ K.discHole j ≠ K'.discHole) ∧
        Cut.IsReindexing (T := K'.tangle) R cC K'.cut ∧
        Cut.IsReindexing (T := K'.tangle') R cC' K'.cut' ∧
        Cut.IsRefinement S.cut cE cC ∧ Cut.IsRefinement S'.cut cE' cC' ∧
        (∀ i, (E i).IsDirected (fun j => (K'.tangle (ξ i j)).isInward) (S.tangle i).isInward) ∧
        (∀ i, i ≠ K.discHole → HEq (cE i) (cE' i)) ∧
        ∃ (M : T.ColumnMotion c' r' (0, 0) K.largeRadius s t)
          (C : W.link.HoleCut S.discFilling (E K.discHole)
            (fun j => K'.region.hole (ξ K.discHole j)) (fun j => K'.hole (ξ K.discHole j))
            fun j => K'.placedFilling (ξ K.discHole j))
          (C' : W'.link.HoleCut S'.discFilling (E K.discHole)
            (fun j => (K'.region.hole (ξ K.discHole j)).map K'.motion.planeMap)
            (fun j x => Prod.map K'.motion.spaceMap id (K'.hole (ξ K.discHole j) x))
            fun j => K'.placedFilling' (ξ K.discHole j)),
          C.cut = cE K.discHole ∧ C'.cut = cE' K.discHole ∧
            (∀ u x, (M.planeFlow u x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r) ∧
            (∀ q, C'.circle q = M.spaceMap '' C.circle q) ∧
            ∀ z, (K'.region.hole z).map K'.motion.planeMap =
              (K'.region.hole z).map M.planeMap := by
  have hst := hcol'.lt
  have hW := S.isSliceAt
  have hW' := S'.isSliceAt
  have hsub := Icc_subset_Icc S.time_mem.1 S'.time_mem.2
  -- one map of space for both columns
  have hcolB := S.isColumn hcol hst S'
  obtain ⟨M, M', hMp, hMs, hMD⟩ := hcolB.exists_nested_motion hcol' hin
    (fun p hp hpt => K.shadow_mem hX hcol.lt.le hp (hsub hpt)) K.roundDisc_subset
  obtain ⟨hP, hE, hC⟩ := K.moved M hcol hX S.time_mem.1 hst.le S'.time_mem.2 S.isGenericOver
    hW W.drawing
  simp only [hMp] at hP
  simp only [hMs] at hE hC
  obtain ⟨hP', hE', hC'⟩ :=
    K'.moved M' hcol' hW le_rfl hst.le le_rfl S.isGenericOver hW W.drawing
  simp only [ColumnMotion.planeAt_start, ColumnMotion.planeAt_end, ColumnMotion.spaceAt_start,
    ColumnMotion.spaceAt_end, ColumnCut.circleAt, id_eq, image_id'] at hP' hE' hC'
  have hhole : ∀ i, ((K.regionAt s).hole i).map M'.planeMap = (K.regionAt t).hole i := fun i => by
    induction i using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      rw [K.regionAt_hole_disc, K.regionAt_hole_disc]
      rfl
    | right x =>
      rw [K.regionAt_hole_outside, K.regionAt_hole_outside]
      exact congrArg PictureHole.crossing (hP x)
  have hhole' : ∀ z, (K'.region.hole z).map M'.planeMap =
      (K'.region.hole z).map K'.motion.planeMap := fun z => by
    induction z using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      rw [K'.region_hole_disc]
      rfl
    | right y =>
      rw [K'.region_hole_outside]
      exact congrArg PictureHole.crossing (hP' y)
  have hend : ∀ i, (Prod.map M'.spaceMap id ∘ K.holeAt s i) = K.holeAt t i := fun i =>
    funext fun j => Prod.ext (hE i j) rfl
  have hend' : ∀ z, (Prod.map M'.spaceMap id ∘ K'.hole z) =
      fun j => Prod.map K'.motion.spaceMap id (K'.hole z j) := fun z =>
    funext fun j => Prod.ext (hE' z j) rfl
  have hkeep : ∀ z c₁ r₁, K'.region.hole z = .disc c₁ r₁ → c₁ = c' ∧ r₁ = r' := fun z c₁ r₁ hz => by
    induction z using Fin.addCases with
    | left z =>
      rw [Subsingleton.elim z 0, K'.region_hole_disc, PictureHole.disc.injEq] at hz
      exact ⟨hz.1.symm, hz.2.symm⟩
    | right y => simp [K'.region_hole_outside] at hz
  -- the inner data refine the outer piece at both times
  obtain ⟨n, ξ, E, circ, href, hroot, hbij⟩ :=
    K.exists_refinedHoles K' hcol hX hcol' S.time_mem.1 S'.time_mem.2 hW hin
  have href' : W'.link.IsRefinedPiece (K.regionAt t) K.code (K.holeAt t) (fun o => o.elim0)
      (K.circleAt t) (fun i j => (K'.region.hole (ξ i j)).map K'.motion.planeMap) E
      (fun i j x => Prod.map K'.motion.spaceMap id (K'.hole (ξ i j) x))
      (fun i q => M'.spaceMap '' circ i q) := by
    refine ⟨S'.isPiece, fun i => ?_⟩
    rw [← hhole i, ← hend i, show (fun j x => Prod.map K'.motion.spaceMap id (K'.hole (ξ i j) x)) =
      fun j => Prod.map M'.spaceMap id ∘ K'.hole (ξ i j) from funext fun j => (hend' (ξ i j)).symm,
      show (fun j => (K'.region.hole (ξ i j)).map K'.motion.planeMap) =
        fun j => (K'.region.hole (ξ i j)).map M'.planeMap from
          funext fun j => (hhole' (ξ i j)).symm]
    rcases href.refines i with ⟨c₁, r₁, hd, hp⟩ | ⟨hk, h0⟩
    · induction i using Fin.addCases with
      | right x =>
        rw [K.regionAt_hole_outside] at hd
        cases hd
      | left z =>
        obtain rfl := Subsingleton.elim z 0
        rw [K.regionAt_hole_disc, PictureHole.disc.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        refine .inl ⟨c, r, by rw [K.regionAt_hole_disc]; rfl, ?_⟩
        refine M'.isPiece_map hcol' hW hW' hp
          (fun x => by rw [← hMp]; exact M.planeMap_mem_openRoundDisc_iff x)
          (by rw [← hMs]; exact M.isRimList_map hcolB hW hW' hp.isRimList)
          (fun P hPi => .inl fun h => (Link.mem_interior_iff.1 hPi).2 0 ?_)
          (fun x => .inl ?_) (fun j c₁ r₁ hj => ?_) fun j P hj => .inl ?_
        · show P ∈ (K'.region.hole (ξ _ 0)).carrier
          rw [hroot, K'.region_hole_disc]
          exact le_of_lt (α := ℝ) h
        · rcases x with ⟨j, o⟩ | o
          · exact K'.hole_notMem (ξ _ j) o
          · exact fun h => hp.isRimList.notMem_openRoundDisc o (hin (le_of_lt (α := ℝ) h))
        · obtain ⟨rfl, rfl⟩ := hkeep _ c₁ r₁ hj
          exact ⟨⟨M'.mem_openRoundDisc_iff, M'.mem_roundDisc_iff, M'.exists_angle⟩,
            fun _ hP => .inl fun h => lt_irrefl _ (hP.symm.trans_lt h), hcol'.rim_transverse⟩
        · intro h
          change K'.region.hole (ξ (Fin.castAdd _ 0) j) = _ at hj
          generalize ξ (Fin.castAdd _ 0) j = z at hj
          induction z using Fin.addCases with
          | left z => rw [Subsingleton.elim z 0, K'.region_hole_disc] at hj; cases hj
          | right y =>
            rw [K'.region_hole_outside, PictureHole.crossing.injEq] at hj
            exact K'.outside_notMem y (hj ▸ le_of_lt (α := ℝ) h)
    · exact .inr ⟨⟨hk.eq_one, fun j => congrArg _ (hk.hole_eq j), hk.card_eq,
        fun j x => congrArg (Prod.map M'.spaceMap id) (hk.end_eq j x), hk.arc_eq⟩, h0⟩
  -- the order of the holes
  let π : Fin (∑ i, (n i + 1)) ≃ Fin (1 + K'.numOutside) := Equiv.ofBijective _ hbij
  have hπ : ∀ i j, π (finSigmaFinEquiv ⟨i, j⟩) = ξ i j := fun i j =>
    congrArg (fun u : Σ i, Fin (n i + 1) => ξ u.1 u.2) (Equiv.symm_apply_apply _ _)
  have hdisc : ∀ i j, ξ i j = K'.discHole →
      (⟨i, j⟩ : Σ i, Fin (n i + 1)) = ⟨K.discHole, 0⟩ := fun i j h =>
    finSigmaFinEquiv.injective
      (π.injective ((hπ i j).trans ((h.trans hroot.symm).trans (hπ _ _).symm)))
  have hinj : ∀ i, i ≠ K.discHole → ∀ j, ξ i j ≠ K'.discHole := fun i hi j h =>
    hi (congrArg Sigma.fst (hdisc i j h))
  have hinj₀ : ∀ j, j ≠ 0 → ξ K.discHole j ≠ K'.discHole := fun j hj h =>
    hj (eq_of_heq (Sigma.ext_iff.1 (hdisc _ j h)).2)
  have hsame : ∀ i, i ≠ K.discHole → ∀ j, K'.tangle (ξ i j) = K'.tangle' (ξ i j) := fun i hi j =>
    (K'.unchanged_crossing (hinj i hi j)).1
  -- cuts
  choose cE hcE hcE' using fun i =>
    Link.RefinesHole.exists_cut (href.refines i) (S.isFilling i)
    (fun j => K'.isPlanar (ξ i j)) (fun j => K'.isFilling (ξ i j))
  choose cF hcF hcF' using fun i =>
    Link.RefinesHole.exists_cut (href'.refines i) (S'.isFilling i)
    (fun j => K'.isPlanar' (ξ i j)) (fun j => K'.isFilling' (ξ i j))
  have hmem : ∀ (Z : Link) (τ : ℝ), T.IsSliceAt τ Z → ∀ i u,
      ((Z.curve i u, τ) : SpaceTime) ∈ T.carrier := fun Z τ hZ i u =>
    hZ.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩)
  obtain ⟨cC, cD, hA, hA', R, hI, hI'⟩ := K'.exists_refined_cuts hst.le hW hW' M'.spaceMap hE' hC'
    (R := K.regionAt s) (R' := K.regionAt t) (A := K.code) (hole := K.holeAt s)
    (hole' := K.holeAt t) (circle := K.circleAt s) (circle' := K.circleAt t) hend hC
    (fun i u => K.shadow_mem hX hcol.lt.le (hmem _ _ hW i u) S.time_mem)
    (fun i u => K.shadow_mem hX hcol.lt.le (hmem _ _ hW' i u) S'.time_mem) href href' hbij
  refine ⟨n, ξ, E, hbij, cE, cF, cC, cD, R, hroot, hinj, hinj₀, hI, hI',
    hA S.cut cE S.crossingPoint_cut S.circleSet_cut hcE hcE',
    hA' S'.cut cF S'.crossingPoint_cut S'.circleSet_cut hcF hcF', fun i => ?_, fun i hi => ?_,
    M', ⟨circ _, K.regionAt_hole_disc s ▸ href.refines _, cE _, hcE _, hcE' _⟩,
    ⟨_, K.regionAt_hole_disc t ▸ href'.refines _, cF _, hcF _, hcF' _⟩, rfl, rfl, hMD,
    fun _ => rfl, fun z => (hhole' z).symm⟩
  · rw [show (fun j => (K'.tangle (ξ i j)).isInward) =
        fun j o => !(K'.hole (ξ i j) o).2 from
      funext fun j => funext (K'.isFilling (ξ i j)).isInward_eq,
      show (S.tangle i).isInward = fun o => !(K.holeAt s i o).2 from
        funext (S.isFilling i).isInward_eq]
    exact (href.refines i).isDirected
  have hsing := S.outside_crossing hi
  have gen : ∀ {T T' : ∀ j, VirtualTangleDiagram (K'.numEnds (ξ i j))}
      {D D' : VirtualTangleDiagram (K.numEnds i)}, T = T' → D = D' → D.numCrossings = 1 →
      D.numFreeCircles = 0 → ∀ (u : BarNatan.Cut (E i) T D) (v : BarNatan.Cut (E i) T' D'),
      HEq u v := by
    rintro T _ D _ rfl rfl h1 h0 u v
    have : Subsingleton (Fin D.numCrossings) := by rw [h1]; infer_instance
    have : IsEmpty (Fin D.numFreeCircles) := by rw [h0]; infer_instance
    exact heq_of_eq (u.eq_of_subsingleton v)
  exact gen (funext (hsame i hi)) (S.tangle_eq S' hi) hsing.1 hsing.2 _ _

end LinkCobordism.ColumnCut.Section

end Canon

end
