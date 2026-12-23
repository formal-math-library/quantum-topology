import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.InnerColumnPieces
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ReindexedPiece

/-!
# The cuts of a column in the order of a refinement

If the holes of a pair of cuts of a column refine those of a coarser piece at both times, the
refining data being carried by one map of space, then the two diagrams are cut along the composite
arc diagram, these cuts refine every pair of coarser ones, and up to the order of the holes they
are the cuts of the column.

## Main results

* `LinkCobordism.ColumnCut.exists_refined_cuts`.
-/

noncomputable section

open Set Function

namespace Canon

namespace Link

/-- A map of space that carries the parts of a refined piece to those of another takes a point of
each circle of the composite into the corresponding circle. -/
theorem exists_map_mem_refinedCircle {L L' : Link} {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ}
    {k' : ∀ i, Fin (d' i) → ℕ} {A : ArcCode k 0} {E : ∀ i, ArcCode (k' i) (k i)}
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {hole : ∀ i, Fin (k i) → PictureEnd} {hole' : ∀ i j, Fin (k' i j) → PictureEnd}
    {rim : Fin 0 → PictureEnd}
    {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {circ : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ i o, (∃ m, (hole i o).1 ∈ range (L.curve m)) ∧
      ∃ m, ψ (hole i o).1 ∈ range (L'.curve m))
    (h' : ∀ i j o, (∃ m, (hole' i j o).1 ∈ range (L.curve m)) ∧
      ∃ m, ψ (hole' i j o).1 ∈ range (L'.curve m))
    (q : Fin A.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
      {S // S ∈ A.loops fun i => (E i).arc})
    (hne : (L.refinedCircle hole' hole rim circle circ q).Nonempty) :
    ∃ x ∈ L.refinedCircle hole' hole rim circle circ q, ψ x ∈
      L'.refinedCircle (fun i j => Prod.map ψ id ∘ hole' i j) (fun i => Prod.map ψ id ∘ hole i) rim
        (fun a => ψ '' circle a) (fun i a => ψ '' circ i a) q := by
  obtain ⟨x, hx⟩ := hne
  rcases q with a | p | S
  · exact ⟨x, hx, mem_image_of_mem ψ hx⟩
  · exact ⟨x, hx, mem_image_of_mem ψ hx⟩
  obtain ⟨z, hz⟩ := A.loops_nonempty (fun i => (E i).arc_arc) S.2
  obtain ⟨hmem, hmap, hmap'⟩ : (∃ m, (glueEnd hole' hole rim z).1 ∈ range (L.curve m)) ∧
      (glueEnd (fun i j => Prod.map ψ id ∘ hole' i j) (fun i => Prod.map ψ id ∘ hole i) rim z).1 =
        ψ (glueEnd hole' hole rim z).1 ∧
      ∃ m, ψ (glueEnd hole' hole rim z).1 ∈ range (L'.curve m) := by
    rcases z with ⟨i, ⟨j, o⟩ | o⟩ | ⟨i, o⟩ | o
    · exact ⟨(h' i j o).1, rfl, (h' i j o).2⟩
    · exact ⟨(h i o).1, rfl, (h i o).2⟩
    · exact ⟨(h i o).1, rfl, (h i o).2⟩
    · exact o.elim0
  obtain ⟨m, hm⟩ := hmem
  obtain ⟨m', hm'⟩ := hmap'
  exact ⟨_, L.mem_loopCircle_iff.2 ⟨m, hm, z, hz, hm⟩,
    L'.mem_loopCircle_iff.2 ⟨m', hm', z, hz, hmap ▸ hm'⟩⟩

end Link

namespace LinkCobordism.ColumnCut

open BarNatan

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r s t : ℝ} {W W' : DrawnDiagram}

/-- **The cuts of a column along a refinement**: composite cuts at the two times that refine the
coarser ones and reindex the cuts of the column. -/
theorem exists_refined_cuts (K : T.ColumnCut c r s t W.drawing W'.drawing) (hst : s ≤ t)
    (hW : T.IsSliceAt s W.link) (hW' : T.IsSliceAt t W'.link)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ z o, φ (K.hole z o).1 = K.motion.spaceMap (K.hole z o).1)
    (hφ' : ∀ q, φ '' K.circle q = K.motion.spaceMap '' K.circle q) {d : ℕ} {k : Fin d → ℕ}
    {R R' : PictureRegion d} {A : ArcCode k 0} {hole hole' : ∀ i, Fin (k i) → PictureEnd}
    {circle circle' : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hend : ∀ i, Prod.map φ id ∘ hole i = hole' i) (hC : ∀ q, φ '' circle q = circle' q)
    (hpict : ∀ i u, W.link.shadow i u ∈ openRoundDisc R.centre R.radius)
    (hpict' : ∀ i u, W'.link.shadow i u ∈ openRoundDisc R'.centre R'.radius)
    {n : Fin d → ℕ} {ξ : ∀ i, Fin (n i) → Fin (1 + K.numOutside)}
    {E : ∀ i, ArcCode (fun j => K.numEnds (ξ i j)) (k i)}
    {circ : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (href : W.link.IsRefinedPiece R A hole (fun o => o.elim0) circle
      (fun i j => K.region.hole (ξ i j)) E (fun i j => K.hole (ξ i j)) circ)
    (href' : W'.link.IsRefinedPiece R' A hole' (fun o => o.elim0) circle'
      (fun i j => (K.region.hole (ξ i j)).map K.motion.planeMap) E
      (fun i j x => Prod.map K.motion.spaceMap id (K.hole (ξ i j) x)) fun i q => φ '' circ i q)
    (hbij : Bijective fun p : Fin (∑ i, n i) =>
      ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) :
    ∃ (cC : Cut (A.comp E) (flatPieces fun i j => K.tangle (ξ i j))
          (VirtualTangleDiagram.ofLinkDiagram W.diagram))
      (cD : Cut (A.comp E) (flatPieces fun i j => K.tangle' (ξ i j))
          (VirtualTangleDiagram.ofLinkDiagram W'.diagram)),
      (∀ {U : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (U i).numCrossings → ℝ × ℝ}
          {ends : ∀ i, Fin (U i).numCrossings → Fin 4 → PictureEnd}
          {inner : ∀ i, Fin (U i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
          (cA : Cut A U (VirtualTangleDiagram.ofLinkDiagram W.diagram))
          (cE : ∀ i, Cut (E i) (fun j => K.tangle (ξ i j)) (U i)),
          (∀ i x, W.drawing.crossingPoint (cA.crossing ⟨i, x⟩) = point i x) →
          (∀ z, W.drawing.circleSet (cA.circle z) = W.link.filledCircle ends hole
            (fun o => o.elim0) circle inner (Equiv.sumAssoc _ _ _ z)) →
          (∀ i j x, point i ((cE i).crossing ⟨j, x⟩) = K.point (ξ i j) x) →
          (∀ i z, inner i ((cE i).circle z) = W.link.filledCircle (fun j => K.ends (ξ i j))
            (fun j => K.hole (ξ i j)) (hole i) (circ i) (fun j => K.innerCircle (ξ i j))
              (Equiv.sumAssoc _ _ _ z)) →
          Cut.IsRefinement cA cE cC) ∧
      (∀ {U : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (U i).numCrossings → ℝ × ℝ}
          {ends : ∀ i, Fin (U i).numCrossings → Fin 4 → PictureEnd}
          {inner : ∀ i, Fin (U i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
          (cA : Cut A U (VirtualTangleDiagram.ofLinkDiagram W'.diagram))
          (cE : ∀ i, Cut (E i) (fun j => K.tangle' (ξ i j)) (U i)),
          (∀ i x, W'.drawing.crossingPoint (cA.crossing ⟨i, x⟩) = point i x) →
          (∀ z, W'.drawing.circleSet (cA.circle z) = W'.link.filledCircle ends hole'
            (fun o => o.elim0) circle' inner (Equiv.sumAssoc _ _ _ z)) →
          (∀ i j x, point i ((cE i).crossing ⟨j, x⟩) = K.point' (ξ i j) x) →
          (∀ i z, inner i ((cE i).circle z) = W'.link.filledCircle (fun j => K.ends' (ξ i j))
            (fun j x => Prod.map K.motion.spaceMap id (K.hole (ξ i j) x)) (hole' i)
            (fun q => φ '' circ i q) (fun j => K.innerCircle' (ξ i j))
              (Equiv.sumAssoc _ _ _ z)) →
          Cut.IsRefinement cA cE cD) ∧
      ∃ h : ArcCode.Reindexing (Equiv.ofBijective _ hbij) (A.comp E) K.code,
        Cut.IsReindexing (T := K.tangle) h cC K.cut ∧
          Cut.IsReindexing (T := K.tangle') h cD K.cut' := by
  have hmem : ∀ (Z : Link) (τ : ℝ), T.IsSliceAt τ Z → ∀ i u,
      ((Z.curve i u, τ) : SpaceTime) ∈ T.carrier := fun Z τ hZ i u =>
    hZ.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩)
  have hsub := (Link.isProper_refine href.isPiece.proper href.refines).subset
  have hsub' := (Link.isProper_refine href'.isPiece.proper href'.refines).subset
  have hrad := href.isPiece.proper.radius_pos
  have hrad' := href'.isPiece.proper.radius_pos
  have hD := W.drawing.isTangleIn_ofLinkDiagram hrad hpict
  have hD' := W'.drawing.isTangleIn_ofLinkDiagram hrad' hpict'
  obtain ⟨cC, hcC, hcC'⟩ := href.exists_cut (fun i j => K.isPlanar (ξ i j))
    (fun i j => K.isFilling (ξ i j)) hD
  obtain ⟨cD, hcD, hcD'⟩ := href'.exists_cut (fun i j => K.isPlanar' (ξ i j))
    (fun i j => K.isFilling' (ξ i j)) hD'
  refine ⟨cC, cD, fun cA cE h₁ h₂ h₃ h₄ =>
      href.isRefinement (fun i j => K.isFilling (ξ i j)) hD h₁ h₂ h₃ h₄ hcC hcC',
    fun cA cE h₁ h₂ h₃ h₄ =>
      href'.isRefinement (fun i j => K.isFilling' (ξ i j)) hD' h₁ h₂ h₃ h₄ hcD hcD', ?_⟩
  -- the composite in the order of the pair of cuts
  let π : Fin (∑ i, n i) ≃ Fin (1 + K.numOutside) := Equiv.ofBijective _ hbij
  have hbigK : W.link.IsPiece ⟨R.centre, R.radius, K.region.hole⟩ K.hole (fun o => o.elim0)
      K.circle K.code.arc :=
    K.isPiece.with_disc (fun i u => K.shadow_mem hW hst (hmem _ _ hW i u)
      (left_mem_Icc.2 hst)) hrad hpict fun z c₁ r₁ hz => by
        obtain ⟨p, rfl⟩ := hbij.2 z
        have h := hsub p
        simp only [PictureRegion.refine] at h
        rw [hz] at h
        exact h
  have hbigK' : W'.link.IsPiece
      ⟨R'.centre, R'.radius, fun z => (K.region.hole z).map K.motion.planeMap⟩
      (fun z j => Prod.map K.motion.spaceMap id (K.hole z j)) (fun o => o.elim0)
      (fun q => K.motion.spaceMap '' K.circle q) K.code.arc :=
    K.isPiece'.with_disc (fun i u => K.shadow_mem hW hst (hmem _ _ hW' i u)
      (right_mem_Icc.2 hst)) hrad' hpict' fun z c₁ r₁ hz => by
        obtain ⟨p, rfl⟩ := hbij.2 z
        have h := hsub' p
        simp only [PictureRegion.refine] at h
        simp only [PictureRegion.map] at hz
        rw [hz] at h
        exact h
  let eqv := (A.compFreeEquiv E).trans (Equiv.sumAssoc _ _ _)
  have hcomp := href.isPiece_comp eqv
  have hcomp' := href'.isPiece_comp eqv
  obtain ⟨h, hfree⟩ := hbigK.exists_reindexing (π := π) hcomp
  have hfree' : ∀ q, K.motion.spaceMap '' K.circle (h.free q) =
      (W'.link.refinedCircle (fun i j x => Prod.map K.motion.spaceMap id (K.hole (ξ i j) x))
        hole' (fun o => o.elim0) circle' (fun i a => φ '' circ i a) ∘ eqv) q := fun q => by
    obtain ⟨m, hm, -⟩ := (Set.ext_iff.1 hbigK'.range_circle _).1 ⟨h.free q, rfl⟩
    replace hm : K.motion.spaceMap '' K.circle (h.free q) = range (W'.link.curve m) := hm
    obtain ⟨m', hm', -⟩ := (Set.ext_iff.1 hcomp'.range_circle _).1 ⟨q, rfl⟩
    obtain ⟨m₀, hm₀, -⟩ := (Set.ext_iff.1 hcomp.range_circle _).1 ⟨q, rfl⟩
    obtain ⟨x, hx, hx'⟩ := Link.exists_map_mem_refinedCircle (L' := W'.link) φ
      (h := fun i o => ⟨(href.isPiece.isHoleList i).mem_image o,
        by
        have he : φ (hole i o).1 = (hole' i o).1 := congrArg Prod.fst (congrFun (hend i) o)
        exact he ▸ (href'.isPiece.isHoleList i).mem_image o⟩)
      (h' := fun i j o => ⟨(K.isPiece.isHoleList (ξ i j)).mem_image o,
        (hφ (ξ i j) o).symm ▸ (K.isPiece'.isHoleList (ξ i j)).mem_image o⟩)
      (eqv q) ((congrArg Set.Nonempty hm₀).symm ▸ range_nonempty _)
    have hmem₁ : φ x ∈ range (W'.link.curve m) := by
      rw [← hm, ← hφ', hfree q]
      exact mem_image_of_mem _ hx
    have hend' : ∀ z, (Prod.map φ id ∘ K.hole z) =
        fun j => Prod.map K.motion.spaceMap id (K.hole z j) := fun z =>
      funext fun j => Prod.ext (hφ z j) rfl
    simp only [hend, hend', hC] at hx'
    obtain ⟨u, hu⟩ := hmem₁
    obtain ⟨u', hu'⟩ := hm'.subset hx'
    rw [hm, hm', (W'.link.eq_imp m m' u u' (hu.trans hu'.symm)).1]
  have hI := hbigK.isReindexing (π := π) (h := h) K.isFilling hD hfree hcC hcC'
    K.crossingPoint_cut K.circleSet_cut
  have hI' := hbigK'.isReindexing (π := π) (h := h) K.isFilling' hD' hfree' hcD hcD'
    K.crossingPoint_cut' K.circleSet_cut'
  exact ⟨h, hI, hI'⟩

end LinkCobordism.ColumnCut

end Canon

end
