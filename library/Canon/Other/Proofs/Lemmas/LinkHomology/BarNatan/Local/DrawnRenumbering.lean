import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RelabelledCut

/-!
# Free circles of cuts of drawn diagrams that differ by renumberings

Two drawn diagrams are cut along one arc diagram into pieces that differ by renumberings, and a
map of space carries components onto components, the ends at the crossings and the circles of the
one picture onto those of the other. A relabelling that carries free circles along with it
respects the two cuts at the free circles.

## Main results

* `LinkDiagram.Drawing.fillCircle_renumbered`.
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace Link

variable {L L' : Link} (ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
  (hψ : ∀ i, ∃ j, ψ '' range (L.curve i) = range (L'.curve j))

include hψ in
/-- Where components go onto components, the component through a point of the image is the image
of that through the point. -/
theorem image_range_eq_of_mem {i : Fin L.numComponents} {j : Fin L'.numComponents}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ range (L.curve i))
    (hj : ψ x ∈ range (L'.curve j)) : ψ '' range (L.curve i) = range (L'.curve j) := by
  obtain ⟨j', hj'⟩ := hψ i
  obtain ⟨s, hs⟩ := hj'.subset ⟨x, hx, rfl⟩
  obtain ⟨t, ht⟩ := hj
  rw [hj', (L'.eq_imp j' j s t (hs.trans ht.symm)).1]

end Link

namespace LinkDiagram.Drawing

open UnorientedVirtualTangleDiagram BarNatan

variable {D D' : LinkDiagram} {L L' : Link} (V : D.Drawing L) (V' : D'.Drawing L') {d : ℕ}
  {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
  (hψ : ∀ i, ∃ j, ψ '' range (L.curve i) = range (L'.curve j))
  (hψimg : ∀ x, ψ x ∈ L'.image → x ∈ L.image)
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {ends' : ∀ i, Fin (T' i).numCrossings → Fin 4 → PictureEnd}
  {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {inner' : ∀ i, Fin (T' i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {σ : ∀ i, Fin (T i).numCrossings ≃ Fin (T' i).numCrossings}
  {τ : ∀ i, Fin (T i).numFreeCircles ≃ Fin (T' i).numFreeCircles}
  (hσ : ∀ i, IsRenumbering (D := c.pieces i) (D' := c'.pieces i) (σ i))
  (hends : ∀ i x j, ends' i (σ i x) j = Prod.map ψ id (ends i x j))
  (hinner : ∀ i q, inner' i (τ i q) = ψ '' inner i q)
  (hc : ∀ z, V.circleSet (c.circle z) =
    L.filledCircle ends hole (fun o => o.elim0) circle inner (Equiv.sumAssoc _ _ _ z))
  (hc' : ∀ z, V'.circleSet (c'.circle z) =
    L'.filledCircle ends' (fun i j => Prod.map ψ id (hole i j)) (fun o => o.elim0)
      (fun j => ψ '' circle j) inner' (Equiv.sumAssoc _ _ _ z))
  {M : D.Relabelling D'} (hM : ∀ f, V'.circleSet (M.circle f) = ψ '' V.circleSet f)
  (hT : ∀ i, (T i).IsPlanar)

include hψ hψimg hσ hends hinner hc hc' hM in
/-- **Free circles follow renumberings.** -/
theorem fillCircle_renumbered (B : ∀ i, Finset (Fin (T i).numCrossings))
    (f : Fin D.numFreeCircles) :
    ArcCode.fillCircle c.pieces hT A B
        (c.mapSpot c' (c.renumberSpot c' σ τ) (c'.closedPoint (inr (M.circle f)))) =
      ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inr f)) := by
  obtain ⟨z, rfl⟩ := c.circle.surjective f
  obtain ⟨z', hz'⟩ := c'.circle.surjective (M.circle (c.circle z))
  rw [← hz']
  have hsets := (congrArg V'.circleSet hz').trans (hM (c.circle z))
  rw [hc'] at hsets
  -- the free circle of the first cut that a free circle of the second comes from
  suffices key : ∃ w, c.circle w = c.circle z ∧
      ArcCode.fillCircle c.pieces hT A B
          (c.mapSpot c' (c.renumberSpot c' σ τ) (c'.closedPoint (inr (c'.circle z')))) =
        ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inr (c.circle w))) by
    obtain ⟨w, hw, h⟩ := key
    rwa [hw] at h
  have hfrom : ∀ w, L'.filledCircle ends' (fun i j => Prod.map ψ id (hole i j)) (fun o => o.elim0)
      (fun j => ψ '' circle j) inner' (Equiv.sumAssoc _ _ _ z') =
      ψ '' L.filledCircle ends hole (fun o => o.elim0) circle inner (Equiv.sumAssoc _ _ _ w) →
      c.circle w = c.circle z := fun w hw => V.circleSet_injective
    (ψ.injective.image_injective ((congrArg _ (hc w)).trans (hw.symm.trans hsets)))
  rcases z' with (a | ⟨i, q⟩) | S
  · refine ⟨inl (inl a), hfrom _ rfl, ?_⟩
    simp [Cut.closedPoint, closedSpot, Cut.spot, ArcCode.fillSpot, Cut.mapSpot]
  · obtain ⟨q, rfl⟩ := (τ i).surjective q
    refine ⟨inl (inr ⟨i, q⟩), hfrom _ (hinner i q), ?_⟩
    simp [Cut.closedPoint, closedSpot, Cut.spot, ArcCode.fillSpot, Cut.mapSpot, Cut.renumberSpot]
  · let f : ∀ i, Fin (T i).numCrossings × Fin 4 ≃ Fin (T' i).numCrossings × Fin 4 :=
      fun i => Equiv.prodCongr (σ i) (Equiv.refl _)
    have hf : ∀ i x, (T' i).edge ((f i).sumCongr (Equiv.refl _) x) =
        (f i).sumCongr (Equiv.refl _) ((T i).edge x) := fun i x => (hσ i x).symm
    let S₀ : A.EdgeLoop c.pieces := ⟨(ArcCode.placeMap f).symm.finsetCongr S.1,
      (A.map_mem_loops_iff f (fun i => (T i).edge_edge) (fun i => (T' i).edge_edge) hf).2 S.2⟩
    have hmem : ∀ y, y ∈ S₀.1 ↔ ArcCode.placeMap f y ∈ S.1 := fun y => by
      simp [S₀, Finset.mem_map_equiv]
    refine ⟨inr S₀, hfrom _ ?_, ?_⟩
    · let g := ArcCode.placeMap (k := k) (l := 0) fun i =>
        Equiv.sigmaEquivProd (Fin (T i).numCrossings) (Fin 4)
      let g' := ArcCode.placeMap (k := k) (l := 0) fun i =>
        Equiv.sigmaEquivProd (Fin (T' i).numCrossings) (Fin 4)
      have hS₀ : ∀ y, y ∈ A.loopsEquiv
          (fun i => Equiv.sigmaEquivProd (Fin (T i).numCrossings) (Fin 4)) S₀ ↔ g y ∈ S₀.1 :=
        fun y => by simp [ArcCode.loopsEquiv, g, Finset.mem_map_equiv]
      have hS : ∀ y, y ∈ A.loopsEquiv
          (fun i => Equiv.sigmaEquivProd (Fin (T' i).numCrossings) (Fin 4)) S ↔ g' y ∈ S.1 :=
        fun y => by simp [ArcCode.loopsEquiv, g', Finset.mem_map_equiv]
      have hcomm : ∀ y, glueEnd (k' := fun i (_ : Fin (T' i).numCrossings) => 4) ends'
            (fun i j => Prod.map ψ id (hole i j)) (fun o => o.elim0)
            (g'.symm (ArcCode.placeMap f (g y))) =
          Prod.map ψ id (glueEnd (k' := fun i (_ : Fin (T i).numCrossings) => 4) ends hole
            (fun o => o.elim0) y) := by
        rintro (⟨i, ⟨x, j⟩ | o⟩ | ⟨i, o⟩ | o)
        · exact hends i x j
        · rfl
        · rfl
        · exact o.elim0
      show L'.loopCircle _ _ _ _ = ψ '' L.loopCircle _ _ _ _
      ext p
      rw [Link.mem_loopCircle_iff]
      constructor
      · rintro ⟨j, hpj, y', hy', hyj⟩
        obtain ⟨y, rfl⟩ : ∃ y, g'.symm (ArcCode.placeMap f (g y)) = y' :=
          ⟨g.symm ((ArcCode.placeMap f).symm (g' y')), by simp⟩
        rw [hcomm, Prod.map_fst] at hyj
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hψimg _ (mem_iUnion.2 ⟨j, hyj⟩))
        rw [← Link.image_range_eq_of_mem ψ hψ hi hyj] at hpj
        obtain ⟨x, hx, rfl⟩ := hpj
        refine ⟨x, (L.mem_loopCircle_iff).2 ⟨i, hx, y, ?_, hi⟩, rfl⟩
        rw [hS, Equiv.apply_symm_apply] at hy'
        rwa [hS₀, hmem]
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, hxi, y, hy, hyi⟩ := (L.mem_loopCircle_iff).1 hx
        obtain ⟨j, hj⟩ := hψ i
        refine ⟨j, hj.subset ⟨x, hxi, rfl⟩, g'.symm (ArcCode.placeMap f (g y)), ?_, ?_⟩
        · rw [hS, Equiv.apply_symm_apply]
          rwa [hS₀, hmem] at hy
        · rw [hcomm]
          exact hj.subset ⟨_, hyi, rfl⟩
    · have hspot : ∀ y, c.mapSpot c' (c.renumberSpot c' σ τ) (A.pieceSpot c'.pieces y) =
          A.pieceSpot c.pieces ((ArcCode.placeMap f).symm y) := by
        rintro (⟨i, ⟨x, j⟩ | o⟩ | a) <;> rfl
      have hleft : c'.closedPoint (inr (c'.circle (inr S))) = A.pieceSpot c'.pieces S.point := by
        simp [Cut.closedPoint, closedSpot, Cut.spot, ArcCode.fillSpot]
      have hright : c.closedPoint (inr (c.circle (inr S₀))) = A.pieceSpot c.pieces S₀.point := by
        simp [Cut.closedPoint, closedSpot, Cut.spot, ArcCode.fillSpot]
      rw [hleft, hright, hspot, ArcCode.fillCircle_pieceSpot, ArcCode.fillCircle_pieceSpot]
      refine congrArg _ (congrArg inr (Subtype.ext (Quotient.sound
        (A.gluedClasses_of_glueSetoid ?_))))
      refine (A.mem_loop_iff (fun i => (T i).edge_edge) S₀.2 ?_).1 S₀.point_mem
      rw [hmem, Equiv.apply_symm_apply]
      exact S.point_mem

end LinkDiagram.Drawing

end Canon

end
