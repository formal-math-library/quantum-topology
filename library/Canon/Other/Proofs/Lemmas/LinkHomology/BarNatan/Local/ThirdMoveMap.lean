import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReidemeisterThree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReidemeisterThreeMirror
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ThirdMoveDrawn

/-!
# The formal maps of a third move drawn over the disc of two cuts

Two drawn diagrams that differ by a third move of either configuration drawn over the disc, and
are cut by one piece outside it, have formal maps of the move and of its inverse that are the maps
of the cuts given by a homotopy equivalence of degree zero over the disc and by its inverse.

## Main results

* `LinkDiagram.Drawing.IsCutBy.exists_map_thirdMove`,
  `LinkDiagram.Drawing.IsCutBy.exists_map_mirrorThirdMove`.
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace LinkDiagram.Drawing.IsCutBy

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram LinkHomology VirtualTangleDiagram

variable {D D' : LinkDiagram} {L L' : Link} {d : ℕ} {k : Fin d → ℕ} {R : PictureRegion d}
  {A : ArcCode k 0} {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {V : D.Drawing L} {T : ∀ i, VirtualTangleDiagram (k i)}
  {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {V' : D'.Drawing L'} {T' : ∀ i, VirtualTangleDiagram (k i)}
  {point' : ∀ i, Fin (T' i).numCrossings → ℝ × ℝ}
  {ends' : ∀ i, Fin (T' i).numCrossings → Fin 4 → PictureEnd}
  {inner' : ∀ i, Fin (T' i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}

/-- At the hole the spots of one piece are read along `G`, elsewhere as they are. -/
private theorem exists_spotFamily {i₀ : Fin d} (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (f : (c'.pieces i₀).Spot → (c.pieces i₀).Spot) :
    ∃ σ : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot,
      σ i₀ = f ∧ ∀ i (hi : i ≠ i₀), σ i = VirtualTangleDiagram.castSpot (hsame i hi) :=
  ⟨fun i => if hi : i = i₀ then cast (by rw [hi]) f
    else VirtualTangleDiagram.castSpot (hsame i hi), dif_pos rfl, fun _ hi => dif_neg hi⟩

/-- Pieces with as many crossings and one sum of signs have as many negative crossings. -/
private theorem numNegative_eq {n : ℕ} {P Q : VirtualTangleDiagram n}
    (τ : Fin P.numCrossings ≃ Fin Q.numCrossings) (hsum : P.signSum = Q.signSum) :
    Q.numNegative = P.numNegative := by
  have key : ∀ P : VirtualTangleDiagram n, P.numPositive + P.numNegative = P.numCrossings :=
    fun P => by
      rw [VirtualTangleDiagram.numPositive, VirtualTangleDiagram.numNegative,
        show (Finset.univ.filter fun x => P.isPositive x = false) =
          Finset.univ.filter fun x => ¬P.isPositive x = true by simp,
        Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h₁ := key P
  have h₂ := key Q
  have h₃ := Fintype.card_congr τ
  simp only [Fintype.card_fin] at h₃
  simp only [VirtualTangleDiagram.signSum] at hsum
  omega

/-- **A third move through cuts that go by places.** A third move drawn over the disc and its
inverse have as formal maps the maps of the cuts by an equivalence of degree zero over the disc
and by its inverse. -/
theorem exists_map_thirdMove (h : V.IsCutBy R hole circle point ends inner c)
    (h' : V'.IsCutBy R hole circle point' ends' inner' c') {i₀ : Fin d} {ctr : ℝ × ℝ} {r : ℝ}
    (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
    (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
    (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    {M : ReidemeisterThreeData D D'} {U : Set (ℝ × ℝ)} (hU : U ⊆ openRoundDisc ctr r)
    (hm : (ReidemeisterMove.three M).IsDrawnOver V V' U)
    (hV : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r → V.crossingPoint x ∈ U)
    (hV' : ∀ x, V'.crossingPoint x ∈ openRoundDisc ctr r → V'.crossingPoint x ∈ U)
    (hleave : ∀ x, V.EdgeInside x (openRoundDisc ctr r) → V.EdgeInside x (closure U))
    (hleave' : ∀ x, V'.EdgeInside x (openRoundDisc ctr r) → V'.EdgeInside x (closure U))
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc ctr r)
    (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc ctr r)
    (hruns : ∀ x y, x ≠ y → L.RunsThrough (openRoundDisc ctr r) x y →
      L'.RunsThrough (openRoundDisc ctr r) x y)
    (horder : V.SameRunOrder V' ctr r)
    {g : Fin L.numComponents → Fin L'.numComponents}
    (hstat : ∀ i z, (z 0, z 1) ∉ U → (z ∈ range (L'.curve (g i)) ↔ z ∈ range (L.curve i)))
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) :
    (T i₀).signSum = (T' i₀).signSum ∧
    ∃ E : HomotopyEquiv ((T i₀).bracket ℤ (hT i₀)) ((T' i₀).bracket ℤ (hT' i₀)),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      (ReidemeisterMove.three M).IsFormalMoveMap ℤ hD hD'
        (c.map c' hD hD' (slotFamily i₀ E.hom)) ∧
      (ReidemeisterMove.three M).IsFormalInverseMoveMap ℤ hD hD'
        (c'.map c hD' hD (slotFamily i₀ E.inv)) := by
  classical
  obtain ⟨w, w', G, τ, hfree₀, hfree₀', hpiece, hrim, hrim', hw, hw', hold, hsum, hfollow⟩ :=
    h.exists_triangle_three h' hdisc hout hT hsame hbig hU hV hV' hleave hleave' hesc hesc' hruns
      horder hstat hm
  obtain ⟨σ, hσ₀, hσ⟩ := exists_spotFamily (c := c) (c' := c') hsame
    (Sum.map G.symm (Fin.cast (hfree₀'.trans hfree₀.symm)))
  exact ⟨hsum, c.exists_isFormalMoveMap_three (R := ℤ) c' hD hD' hsame M hpiece hw hw' hold
    (numNegative_eq τ hsum) hfree₀ hrim hrim' hσ₀ hσ (hfollow σ hσ₀ hσ)⟩

/-- **A third move in the second configuration through cuts that go by places.** Such a move
drawn over the disc and its
inverse have as formal maps the maps of the cuts by an equivalence of degree zero over the disc
and by its inverse. -/
theorem exists_map_mirrorThirdMove (h : V.IsCutBy R hole circle point ends inner c)
    (h' : V'.IsCutBy R hole circle point' ends' inner' c') {i₀ : Fin d} {ctr : ℝ × ℝ} {r : ℝ}
    (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
    (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
    (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    {M : ReidemeisterThreeData D.mirror D'.mirror} {U : Set (ℝ × ℝ)} (hU : U ⊆ openRoundDisc ctr r)
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' U)
    (hV : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r → V.crossingPoint x ∈ U)
    (hV' : ∀ x, V'.crossingPoint x ∈ openRoundDisc ctr r → V'.crossingPoint x ∈ U)
    (hleave : ∀ x, V.EdgeInside x (openRoundDisc ctr r) → V.EdgeInside x (closure U))
    (hleave' : ∀ x, V'.EdgeInside x (openRoundDisc ctr r) → V'.EdgeInside x (closure U))
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc ctr r)
    (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc ctr r)
    (hruns : ∀ x y, x ≠ y → L.RunsThrough (openRoundDisc ctr r) x y →
      L'.RunsThrough (openRoundDisc ctr r) x y)
    (horder : V.SameRunOrder V' ctr r)
    {g : Fin L.numComponents → Fin L'.numComponents}
    (hstat : ∀ i z, (z 0, z 1) ∉ U → (z ∈ range (L'.curve (g i)) ↔ z ∈ range (L.curve i)))
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) :
    (T i₀).signSum = (T' i₀).signSum ∧
    ∃ E : HomotopyEquiv ((T i₀).bracket ℤ (hT i₀)) ((T' i₀).bracket ℤ (hT' i₀)),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      (ReidemeisterMove.mirrorThree M).IsFormalMoveMap ℤ hD hD'
        (c.map c' hD hD' (slotFamily i₀ E.hom)) ∧
      (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap ℤ hD hD'
        (c'.map c hD' hD (slotFamily i₀ E.inv)) := by
  classical
  obtain ⟨w, w', G, τ, hfree₀, hfree₀', hpiece, hrim, hrim', hw, hw', hold, hsum, hfollow⟩ :=
    h.exists_triangle_mirrorThree h' hdisc hout hT hsame hbig hU hV hV' hleave hleave' hesc hesc'
      hruns horder hstat hm (φ := mirrorPointMap M.slidPoint) (fun x => ⟨_,
        congrArg (mirrorPoint D') (M.slidPoint_inl ((D.rotateSlots (mirrorShift D)).symm x)),
        rfl⟩) fun _ => rfl
  obtain ⟨σ, hσ₀, hσ⟩ := exists_spotFamily (c := c) (c' := c') hsame
    (Sum.map G.symm (Fin.cast (hfree₀'.trans hfree₀.symm)))
  exact ⟨hsum, c.exists_isFormalMoveMap_mirrorThree (R := ℤ) c' hD hD' hsame M hpiece hw hw' hold
    (numNegative_eq τ hsum) hfree₀ hrim hrim' hσ₀ hσ (hfollow σ hσ₀ hσ)⟩

end LinkDiagram.Drawing.IsCutBy

end Canon

end
