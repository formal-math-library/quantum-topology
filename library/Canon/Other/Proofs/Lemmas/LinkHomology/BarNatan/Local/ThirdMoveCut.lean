import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TriangleRuns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleEdges

/-!
# A third move drawn over the disc of two cuts

Two drawn diagrams that differ by the slide of a triangle drawn over the disc, and are cut by one
piece outside it, have over the disc the pieces of a triangle move: each way out ends on the rim
at the same point in both, the runs keeping their order. Points follow the cuts along the slide.

## Main results

* `LinkDiagram.Drawing.IsCutBy.exists_triangle`.
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace UnorientedVirtualTangleDiagram.Triangle

/-- Sliding carries sides to sides. -/
theorem slide_side : ∀ x : Slot, ¬IsOut x → side (slide x) = slide (side x) := by decide

/-- The slot opposite to a slid one is reached from the slot by a side and a crossing. -/
theorem slide_opposite : ∀ x : Slot,
    (¬IsOut (x.1, x.2 + 2) ∧ ((slide x).1, (slide x).2 + 2) = side (x.1, x.2 + 2)) ∨
      (¬IsOut x ∧ ((slide x).1, (slide x).2 + 2) = ((side x).1, (side x).2 + 2)) := by decide

end UnorientedVirtualTangleDiagram.Triangle

namespace LinkDiagram.Drawing.IsCutBy

open BarNatan UnorientedVirtualTangleDiagram LinkHomology VirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Slot IsOut side slide upperAt level)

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

section piece

variable {i₀ : Fin d} {ctr : ℝ × ℝ} {r : ℝ} {ε : Bool} {v : Fin 3 ↪ Fin D.numCrossings}
  {base : Fin 3 → Fin 4} (h : V.IsCutBy R hole circle point ends inner c)
  (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)

include h hdisc hout

/-- The crossings over the disc are the corners of a triangle that is drawn there, and its ways
out end on the rim. -/
theorem exists_triangleFrame
    (hedge : ∀ s, ¬IsOut s → D.edge (v s.1, base s.1 + orientSlot ε s.2) =
      (v (side s).1, base (side s).1 + orientSlot ε (side s).2))
    (hin : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r ↔ ∃ j, v j = x)
    (hside : ∀ s, ¬IsOut s →
      V.EdgeInside (v s.1, base s.1 + orientSlot ε s.2) (openRoundDisc ctr r))
    (hleave : ∀ s, IsOut s →
      ¬V.EdgeInside (v s.1, base s.1 + orientSlot ε s.2) (openRoundDisc ctr r)) :
    ∃ w : Fin 3 ↪ Fin (T i₀).numCrossings, Function.Surjective w ∧
      (∀ j, c.crossing ⟨i₀, w j⟩ = v j) ∧
      (∀ s, ¬IsOut s →
        (T i₀).edge (cornerPlace (D := (T i₀).toUnorientedVirtualTangleDiagram) ε w base s) =
          cornerPlace (D := (T i₀).toUnorientedVirtualTangleDiagram) ε w base (side s)) ∧
      ∀ s, IsOut s → ∃ o,
        (T i₀).edge (cornerPlace (D := (T i₀).toUnorientedVirtualTangleDiagram) ε w base s) =
          inr o := by
  choose w hw using fun j => h.exists_crossing_disc hdisc hout ((hin (v j)).2 ⟨j, rfl⟩)
  have hwi : Injective w := fun j j' e => v.injective ((hw j).symm.trans
    ((congrArg (fun z => c.crossing ⟨i₀, z⟩) e).trans (hw j')))
  have hsurj : Function.Surjective w := fun z => by
    obtain ⟨j, hj⟩ := (hin _).1 (h.crossingPoint_disc hdisc z)
    exact ⟨j, eq_of_heq (Sigma.mk.inj (c.crossing.injective ((hw j).trans hj))).2⟩
  have hfill := h.isFilling_disc hdisc
  refine ⟨⟨w, hwi⟩, hsurj, hw, fun s hs => ?_, fun s hs => ?_⟩
  · refine hfill.edge_eq_of_edgeInside V (fun z => c.crossing ⟨i₀, z⟩) (h.crossingPoint_cut i₀) ?_
      subset_rfl ?_
    · show D.edge (c.crossing ⟨i₀, w s.1⟩, _) = (c.crossing ⟨i₀, w (side s).1⟩, _)
      rw [hw, hw]; exact hedge s hs
    · show V.EdgeInside (c.crossing ⟨i₀, w s.1⟩, _) _
      rw [hw]; exact hside s hs
  · have hn := hleave s hs
    simp only [LinkDiagram.Drawing.EdgeInside, not_forall] at hn
    obtain ⟨p, hp, hp'⟩ := hn
    obtain ⟨o, ho, -⟩ := hfill.exists_rim_of_liesOn V (fun z => c.crossing ⟨i₀, z⟩)
      (h.crossingPoint_cut i₀) (x := w s.1) (j := base s.1 + orientSlot ε s.2) (p := p)
      (by rw [hw]; exact hp) hp'
    exact ⟨o, ho⟩

end piece

variable {i₀ : Fin d} {ctr : ℝ × ℝ} {r : ℝ} {ε : Bool} {O : Type}
  {o : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings}
  {o' : O ↪ Fin (VirtualTangleDiagram.ofLinkDiagram D').numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {v' : Fin 3 ↪ Fin D'.numCrossings}
  {base base' : Fin 3 → Fin 4}
  {F : (VirtualTangleDiagram.ofLinkDiagram D).Place ≃ (VirtualTangleDiagram.ofLinkDiagram D').Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings}

open scoped Classical in
/-- **A third move through cuts that go by places.** Where the slide of a triangle is drawn over
the disc, the pieces over it differ by the slide of a triangle whose ways out reach the rim, they
have no circles and one sum of signs, the crossings outside keep their holes, and points follow
the cuts along the slide. -/
theorem exists_triangle (h : V.IsCutBy R hole circle point ends inner c)
    (h' : V'.IsCutBy R hole circle point' ends' inner' c')
    (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
    (hT : ∀ i, (T i).IsPlanar) (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    (hmove : IsTriangleMove
      (D := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      (D' := (VirtualTangleDiagram.ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
      ε o o' v base v' base' F ρ)
    (hoρ : ∀ i, ρ (o i) = o' i) (hbase : ∀ j, base' j = base j + 2)
    (hsign : ∀ j, D'.isPositive (v' j) = D.isPositive (v j))
    (hin : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r ↔ ∃ j, v j = x)
    (hin' : ∀ x, V'.crossingPoint x ∈ openRoundDisc ctr r ↔ ∃ j, v' j = x)
    (hside : ∀ s, ¬IsOut s →
      V.EdgeInside (v s.1, base s.1 + orientSlot ε s.2) (openRoundDisc ctr r))
    (hside' : ∀ s, ¬IsOut s →
      V'.EdgeInside (v' s.1, base' s.1 + orientSlot ε s.2) (openRoundDisc ctr r))
    (hleave : ∀ s, IsOut s →
      ¬V.EdgeInside (v s.1, base s.1 + orientSlot ε s.2) (openRoundDisc ctr r))
    (hleave' : ∀ s, IsOut s →
      ¬V'.EdgeInside (v' s.1, base' s.1 + orientSlot ε s.2) (openRoundDisc ctr r))
    (he : ∀ x, V.crossingPoint x ∉ openRoundDisc ctr r →
      V'.crossingPoint (ρ x) = V.crossingPoint x)
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc ctr r)
    (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc ctr r)
    (hruns : ∀ x y, x ≠ y → L.RunsThrough (openRoundDisc ctr r) x y →
      L'.RunsThrough (openRoundDisc ctr r) x y)
    (horder : V.SameRunOrder V' ctr r) :
    ∃ (w : Fin 3 ↪ Fin (T i₀).numCrossings) (w' : Fin 3 ↪ Fin (T' i₀).numCrossings)
      (G : (T i₀).Place ≃ (T' i₀).Place)
      (τ : Fin (T i₀).numCrossings ≃ Fin (T' i₀).numCrossings)
      (hfree : (T i₀).numFreeCircles = 0) (hfree' : (T' i₀).numFreeCircles = 0),
      IsTriangleMove (D := (T i₀).toUnorientedVirtualTangleDiagram)
        (D' := (T' i₀).toUnorientedVirtualTangleDiagram) ε
        (Function.Embedding.ofIsEmpty : Fin 0 ↪ _) (Function.Embedding.ofIsEmpty : Fin 0 ↪ _)
        w base w' base' G τ ∧
      (∀ s, IsOut s → ∃ p, (T i₀).edge
        (cornerPlace (D := (T i₀).toUnorientedVirtualTangleDiagram) ε w base s) = inr p) ∧
      (∀ s, IsOut s → ∃ p, (T' i₀).edge
        (cornerPlace (D := (T' i₀).toUnorientedVirtualTangleDiagram) ε w' base' s) = inr p) ∧
      (∀ j, c.crossing ⟨i₀, w j⟩ = v j) ∧ (∀ j, c'.crossing ⟨i₀, w' j⟩ = v' j) ∧
      (∀ i (hi : i ≠ i₀) x, ρ (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
        finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i hi))
          x⟩) ∧
      (T i₀).signSum = (T' i₀).signSum ∧
      ∀ (φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram),
        (∀ x, ∃ y, φ (inl x) = inl y ∧ F (inl x) = inl y) →
        ∀ g : Fin L.numComponents → Fin L'.numComponents,
        (∀ i z, (z 0, z 1) ∉ openRoundDisc ctr r → z ∈ range (L'.curve (g i)) →
          z ∈ range (L.curve i)) →
        (∀ q, ∃ q', φ (inr q) = inr q' ∧ (V'.freeCircle q').1 = g (V.freeCircle q).1) →
        ∀ σ : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot,
        σ i₀ = Sum.map G.symm (Fin.cast (hfree'.trans hfree.symm)) →
        (∀ i (hi : i ≠ i₀), σ i = VirtualTangleDiagram.castSpot (hsame i hi)) →
        ∀ B, c.FollowsPoints c' hT B σ φ := by
  have hfill := h.isFilling_disc hdisc
  have hfill' := h'.isFilling_disc hdisc
  have hslot : ∀ s, ¬IsOut s → D.edge (v s.1, base s.1 + orientSlot ε s.2) =
      (v (side s).1, base (side s).1 + orientSlot ε (side s).2) := fun s hs =>
    inl_injective (hmove.slide.frame.edge_side s hs)
  have hslot' : ∀ s, ¬IsOut s → D'.edge (v' s.1, base' s.1 + orientSlot ε s.2) =
      (v' (side s).1, base' (side s).1 + orientSlot ε (side s).2) := fun s hs =>
    inl_injective (hmove.slide.frame'.edge_side s hs)
  obtain ⟨w, hwsurj, hw, hws, hwrim⟩ :=
    h.exists_triangleFrame hdisc hout hslot hin hside hleave
  obtain ⟨w', hwsurj', hw', hws', hwrim'⟩ :=
    h'.exists_triangleFrame hdisc hout hslot' hin' hside' hleave'
  -- the runs of the strands
  set β := decide ((base 2 : ℕ) % 2 = 1) with hβ
  have hβ' : decide ((base' 2 : ℕ) % 2 = 1) = β := by rw [hβ, hmove.third]
  have hf := h.crossingPoint_cut i₀
  have hf' := h'.crossingPoint_cut i₀
  obtain ⟨X, Y, hXY⟩ := hfill.exists_levelRuns V hesc (fun z => c.crossing ⟨i₀, z⟩) hf
    hmove.first.1 hmove.second.1 hβ.symm hws
  obtain ⟨X', Y', hXY'⟩ := hfill'.exists_levelRuns V' hesc' (fun z => c'.crossing ⟨i₀, z⟩) hf'
    hmove.first.2 hmove.second.2 hβ' hws'
  obtain ⟨rfl, rfl⟩ := horder ε β (fun j => c.crossing ⟨i₀, w j⟩)
    (fun j => c'.crossing ⟨i₀, w' j⟩) X Y X' Y'
    (fun y hy => ((hin y).1 hy).imp fun j hj => (hw j).trans hj)
    (fun y hy => ((hin' y).1 hy).imp fun j hj => (hw' j).trans hj) hXY hXY'
    (hfill.injective_shadow_levelRuns V (fun z => c.crossing ⟨i₀, z⟩) hf hmove.first.1
      hmove.second.1 hβ.symm hws hwrim hXY)
    (hfill'.injective_shadow_levelRuns V' (fun z => c'.crossing ⟨i₀, z⟩) hf' hmove.first.2
      hmove.second.2 hβ' hws' hwrim' hXY')
  -- sliding keeps the directions
  have hdir : ∀ s, D'.isOutgoing (v' (slide s).1, base' (slide s).1 + orientSlot ε (slide s).2) =
      D.isOutgoing (v s.1, base s.1 + orientSlot ε s.2) := by
    have hadd : ∀ ε (a r : Fin 4), a + 2 + orientSlot ε r = a + orientSlot ε (r + 2) := by decide
    have hflip : ∀ s : Slot, D.isOutgoing (v s.1, base s.1 + orientSlot ε (s.2 + 2)) =
        !D.isOutgoing (v s.1, base s.1 + orientSlot ε s.2) := fun s => by
      have : ∀ ε (r : Fin 4), orientSlot ε (r + 2) = orientSlot ε r + 2 := by decide
      rw [this, ← add_assoc]
      exact D.isOutgoing_opposite (v s.1, base s.1 + orientSlot ε s.2)
    have hedge : ∀ s, ¬IsOut s →
        D.isOutgoing (v (side s).1, base (side s).1 + orientSlot ε (side s).2) =
          !D.isOutgoing (v s.1, base s.1 + orientSlot ε s.2) := fun s hs => by
      rw [← hslot s hs]
      exact D.isOutgoing_edge _
    intro s
    have hpos : ∀ (j : Fin 3) (a : Fin 4),
        D'.isOutgoing (v' j, a) = D.isOutgoing (v j, a) := fun j a => by
      simp only [LinkDiagram.isOutgoing, hsign j]
    rw [hbase, hadd, hpos]
    rcases Triangle.slide_opposite s with ⟨hs, e⟩ | ⟨hs, e⟩ <;> obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    · rw [show (slide s).1 = _ from e₁, show (slide s).2 + 2 = _ from e₂, hedge _ hs]
      dsimp only
      rw [hflip, Bool.not_not]
    · rw [show (slide s).1 = _ from e₁, show (slide s).2 + 2 = _ from e₂]
      dsimp only
      rw [hflip, hedge _ hs, Bool.not_not]
  -- the slide of the places
  let P : Slot → Fin (T i₀).numCrossings × Fin 4 := fun s =>
    (w s.1, base s.1 + orientSlot ε s.2)
  let P' : Slot → Fin (T' i₀).numCrossings × Fin 4 := fun s =>
    (w' s.1, base' s.1 + orientSlot ε s.2)
  have hPbij : ∀ {n : ℕ} (u : Fin 3 ↪ Fin n) (b : Fin 3 → Fin 4), Function.Surjective u →
      Bijective fun s : Slot => (u s.1, b s.1 + orientSlot ε s.2) := fun {n} u b hu => by
    refine ⟨fun s t e => ?_, fun ⟨z, a⟩ => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      have := u.injective e₁
      obtain ⟨j, r⟩ := s
      obtain rfl : j = t.1 := this
      exact Prod.ext rfl (Function.Involutive.injective (orientSlot_orientSlot ε)
        (add_left_cancel e₂))
    · obtain ⟨j, rfl⟩ := hu z
      exact ⟨(j, orientSlot ε (a - b j)), by simp [orientSlot_orientSlot]⟩
  let E : Slot ≃ Fin (T i₀).numCrossings × Fin 4 := Equiv.ofBijective P (hPbij w base hwsurj)
  let E' : Slot ≃ Fin (T' i₀).numCrossings × Fin 4 := Equiv.ofBijective P' (hPbij w' base' hwsurj')
  let S : Slot ≃ Slot := Function.Involutive.toPerm slide Triangle.slide_slide
  let G : (T i₀).Place ≃ (T' i₀).Place := ((E.symm.trans S).trans E').sumCongr (Equiv.refl _)
  have hG : ∀ s, G (inl (P s)) = inl (P' (slide s)) := fun s => by
    show inl (E' (S (E.symm (E s)))) = _
    rw [E.symm_apply_apply]
    rfl
  have hrimEq : ∀ s p p', IsOut s → (T i₀).edge (inl (P s)) = inr p →
      (T' i₀).edge (inl (P' (slide s))) = inr p' → p' = p := fun s p p' hs hp hp' => by
    refine hfill.isPiece.isRimList.injective_shadow hfill.isPiece.proper.radius_pos
      (show (((hole i₀ p').1 0, (hole i₀ p').1 1) : ℝ × ℝ) = ((hole i₀ p).1 0, (hole i₀ p).1 1) from
        ?_)
    rw [hfill.rim_eq_levelRun V (fun z => c.crossing ⟨i₀, z⟩) hf hmove.first.1 hmove.second.1
        hβ.symm hXY hp,
      hfill'.rim_eq_levelRun V' (fun z => c'.crossing ⟨i₀, z⟩) hf' hmove.first.2 hmove.second.2
        hβ' hXY' hp', Triangle.level_slide, hw, hw', hdir]
  have hback : ∀ {m : ℕ} {P : VirtualTangleDiagram m} {x y}, P.edge x = y → P.edge y = x :=
    fun {m P x y} e => by rw [← e, P.edge_edge]
  -- a strand without crossings
  have hchord : ∀ p q, (T i₀).edge (inr p) = inr q → (hole i₀ p).2 = false →
      (∀ s, (T' i₀).edge (inr p) ≠ inl (P' s)) → (T' i₀).edge (inr p) = inr q := by
    intro p q hpq hflag hne
    rcases hz : (T' i₀).edge (inr p) with ⟨z, a⟩ | q'
    · obtain ⟨s, hs⟩ := (hPbij w' base' hwsurj').2 (z, a)
      exact absurd (hz.trans (congrArg inl hs.symm)) (hne s)
    refine congrArg inr ?_
    have hrun : ∀ {L : Link} {T : VirtualTangleDiagram (k i₀)}
        {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
        {inner : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))} {q : Fin (k i₀)},
        L.IsFilling (.disc ctr r) (hole i₀) T point ends inner → T.edge (inr p) = inr q →
          L.RunsThrough (openRoundDisc ctr r) (hole i₀ p).1 (hole i₀ q).1 := by
      intro L T point ends inner q hfill hpq
      obtain ⟨i, s, δ, hδ, hs, ht, -, -, hins⟩ := hfill.isPiece.runsThrough (inr p) (by
        simp [setsOff, hflag])
      rw [show tangleArc T (inr p) = inr q by
        simp [tangleArc, ArcCode.crossingPointEquiv, hpq]] at ht
      replace hs : L.curve i s = (hole i₀ p).1 := hs
      replace ht : L.curve i (s + δ) = (hole i₀ q).1 := ht
      refine ⟨i, s, δ, hδ, hs, ht, ?_, ?_, fun u hu => (hins u hu).1⟩
      · rw [Link.shadow, hs]; exact hfill.isPiece.isRimList.notMem_openRoundDisc p
      · rw [Link.shadow, ht]; exact hfill.isPiece.isRimList.notMem_openRoundDisc q
    have hinj := hfill.isPiece.isRimList.injective_shadow hfill.isPiece.proper.radius_pos
    have hne' : (hole i₀ p).1 ≠ (hole i₀ q).1 := fun e =>
      (T i₀).edge_ne (inr p) (by rw [hpq, hinj (a₁ := p) (a₂ := q) (by simp only [e])])
    exact hinj (by
      simp only [(hruns _ _ hne' (hrun hfill hpq)).unique (hrun hfill' hz)])
  have hGedge : ∀ x, G ((T i₀).edge x) = (T' i₀).edge (G x) := by
    have hcorner : ∀ s, G ((T i₀).edge (inl (P s))) = (T' i₀).edge (G (inl (P s))) := fun s => by
      rw [hG]
      by_cases hs : IsOut s
      · obtain ⟨p, hp⟩ := hwrim s hs
        obtain ⟨p', hp'⟩ := hwrim' (slide s) (Triangle.isOut_slide.2 hs)
        rw [show (T i₀).edge (inl (P s)) = inr p from hp,
          show (T' i₀).edge (inl (P' (slide s))) = inr p' from hp', hrimEq s p p' hs hp hp']
        rfl
      · rw [show (T i₀).edge (inl (P s)) = inl (P (side s)) from hws s hs, hG,
          show (T' i₀).edge (inl (P' (slide s))) = inl (P' (side (slide s))) from
            hws' _ (mt Triangle.isOut_slide.1 hs), Triangle.slide_side s hs]
    rintro (⟨z, a⟩ | p)
    · obtain ⟨s, hs⟩ := (hPbij w base hwsurj).2 (z, a)
      rw [← hs]
      exact hcorner s
    rcases hz : (T i₀).edge (inr p) with ⟨z, a⟩ | q
    · obtain ⟨s, hs⟩ := (hPbij w base hwsurj).2 (z, a)
      have hps : (T i₀).edge (inl (P s)) = inr p := hback (hz.trans (congrArg inl hs.symm))
      rw [← hs]
      exact (hback ((hcorner s).symm.trans (congrArg G hps))).symm
    show inr q = (T' i₀).edge (inr p)
    have hnoslot : ∀ p q, (T i₀).edge (inr p) = inr q → ∀ s, (T' i₀).edge (inr p) ≠ inl (P' s) := by
      intro p q hpq s hs
      have e := hcorner (slide s)
      rw [hG, Triangle.slide_slide, hback hs] at e
      have := hback (G.injective (e.trans (show inr p = G (inr p) from rfl)))
      rw [hpq] at this
      exact inr_ne_inl this
    have hflags := hfill.isPiece.arc_flag (inr p)
    rw [show tangleArc (T i₀) (inr p) = inr q by
      simp [tangleArc, ArcCode.crossingPointEquiv, hz]] at hflags
    cases hfl : (hole i₀ p).2
    · exact (hchord p q hz hfl (hnoslot p q hz)).symm
    · have hfl' : (hole i₀ q).2 = false := by simpa [setsOff, hfl] using hflags
      exact (hback (hchord q p (hback hz) hfl' (hnoslot q p (hback hz)))).symm
  have hfree : (T i₀).numFreeCircles = 0 := Nat.eq_zero_of_not_pos fun hpos =>
    (hfill.isEmpty_freeCircles hesc).false ⟨0, hpos⟩
  have hfree' : (T' i₀).numFreeCircles = 0 := Nat.eq_zero_of_not_pos fun hpos =>
    (hfill'.isEmpty_freeCircles hesc').false ⟨0, hpos⟩
  let W : Fin 3 ≃ Fin (T i₀).numCrossings := Equiv.ofBijective w ⟨w.injective, hwsurj⟩
  let W' : Fin 3 ≃ Fin (T' i₀).numCrossings := Equiv.ofBijective w' ⟨w'.injective, hwsurj'⟩
  have hhold := fun i (hi : i ≠ i₀) x => h.crossing_eq h' hdisc hout he hi (hsame i hi) x
  refine ⟨w, w', G, W.symm.trans ((Equiv.swap 0 1).trans W'), hfree, hfree',
    ⟨⟨⟨hws, fun z => ?_⟩, ⟨hws', fun z => ?_⟩, hfree.trans hfree'.symm, hGedge, fun u => ?_, hG⟩,
      hmove.first, hmove.second, hmove.third, fun j => ?_⟩,
    hwrim, hwrim', hw, hw', hhold, ?_, ?_⟩
  · exact iff_of_false (fun ⟨i, _⟩ => i.elim0) fun hn =>
      hn (Finset.mem_map.2 ⟨_, Finset.mem_univ _, (hwsurj z).choose_spec⟩)
  · exact iff_of_false (fun ⟨i, _⟩ => i.elim0) fun hn =>
      hn (Finset.mem_map.2 ⟨_, Finset.mem_univ _, (hwsurj' z).choose_spec⟩)
  · rcases u with ⟨i, -⟩ | i
    exacts [i.elim0, rfl]
  · show W' (Equiv.swap 0 1 (W.symm (W j))) = _
    rw [W.symm_apply_apply]
    exact congrArg w' ((by decide : ∀ j, Equiv.swap (0 : Fin 3) 1 j = ![1, 0, 2] j) j)
  · -- the signs
    have hs : ∀ {L : Link} {D : LinkDiagram} (V : D.Drawing L) {T : VirtualTangleDiagram (k i₀)}
        {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
        {inner : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
        (f : Fin T.numCrossings → Fin D.numCrossings),
        L.IsFilling (.disc ctr r) (hole i₀) T point ends inner →
        (∀ z, V.crossingPoint (f z) = point z) → ∀ z, T.isPositive z = D.isPositive (f z) :=
      fun {L D} V {T point ends inner} f hfill hf z => by
        rw [hfill.isPositive_eq, hfill.ends_eq_slotEnd V (hf z)]
        rfl
    have hzz : ∀ z, (T' i₀).isPositive (W.symm.trans W' z) = (T i₀).isPositive z := fun z => by
      obtain ⟨j, rfl⟩ := W.surjective z
      rw [Equiv.trans_apply, W.symm_apply_apply, hs V' _ hfill' hf', hs V _ hfill hf]
      show D'.isPositive (c'.crossing ⟨i₀, w' j⟩) = D.isPositive (c.crossing ⟨i₀, w j⟩)
      rw [hw, hw', hsign]
    simp only [VirtualTangleDiagram.signSum, VirtualTangleDiagram.numPositive,
      VirtualTangleDiagram.numNegative]
    congr 2 <;> exact Finset.card_equiv (W.symm.trans W') fun z => by simp [← hzz z]
  intro φ hφ g hstat hφfree σ hσ₀ hσ B
  rintro (⟨x, a⟩ | q)
  · obtain ⟨⟨i, z⟩, rfl⟩ := c.crossing.surjective x
    obtain ⟨y, hy, hFy⟩ := hφ (c.crossing ⟨i, z⟩, a)
    show ArcCode.fillCircle c.pieces hT A B (c.mapSpot c' σ (c'.closedPoint (φ _))) =
      ArcCode.fillCircle c.pieces hT A B (c.spot (inl (inl (c.crossing ⟨i, z⟩, a))))
    rw [hy, Cut.spot_crossing]
    rcases eq_or_ne i i₀ with rfl | hi
    · obtain ⟨s, hs⟩ := (hPbij w base hwsurj).2 (z, a)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs
      have hFs := hmove.slide.map_corner s
      rw [show (cornerPlace
        (D := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
        ε v base s) = inl (c.crossing ⟨i, w s.1⟩, base s.1 + orientSlot ε s.2) from
        congrArg inl (Prod.ext (hw s.1).symm rfl)] at hFs
      obtain rfl : y = (c'.crossing ⟨i, w' (slide s).1⟩,
          base' (slide s).1 + orientSlot ε (slide s).2) :=
        (inl_injective (hFy.symm.trans hFs)).trans (Prod.ext (hw' _).symm rfl)
      show ArcCode.fillCircle c.pieces hT A B (c.mapSpot c' σ (c'.spot (inl (inl (_, _))))) = _
      rw [Cut.spot_crossing]
      congr 1
      refine congrArg (inl ∘ inl) (congrArg (Sigma.mk i) ?_)
      rw [hσ₀]
      show inl (G.symm (inl (P' (slide s)))) = inl (inl (P s))
      rw [← hG, G.symm_apply_apply]
    · obtain ⟨i', hi'⟩ : ∃ i', o i' = c.crossing ⟨i, z⟩ := by
        refine (hmove.slide.frame.exists_outer_iff _).2 fun hm => hi ?_
        obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hm
        exact (congrArg Sigma.fst (c.crossing.injective ((hw j).trans hj))).symm
      have hout' := hmove.slide.map_outer (inl (i', a))
      rw [show
        ((VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram).outerPlace o
        (inl (i', a)) = inl (c.crossing ⟨i, z⟩, a) from congrArg inl (Prod.ext hi' rfl)] at hout'
      obtain rfl : y = (c'.crossing ⟨i, finCongr (congrArg
          (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i hi)) z⟩, a) :=
        (inl_injective (hFy.symm.trans hout')).trans (Prod.ext
          ((hoρ i').symm.trans ((congrArg ρ hi').trans (hhold i hi z))) rfl)
      show ArcCode.fillCircle c.pieces hT A B (c.mapSpot c' σ (c'.spot (inl (inl (_, _))))) = _
      rw [Cut.spot_crossing]
      congr 1
      refine congrArg (inl ∘ inl) (congrArg (Sigma.mk i) ?_)
      rw [hσ i hi]
      exact VirtualTangleDiagram.castSpot_slot (hsame i hi) z a
  obtain ⟨q', hq', hgq⟩ := hφfree q
  rw [hq']
  refine h.fillCircle_freeCircle h' hdisc hout he hT hbig hesc' hsame (fun y hy => ?_) hstat q
    (φ := inr q') (p := ((V'.freeCircle q').1, 0)) rfl hgq
    (fun y e => absurd e inr_ne_inl) hσ ?_ ?_ B
  · obtain ⟨x, rfl⟩ := ρ.surjective y
    refine ⟨x, fun hx => hy ?_, rfl⟩
    obtain ⟨j, rfl⟩ := (hin x).1 hx
    rw [show ρ (v j) = _ from hmove.map_corner j]
    exact (hin' _).2 ⟨_, rfl⟩
  · intro p
    rw [hσ₀]
    rfl
  · exact fun y _ _ e _ => absurd e inr_ne_inl

end LinkDiagram.Drawing.IsCutBy

end Canon

end
