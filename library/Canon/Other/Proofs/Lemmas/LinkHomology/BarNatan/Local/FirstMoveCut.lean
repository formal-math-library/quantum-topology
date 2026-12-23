import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveSigns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindow
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReidemeisterOne

/-!
# A first move drawn over the disc of two cuts

Two drawn diagrams that differ by a first move drawn over the disc, and are cut by one piece
outside it, have over the disc a crossingless tangle and a kink. The formal map of the move is up
to homotopy and sign the map of the cuts by an equivalence there, whose degree is the difference
of the sums of the signs.

## Main results

* `LinkDiagram.Drawing.IsCutBy.exists_map_firstMove`.
-/

noncomputable section

open Set Function Sum

namespace Canon.LinkDiagram.Drawing.IsCutBy

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram LinkHomology

/-- The arcs at two ends are one component only if the ends are one or joined. -/
private theorem eq_or_eq_arc_of_endComponent_eq {n : ℕ} {S : BarNatan.Smoothing n} {o o' : Fin n}
    (h : (Smoothing.endComponent o : S.Component) = Smoothing.endComponent o') :
    o' = o ∨ o' = S.arc o := by
  let f : S.Component → Option (Sym2 (Fin n)) :=
    Quot.lift (Sum.elim (fun _ => none) fun o => some s(o, S.arc o)) fun x y ⟨u, hx, hy⟩ => by
      subst hx hy
      simp [S.arc_arc, Sym2.eq_swap]
  have h' : s(o, S.arc o) = s(o', S.arc o') := Option.some.inj (congrArg f h)
  rcases Sym2.eq_iff.1 h' with ⟨e, -⟩ | ⟨-, e⟩
  exacts [.inl e.symm, .inr e.symm]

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

/-- **A first move through cuts that go by places.** The formal map of a first move drawn over the
disc is up to homotopy and sign the map of the cuts by an equivalence over the disc, between a
piece without crossings or circles and the kink, of the degree by which their signs differ. -/
theorem exists_map_firstMove (h : V.IsCutBy R hole circle point ends inner c)
    (h' : V'.IsCutBy R hole circle point' ends' inner' c') {i₀ : Fin d} {ctr : ℝ × ℝ} {r : ℝ}
    (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
    (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
    (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    {M : ReidemeisterOneData D D'} {U : Set (ℝ × ℝ)} (hU : U ⊆ openRoundDisc ctr r)
    (hm : (ReidemeisterMove.one M).IsDrawnOver V V' U)
    (hV : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r → V.crossingPoint x ∈ U)
    (hV' : ∀ x, V'.crossingPoint x ∈ openRoundDisc ctr r → V'.crossingPoint x ∈ U)
    (hnew : ∀ x, V'.crossingPoint x.1 ∈ U → V'.EdgeInside x (openRoundDisc ctr r) →
      x ∈ (ReidemeisterMove.one M).newSides ∨ D'.edge x ∈ (ReidemeisterMove.one M).newSides)
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc ctr r)
    (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc ctr r)
    (hruns : ∀ x y, x ≠ y → L.RunsThrough (openRoundDisc ctr r) x y →
      L'.RunsThrough (openRoundDisc ctr r) x y)
    {g : Fin L.numComponents → Fin L'.numComponents}
    (hstat : ∀ i z, (z 0, z 1) ∉ U → (z ∈ range (L'.curve (g i)) ↔ z ∈ range (L.curve i)))
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : (ReidemeisterMove.one M).IsFormalMoveMap ℤ hD hD' φ) :
    IsDegreeGenerator 0 (𝟙 ((T i₀).bracket ℤ (hT i₀))) ∧
    ∃ E : HomotopyEquiv ((T i₀).bracket ℤ (hT i₀)) ((T' i₀).bracket ℤ (hT' i₀)),
      IsHomogeneousMap ((T i₀).signSum - (T' i₀).signSum) E.hom ∧
      IsHomogeneousMap ((T' i₀).signSum - (T i₀).signSum) E.inv ∧
      (Nonempty (Homotopy φ (c.map c' hD hD' (slotFamily i₀ E.hom))) ∨
        Nonempty (Homotopy φ (-c.map c' hD hD' (slotFamily i₀ E.hom)))) := by
  classical
  obtain ⟨⟨hkeep, -, hin', hfree, -⟩, -, hsides, -⟩ := hm
  have hfill := h.isFilling_disc hdisc
  have hfill' := h'.isFilling_disc hdisc
  -- the crossings over the disc
  have hempty : IsEmpty (Fin (T i₀).numCrossings) := ⟨fun x =>
    (hkeep _ (Finset.notMem_empty _)).2.1 (subset_closure (hV _ (h.crossingPoint_disc hdisc x)))⟩
  have hmem : V'.crossingPoint M.crossing ∈ openRoundDisc ctr r :=
    hU (hin' _ (Finset.mem_singleton_self _))
  obtain ⟨z, hz⟩ := h'.exists_crossing_disc hdisc hout hmem
  have hnewc : ∀ y, y ≠ M.crossing → ∃ x, M.old x = y := fun y hy =>
    (M.isErasure.2.1 y).2 (by
      rw [Finset.mem_singleton]
      exact hy)
  have huniv : ∀ w : Fin (T' i₀).numCrossings, w = z := fun w => by
    by_contra hw
    obtain ⟨x, hx⟩ := hnewc (c'.crossing ⟨i₀, w⟩) fun e =>
      hw (eq_of_heq (Sigma.mk.inj (c'.crossing.injective (e.trans hz.symm))).2)
    exact (hkeep x (Finset.notMem_empty _)).2.1 (subset_closure
      ((hkeep x (Finset.notMem_empty _)).2.2 ▸ hx ▸ hV' _ (h'.crossingPoint_disc hdisc w)))
  -- the kink
  let f := fun w => c'.crossing ⟨i₀, w⟩
  have hside : V'.EdgeInside (M.crossing, M.s) U := hsides _ List.mem_cons_self
  have hk : (T' i₀).IsKink z M.s :=
    hfill'.edge_eq_of_edgeInside V' f (h'.crossingPoint_cut i₀) (x := z) (y := z)
      (by rw [show f z = M.crossing from hz]; exact M.isKink) hU
      (by rw [show f z = M.crossing from hz]; exact hside)
  have hinside : ∀ x, V'.crossingPoint x.1 ∈ openRoundDisc ctr r →
      V'.EdgeInside x (openRoundDisc ctr r) → V'.EdgeInside x U ∧
        (x = (M.crossing, M.s) ∨ x = (M.crossing, M.s + 1)) := fun x hx hin => by
    rcases hnew x (hV' _ hx) hin with hs | hs <;>
      simp only [ReidemeisterMove.newSides, List.mem_singleton] at hs
    · exact ⟨hs ▸ hside, .inl hs⟩
    · refine ⟨fun p hp => hside p (hs ▸ V'.liesOn_edge hp), .inr ?_⟩
      rw [← D'.edge_edge x, hs]
      exact M.isKink
  -- erasing the kink
  let e : Fin (T i₀).numCrossings → Fin (T' i₀).numCrossings := fun x => isEmptyElim x
  have he : (T' i₀).IsErasure {z} (T i₀).toUnorientedVirtualTangleDiagram e := by
    rw [show ({z} : Finset (Fin (T' i₀).numCrossings)) = Finset.univ from
      Finset.ext fun w => by simp [huniv w]]
    exact hfill.isErasure_of_runsThrough hfill' hesc hesc' hruns e
  have hsign : ∀ x, (T i₀).isPositive x = (T' i₀).isPositive (e x) := fun x => isEmptyElim x
  have hfree₀ : (T i₀).numFreeCircles = 0 := Nat.eq_zero_of_not_pos fun hpos =>
    (hfill.isEmpty_freeCircles hesc).false ⟨0, hpos⟩
  have hfree₁ := hfill'.isEmpty_freeCircles hesc'
  have hS₀ : IsEmpty (stateSmoothing (hT i₀) (∅ : Finset (Fin (T i₀).numCrossings))).Circle :=
    isEmpty_circle_of_isEmpty (hT i₀) hfree₀ _
  set σ : Finset (Fin (T' i₀).numCrossings) :=
    if (M.s : ℕ) % 2 = 1 then {z} else ∅ with hσ'
  have hsub : σ ⊆ {z} := by rw [hσ']; split_ifs <;> simp
  have hσ : z ∈ σ ↔ (M.s : ℕ) % 2 = 1 := by rw [hσ']; split_ifs with hs <;> simp [hs]
  have hmatch := (VirtualTangleDiagram.loopState_circles (hT' i₀) (hT i₀) hk he hsub hσ).2
  -- slots off the loop lead to the rim
  have hrim : ∀ j, j ≠ M.s → j ≠ M.s + 1 → ∃ o, (T' i₀).edge (inl (z, j)) = inr o := by
    intro j h₁ h₂
    by_cases hin : V'.EdgeInside (f z, j) (openRoundDisc ctr r)
    · rcases (hinside (f z, j) (h'.crossingPoint_disc hdisc z) hin).2 with e | e
      exacts [absurd (congrArg Prod.snd e) h₁, absurd (congrArg Prod.snd e) h₂]
    · simp only [LinkDiagram.Drawing.EdgeInside, not_forall] at hin
      obtain ⟨p, hp, hp'⟩ := hin
      obtain ⟨o, ho, -⟩ := hfill'.exists_rim_of_liesOn V' f (h'.crossingPoint_cut i₀) hp hp'
      exact ⟨o, ho⟩
  obtain ⟨o₀, -⟩ := hrim (M.s + 2) ((by decide : ∀ s : Fin 4, s + 2 ≠ s) M.s)
    ((by decide : ∀ s : Fin 4, s + 2 ≠ s + 1) M.s)
  -- each slot over the disc is read at the rim
  let endOf : Fin (T' i₀).numCrossings × Fin 4 → Fin (k i₀) := fun y =>
    Sum.elim (fun _ => o₀) id ((T' i₀).edge (inl y))
  let π₀ : (c'.pieces i₀).Spot → (c.pieces i₀).Spot :=
    Sum.elim (fun y => inl (inr (Sum.elim endOf id y))) fun q => hfree₁.elim q
  let π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot := fun i =>
    if hi : i = i₀ then cast (by rw [hi]) π₀ else VirtualTangleDiagram.castSpot (hsame i hi)
  have hπ₀ : π i₀ = π₀ := dif_pos rfl
  have hπsame : ∀ i (hi : i ≠ i₀), π i = VirtualTangleDiagram.castSpot (hsame i hi) :=
    fun i hi => dif_neg hi
  have hπ : ∀ q o, stateComponent (hT' i₀) σ q = Smoothing.endComponent o →
      stateComponent (hT i₀) ∅ (π i₀ q) = Smoothing.endComponent o := by
    intro q o hq
    obtain ⟨K, hK⟩ := IsKink.exists_smallCircle hk (hT' i₀) hσ
    obtain ⟨o₁, h₁, hπq⟩ : ∃ o₁, stateComponent (hT' i₀) σ q = Smoothing.endComponent o₁ ∧
        π₀ q = inl (inr o₁) := by
      rcases q with (⟨w, j⟩ | o₁) | g'
      · have hw := huniv w
        subst w
        have hloop : ∀ i, i = M.s ∨ i = M.s + 1 →
            stateComponent (hT' i₀) σ (inl (inl (z, i))) = Smoothing.circleComponent K := by
          rintro i (rfl | rfl)
          · exact hK
          · rw [← hK]
            exact (stateComponent_eq_of_stateSetoid (hT' i₀) σ
              (.rel _ _ (.inl (hk : (T' i₀).edge (inl (z, M.s)) = _)))).symm
        by_cases hj : j = M.s ∨ j = M.s + 1
        · exact absurd ((hloop j hj).symm.trans hq) (Smoothing.circleComponent_ne_endComponent _ o)
        obtain ⟨o₁, ho⟩ := hrim j (fun e => hj (.inl e)) fun e => hj (.inr e)
        exact ⟨o₁, stateComponent_of_rim _ _ (.rel _ _ (.inl ho)), by
          show inl (inr (Sum.elim (fun _ => o₀) id ((T' i₀).edge (inl (z, j))))) = _
          rw [ho]
          rfl⟩
      · exact ⟨o₁, stateComponent_of_rim _ _ (.refl _), rfl⟩
      · exact hfree₁.elim g'
    rw [hπ₀, hπq, stateComponent_of_rim _ _ (.refl _)]
    rcases eq_or_eq_arc_of_endComponent_eq (h₁.symm.trans hq) with rfl | rfl
    · rfl
    · rw [Cobordism.arc_eq_of_matching hmatch]
      exact (Smoothing.endComponent_arc (S := stateSmoothing (hT i₀) ∅) o₁).symm
  -- old points follow
  have he' : ∀ x, V.crossingPoint x ∉ openRoundDisc ctr r →
      V'.crossingPoint (M.old x) = V.crossingPoint x :=
    fun x _ => (hkeep x (Finset.notMem_empty _)).2.2
  have hcirc : ∀ q, ∃ p, V'.LiesOn (kinkPoint M.crossing M.s q) p ∧ p.1 = g (V.freeCircle q).1 ∧
      ∀ y, kinkPoint (D := D.toUnorientedDiagram) M.crossing M.s q = inl y →
        V'.crossingPoint y.1 ∈ openRoundDisc ctr r →
          L'.shadow p.1 p.2 ∉ openRoundDisc ctr r := fun q => by
    obtain ⟨p, p', hp, hp', hpU, hcurve⟩ := hfree q
    replace hp' : V'.LiesOn (kinkPoint M.crossing M.s q) p' := hp'
    have hm : p'.1 = g (V.freeCircle q).1 := by
      obtain ⟨u, hu⟩ := (hstat (V.freeCircle q).1 (L.curve p.1 p.2) hpU).2
        ⟨p.2, by rw [show p.1 = (V.freeCircle q).1 from hp]⟩
      exact (L'.eq_imp _ _ _ _ (hu.trans hcurve)).1.symm
    by_cases hall : ∃ p'', V'.LiesOn (kinkPoint M.crossing M.s q) p'' ∧
        L'.shadow p''.1 p''.2 ∉ openRoundDisc ctr r
    · obtain ⟨p'', hp'', hout''⟩ := hall
      refine ⟨p'', hp'', Eq.trans ?_ hm, fun _ _ _ => hout''⟩
      revert hp' hp''
      rcases kinkPoint (D := D.toUnorientedDiagram) M.crossing M.s q with x | x <;>
        intro hp' hp''
      exacts [hp''.1.trans hp'.1.symm, Eq.trans hp'' (Eq.symm hp')]
    refine ⟨p', hp', hm, fun y hy hyd => absurd ?_ hpU⟩
    rw [show L.shadow p.1 p.2 = L'.shadow p'.1 p'.2 from
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w 0, w 1)) hcurve]
    exact (hinside y hyd fun p'' hp'' => by_contra fun hn => hall ⟨p'', hy ▸ hp'', hn⟩).1 p'
      (hy ▸ hp')
  have hfollow : ∀ B, c.FollowsPoints c' hT B π M.curlPoint := fun B =>
    h.followsPoints h' hdisc hout he' hT hbig hesc' hempty hsame
      (fun y hy => hnewc y fun e => hy (e ▸ hmem))
      (g := g) (fun i w hw hw' => (hstat i w fun hwU => hw (hU hwU)).1 hw') hcirc hπsame
      (fun o => by rw [hπ₀]; rfl) (fun w o ho => by
        rw [hπ₀]
        show inl (inr (Sum.elim (fun _ => o₀) id ((T' i₀).edge (inl w)))) = _
        rw [ho]
        rfl) B
  refine ⟨(T i₀).isDegreeGenerator_id (hT i₀) hfree₀, ?_⟩
  obtain ⟨E, hE₁, hE₂, hmap⟩ := c.exists_homotopic_map_kink c' hD hD' hsame M hk he
    (fun i hi x => h.crossing_eq h' hdisc hout he' hi (hsame i hi) x) hz hπsame hfollow hσ' hπ
    hsign hφ
  have hsum : (T i₀).signSum - (T' i₀).signSum =
      if (M.s : ℕ) % 2 = 1 then (1 : ℤ) else -1 := by
    simp only [VirtualTangleDiagram.signSum, VirtualTangleDiagram.numPositive,
      VirtualTangleDiagram.numNegative]
    rw [show (Finset.univ : Finset (Fin (T' i₀).numCrossings)) = {z} from
      Finset.ext fun w => by simp [huniv w]]
    rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs <;>
      simp [Finset.filter_singleton, Finset.eq_empty_of_isEmpty,
        VirtualTangleDiagram.isPositive_of_isKink hk, hs]
  refine ⟨E, hsum ▸ hE₁, ?_, hmap⟩
  have hneg : (T' i₀).signSum - (T i₀).signSum =
      if (M.s : ℕ) % 2 = 1 then (-1 : ℤ) else 1 := by
    rw [← neg_sub, hsum]
    split_ifs <;> rfl
  exact hneg ▸ hE₂

end Canon.LinkDiagram.Drawing.IsCutBy

end
