import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindow
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReidemeisterTwo

/-!
# A second move drawn over the disc of two cuts

Two drawn diagrams that differ by a second move drawn over the disc, and are cut by one piece
outside it, have over the disc a crossingless tangle and a bigon, and the formal map of the move is
up to sign the map of the cuts by an equivalence of degree zero there.

## Main results

* `LinkDiagram.Drawing.IsCutBy.exists_map_secondMove`.
-/

noncomputable section

open Set Function Sum

namespace Canon.LinkDiagram.Drawing.IsCutBy

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram LinkHomology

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

/-- **A second move through cuts that go by places.** The formal map of a second move drawn over
the disc is up to sign the map of the cuts by an equivalence of degree zero over the disc, between
a piece without crossings or circles and the bigon. -/
theorem exists_map_secondMove (h : V.IsCutBy R hole circle point ends inner c)
    (h' : V'.IsCutBy R hole circle point' ends' inner' c') {i₀ : Fin d} {ctr : ℝ × ℝ} {r : ℝ}
    (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
    (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
    (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    {M : ReidemeisterTwoData D D'} {U : Set (ℝ × ℝ)} (hU : U ⊆ openRoundDisc ctr r)
    (hm : (ReidemeisterMove.two M).IsDrawnOver V V' U)
    (hV : ∀ x, V.crossingPoint x ∈ openRoundDisc ctr r → V.crossingPoint x ∈ U)
    (hV' : ∀ x, V'.crossingPoint x ∈ openRoundDisc ctr r → V'.crossingPoint x ∈ U)
    (hnew : ∀ x, V'.crossingPoint x.1 ∈ U → V'.EdgeInside x (openRoundDisc ctr r) →
      x ∈ (ReidemeisterMove.two M).newSides ∨ D'.edge x ∈ (ReidemeisterMove.two M).newSides)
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
    (hφ : (ReidemeisterMove.two M).IsFormalMoveMap ℤ hD hD' φ) :
    (T i₀).signSum = (T' i₀).signSum ∧ IsDegreeGenerator 0 (𝟙 ((T i₀).bracket ℤ (hT i₀))) ∧
    ∃ E : HomotopyEquiv ((T i₀).bracket ℤ (hT i₀)) ((T' i₀).bracket ℤ (hT' i₀)),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      (c.map c' hD hD' (slotFamily i₀ E.hom) = φ ∨
        c.map c' hD hD' (slotFamily i₀ E.hom) = -φ) := by
  classical
  obtain ⟨⟨hkeep, -, hin', hfree, -⟩, -, hsides, -⟩ := hm
  have hfill := h.isFilling_disc hdisc
  have hfill' := h'.isFilling_disc hdisc
  -- the crossings over the disc
  have hempty : IsEmpty (Fin (T i₀).numCrossings) := ⟨fun x =>
    (hkeep _ (Finset.notMem_empty _)).2.1 (subset_closure (hV _ (h.crossingPoint_disc hdisc x)))⟩
  obtain ⟨a, ha⟩ := h'.exists_crossing_disc hdisc hout (y := M.crossingA)
    (hU (hin' _ (Finset.mem_insert_self _ _)))
  obtain ⟨b, hb⟩ := h'.exists_crossing_disc hdisc hout (y := M.crossingB)
    (hU (hin' _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hkept : ∀ x, V'.crossingPoint (M.old x) ∉ U := fun x hx =>
    (hkeep x (Finset.notMem_empty _)).2.1 (subset_closure
      ((hkeep x (Finset.notMem_empty _)).2.2 ▸ hx))
  have hnewc : ∀ y, y ≠ M.crossingA → y ≠ M.crossingB → ∃ x, M.old x = y := fun y hA hB =>
    (M.isErasure.2.1 y).2 (by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hA, hB⟩)
  have huniv : ∀ z : Fin (T' i₀).numCrossings, z = a ∨ z = b := fun z => by
    by_contra hz
    rw [not_or] at hz
    have hne : ∀ w, z ≠ w → c'.crossing ⟨i₀, z⟩ ≠ c'.crossing ⟨i₀, w⟩ := fun w hw e =>
      hw (eq_of_heq (Sigma.mk.inj (c'.crossing.injective e)).2)
    obtain ⟨x, hx⟩ := hnewc _ (ha ▸ hne a hz.1) (hb ▸ hne b hz.2)
    exact hkept x (hx ▸ hV' _ (h'.crossingPoint_disc hdisc z))
  have hAB : M.crossingA ≠ M.crossingB := M.isBigon.1
  have hab : a ≠ b := fun e => hAB (ha.symm.trans ((congrArg (fun z => c'.crossing ⟨i₀, z⟩) e).trans
    hb))
  -- the bigon
  let f := fun z => c'.crossing ⟨i₀, z⟩
  have hside : ∀ x ∈ (ReidemeisterMove.two M).newSides, V'.EdgeInside x U := hsides
  have hA₁ : D'.edge (M.crossingA, M.s) = (M.crossingB, M.t) := by
    simpa [ReidemeisterTwoData.crossingA, ReidemeisterTwoData.crossingB] using M.isBigon.2.1
  have hA₂ : D'.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) := by
    simpa [ReidemeisterTwoData.crossingA, ReidemeisterTwoData.crossingB] using M.isBigon.2.2.1
  have hk : (T' i₀).IsBigon a b M.s M.t := by
    refine ⟨hab, ?_, ?_, M.isBigon.2.2.2⟩
    · refine hfill'.edge_eq_of_edgeInside V' f (h'.crossingPoint_cut i₀) ?_ hU
        (hside (f a, M.s) (by simp [f, ha, ReidemeisterMove.newSides]))
      show D'.edge (c'.crossing ⟨i₀, a⟩, M.s) = (c'.crossing ⟨i₀, b⟩, M.t)
      rw [ha, hb]; exact hA₁
    · refine hfill'.edge_eq_of_edgeInside V' f (h'.crossingPoint_cut i₀) ?_ hU
        (hside (f a, M.s + 3) (by simp [f, ha, ReidemeisterMove.newSides]))
      show D'.edge (c'.crossing ⟨i₀, a⟩, M.s + 3) = (c'.crossing ⟨i₀, b⟩, M.t + 1)
      rw [ha, hb]; exact hA₂
  -- a slot whose edge stays over the disc is a side
  have hinside : ∀ x, V'.crossingPoint x.1 ∈ openRoundDisc ctr r →
      V'.EdgeInside x (openRoundDisc ctr r) → V'.EdgeInside x U ∧
        (x = (M.crossingA, M.s) ∨ x = (M.crossingA, M.s + 3) ∨ x = (M.crossingB, M.t) ∨
          x = (M.crossingB, M.t + 1)) := fun x hx hin => by
    rcases hnew x (hV' _ hx) hin with hs | hs
    · refine ⟨hside x hs, ?_⟩
      simp only [ReidemeisterMove.newSides, List.mem_cons, List.not_mem_nil, or_false] at hs
      exact hs.imp_right .inl
    · refine ⟨fun p hp => hside _ hs p (V'.liesOn_edge hp), .inr (.inr ?_)⟩
      simp only [ReidemeisterMove.newSides, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with e | e
      · exact .inl (by rw [← D'.edge_edge x, e, hA₁])
      · exact .inr (by rw [← D'.edge_edge x, e, hA₂])
  have hrim : ∀ x, x ≠ (a, M.s) → x ≠ (a, M.s + 3) → x ≠ (b, M.t) → x ≠ (b, M.t + 1) →
      ∃ o, (T' i₀).edge (inl x) = inr o := by
    rintro ⟨z, j⟩ h₁ h₂ h₃ h₄
    by_cases hin : V'.EdgeInside (f z, j) (openRoundDisc ctr r)
    · exfalso
      have hinj : ∀ w i, (f z, j) = (c'.crossing ⟨i₀, w⟩, i) → (z, j) = (w, i) := fun w i e =>
        Prod.ext (eq_of_heq (Sigma.mk.inj (c'.crossing.injective (congrArg Prod.fst e))).2)
          (congrArg Prod.snd e :)
      rcases (hinside (f z, j) (h'.crossingPoint_disc hdisc z) hin).2 with e | e | e | e
      exacts [h₁ (hinj a _ (e.trans (Prod.ext ha.symm rfl))),
        h₂ (hinj a _ (e.trans (Prod.ext ha.symm rfl))),
        h₃ (hinj b _ (e.trans (Prod.ext hb.symm rfl))),
        h₄ (hinj b _ (e.trans (Prod.ext hb.symm rfl)))]
    · simp only [LinkDiagram.Drawing.EdgeInside, not_forall] at hin
      obtain ⟨p, hp, hp'⟩ := hin
      obtain ⟨o, ho, -⟩ := hfill'.exists_rim_of_liesOn V' f (h'.crossingPoint_cut i₀) hp hp'
      exact ⟨o, ho⟩
  -- erasing the bigon
  let e : Fin (T i₀).numCrossings → Fin (T' i₀).numCrossings := fun x => isEmptyElim x
  have he : (T' i₀).IsErasure {a, b} (T i₀).toUnorientedVirtualTangleDiagram e := by
    rw [show ({a, b} : Finset (Fin (T' i₀).numCrossings)) = Finset.univ from
      Finset.ext fun z => by simp [huniv z]]
    exact hfill.isErasure_of_runsThrough hfill' hesc hesc' hruns e
  have hsign : ∀ x, (T i₀).isPositive x = (T' i₀).isPositive (e x) := fun x => isEmptyElim x
  have hfree₀ : (T i₀).numFreeCircles = 0 := Nat.eq_zero_of_not_pos fun hpos =>
    (hfill.isEmpty_freeCircles hesc).false ⟨0, hpos⟩
  have hfree₁ : (T' i₀).numFreeCircles = 0 := Nat.eq_zero_of_not_pos fun hpos =>
    (hfill'.isEmpty_freeCircles hesc').false ⟨0, hpos⟩
  have hS₀ : IsEmpty (stateSmoothing (hT i₀) (∅ : Finset (Fin (T i₀).numCrossings))).Circle :=
    isEmpty_circle_of_isEmpty (hT i₀) hfree₀ _
  have hS₂ : IsEmpty (stateSmoothing (hT' i₀) (insert b {a})).Circle :=
    hk.isEmpty_circle_insert M.s_even (hT' i₀) hfree₁ hrim
  have hS₁ : IsEmpty (stateSmoothing (hT' i₀) {b}).Circle :=
    VirtualTangleDiagram.isEmpty_straightCircle (hT' i₀) (hT i₀) hk M.s_even he
  have hmatch := VirtualTangleDiagram.straight_matching_eq (hT' i₀) (hT i₀) hk M.s_even he
  -- each slot over the disc is read at the rim
  have hend : ∀ z, ∃ o, (∀ o', (T' i₀).edge (inl z) = inr o' → o = o') ∧
      stateComponent (hT' i₀) {b} (inl (inl z)) = Smoothing.endComponent o := fun z => by
    by_cases hedge : ∃ o, (T' i₀).edge (inl z) = inr o
    · obtain ⟨o, ho⟩ := hedge
      exact ⟨o, fun o' ho' => inr_injective (ho.symm.trans ho'),
        stateComponent_of_rim _ _ (ho ▸ .rel _ _ (.inl rfl))⟩
    · by_cases hr : ∃ o, (T' i₀).stateSetoid {b} (inl z) (inr o)
      · obtain ⟨o, ho⟩ := hr
        exact ⟨o, fun o' ho' => absurd ⟨o', ho'⟩ hedge, stateComponent_of_rim _ _ ho⟩
      · exact hS₁.elim (inl ⟨_, mem_circleSet_iff.2 ⟨_, rfl, not_exists.1 hr⟩⟩)
  choose endOf hendOf hendComp using hend
  let π₀ : (c'.pieces i₀).Spot → (c.pieces i₀).Spot :=
    Sum.elim (fun y => inl (inr (Sum.elim endOf id y))) fun q => (Fin.cast hfree₁ q).elim0
  let π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot := fun i =>
    if hi : i = i₀ then cast (by rw [hi]) π₀ else VirtualTangleDiagram.castSpot (hsame i hi)
  have hπ₀ : π i₀ = π₀ := dif_pos rfl
  have hπsame : ∀ i (hi : i ≠ i₀), π i = VirtualTangleDiagram.castSpot (hsame i hi) :=
    fun i hi => dif_neg hi
  have hπ : ∀ q o, stateComponent (hT' i₀) {b} q = Smoothing.endComponent o →
      stateComponent (hT i₀) ∅ (π i₀ q) = Smoothing.endComponent o := by
    intro q o hq
    rcases q with y | q
    swap
    · exact (Fin.cast hfree₁ q).elim0
    have hy : stateComponent (hT' i₀) {b} (inl y) =
        Smoothing.endComponent (Sum.elim endOf id y) := by
      rcases y with z | o'
      · exact hendComp z
      · exact stateComponent_of_rim _ _ (.refl _)
    rw [hπ₀, show π₀ (inl y) = inl (inr (Sum.elim endOf id y)) from rfl,
      stateComponent_of_rim (hT i₀) ∅ (.refl _)]
    exact congrArg (Smoothing.Component.map (Equiv.equivOfIsEmpty _ _) hmatch.symm)
      (hy.symm.trans hq)
  -- old points follow
  have he' : ∀ x, V.crossingPoint x ∉ openRoundDisc ctr r →
      V'.crossingPoint (M.old x) = V.crossingPoint x :=
    fun x _ => (hkeep x (Finset.notMem_empty _)).2.2
  have hsurj : ∀ y, V'.crossingPoint y ∉ openRoundDisc ctr r → ∃ x, M.old x = y := fun y hy =>
    hnewc y (fun e => hy (hU (hin' _ (e ▸ Finset.mem_insert_self _ _))))
      fun e => hy (hU (hin' _ (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hcirc : ∀ q, ∃ p, V'.LiesOn (M.freeCircle q) p ∧ p.1 = g (V.freeCircle q).1 ∧
      ∀ y, M.freeCircle q = inl y → V'.crossingPoint y.1 ∈ openRoundDisc ctr r →
        L'.shadow p.1 p.2 ∉ openRoundDisc ctr r := fun q => by
    obtain ⟨p, p', hp, hp', hpU, hcurve⟩ := hfree q
    have hm : p'.1 = g (V.freeCircle q).1 := by
      obtain ⟨u, hu⟩ := (hstat (V.freeCircle q).1 (L.curve p.1 p.2) hpU).2
        ⟨p.2, by rw [show p.1 = (V.freeCircle q).1 from hp]⟩
      exact (L'.eq_imp _ _ _ _ (hu.trans hcurve)).1.symm
    by_cases hall : ∃ p'', V'.LiesOn (M.freeCircle q) p'' ∧
        L'.shadow p''.1 p''.2 ∉ openRoundDisc ctr r
    · obtain ⟨p'', hp'', hout''⟩ := hall
      refine ⟨p'', hp'', Eq.trans ?_ hm, fun _ _ _ => hout''⟩
      revert hp' hp''
      rcases M.freeCircle q with x | x <;> intro hp' hp''
      exacts [hp''.1.trans hp'.1.symm, Eq.trans hp'' (Eq.symm hp')]
    refine ⟨p', hp', hm, fun y hy hyd => absurd ?_ hpU⟩
    rw [show L.shadow p.1 p.2 = L'.shadow p'.1 p'.2 from
      congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, z 1)) hcurve]
    exact (hinside y hyd fun p'' hp'' => by_contra fun hn => hall ⟨p'', hy ▸ hp'', hn⟩).1 p'
      (hy ▸ hp')
  have hfollow := fun B => h.followsPoints h' hdisc hout he' hT hbig hesc' hempty hsame hsurj
    (g := g) (fun i z hz hz' => (hstat i z fun hzU => hz (hU hzU)).1 hz') hcirc hπsame
    (fun o => by rw [hπ₀]; rfl) (fun z o hzo => by
      rw [hπ₀]
      show (inl (inr (endOf z)) : (c.pieces i₀).Spot) = inl (inr o)
      rw [hendOf z o hzo]) B
  refine ⟨?_, (T i₀).isDegreeGenerator_id (hT i₀) hfree₀, ?_⟩
  · rw [show (T i₀).signSum = 0 by simp [VirtualTangleDiagram.signSum,
      VirtualTangleDiagram.numPositive, VirtualTangleDiagram.numNegative,
      Finset.eq_empty_of_isEmpty]]
    simp only [VirtualTangleDiagram.signSum, VirtualTangleDiagram.numPositive,
      VirtualTangleDiagram.numNegative]
    rw [show (Finset.univ : Finset (Fin (T' i₀).numCrossings)) = {a, b} from
      Finset.ext fun z => by simp [huniv z]]
    cases hpos : (T' i₀).isPositive a <;>
      simp [Finset.filter_insert, Finset.filter_singleton,
        VirtualTangleDiagram.isPositive_of_isBigon hk, hpos]
  exact c.exists_map_eq_or_eq_neg_bigon c' hD hD' hsame M hk M.s_even he
    (fun i hi x => h.crossing_eq h' hdisc hout he' hi (hsame i hi) x) ha hb hπsame hπ hfollow hφ
    rfl hsign

end Canon.LinkDiagram.Drawing.IsCutBy

end
