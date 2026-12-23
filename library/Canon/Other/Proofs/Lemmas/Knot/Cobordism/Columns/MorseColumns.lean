import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.HandleColumns

/-!
# The windows of births, deaths and saddles

A little larger than the disc of a birth, a death or a saddle there is a column outside which the
slices rest and which is a Morse window, its critical point an extremum of the time for a birth
or a death and none for a saddle.

## Main results

* `LinkCobordism.IsCirclePiece.exists_morseColumn`;
* `LinkCobordism.IsSaddlePiece.exists_morseColumn`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {c : ℝ × ℝ} {r₀ r : ℝ}
  {D : LinkDiagram}

/-- A disc lies in the larger open disc. -/
private theorem roundDisc_subset_openRoundDisc (c : ℝ × ℝ) (h₀ : 0 ≤ r₀) (h : r₀ < r) :
    roundDisc c r₀ ⊆ openRoundDisc c r :=
  fun _ hx => lt_of_le_of_lt hx (pow_lt_pow_left₀ h h₀ two_ne_zero)

/-- The slices of a handle rest outside a larger disc. -/
theorem IsHandlePiece.mem_iff_of_notMem (hh : T.IsHandlePiece a b L c r₀) (hr : r₀ < r)
    {t : ℝ} (ht : t ∈ Icc a b) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (x 0, x 1) ∉ openRoundDisc c r) : (x, t) ∈ T.carrier ↔ x ∈ L.image := by
  obtain ⟨hr₀, hout, -⟩ := id hh
  have hxo : x ∉ cylinderOver (openRoundDisc c r₀) := fun h => hx
    (roundDisc_subset_openRoundDisc c hr₀.le hr (PlaneDiagram.openRoundDisc_subset c r₀ h))
  exact ⟨fun h => ((hout t ht).subset (show x ∈ T.slice t \ _ from ⟨h, hxo⟩)).1,
    fun h => ((hout t ht).superset (show x ∈ L.image \ _ from ⟨h, hxo⟩)).1⟩

/-- The critical point of a handle is alone over a larger disc over which all lie inside it. -/
private theorem IsHandlePiece.exists_only (hh : T.IsHandlePiece a b L c r₀) (hr : r₀ < r)
    (hcrit : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      shadowPoint p ∈ openRoundDisc c r₀ ∧ p.2 ∈ Ioo a b) :
    ∃ p ∈ T.columnPiece c r a b, T.IsNondegenerateCriticalPoint p ∧
      shadowPoint p ∈ roundDisc c r₀ ∧
      ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint q → q = p := by
  obtain ⟨hr₀, -, -, -, p, hnd, hpd, hpt, honly⟩ := id hh
  exact ⟨p, ⟨hnd.1.1, PlaneDiagram.openRoundDisc_subset c r
      (roundDisc_subset_openRoundDisc c hr₀.le hr hpd), hpt⟩, hnd, hpd,
    fun q hq hqc =>
      honly q hqc (PlaneDiagram.openRoundDisc_subset c r₀ (hcrit q hq hqc).1) hq.2.2⟩

/-- A link that misses a disc has no circle in a descending tangle over it. -/
private theorem not_isDescendingOver_one {t : ℝ} (hs : T.IsSliceAt t L)
    (hmiss : ∀ i s, L.shadow i s ∉ roundDisc c r) : ¬ T.IsDescendingOver t c r 1 := by
  rintro ⟨m, closed, γ, hn, hγ⟩
  obtain ⟨j, -⟩ := Finset.card_pos.1 (hn ▸ zero_lt_one : 0 < closed.card)
  obtain ⟨hmem, hd⟩ := hγ.cover.superset
    (mem_iUnion.2 ⟨j, 0, left_mem_Icc.2 zero_le_one, rfl⟩)
  obtain ⟨i, s, hs'⟩ := mem_iUnion.1 (hs.1.subset hmem)
  exact hmiss i s (show ((L.curve i s) 0, (L.curve i s) 1) ∈ _ by rw [hs']; exact hd)

/-- A birth or a death has a column outside which the slices rest, which is a Morse window with an
extremum of the time, and in which the larger link has a descending tangle with one circle. -/
theorem IsCirclePiece.exists_morseColumn {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (h : T.IsCirclePiece a b V V') :
    ∃ c r, T.IsColumn c r a b ∧
      InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b) ∧
      T.IsMorseWindow c r a b ∧
      (∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
        IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∧
      (∀ t ∈ Icc a b, ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r →
        ((x, t) ∈ T.carrier ↔ x ∈ L.image)) ∧
      (∀ i s, L.shadow i s ∉ roundDisc c r) ∧
      (∀ s, L'.shadow (V'.freeCircle (Fin.last D.numFreeCircles)).1 s ∈ openRoundDisc c r) ∧
      (∀ x, V'.crossingPoint x = V.crossingPoint x) ∧
      (∀ k : Fin D.numFreeCircles, ∃ s u,
        L.curve (V.freeCircle k).1 s = L'.curve (V'.freeCircle k.castSucc).1 u) ∧
      (T.IsSliceAt a L → T.IsDescendingOver b c r 1) ∧
      (T.IsSliceAt b L → T.IsDescendingOver a c r 1) := by
  obtain ⟨c, r₀, r, hh, hr, hfar, hA, hlast, hcol, hinj, hcrit, p, hp, hpc, hkind⟩ :=
    h.exists_trivialColumn hab hsub
  obtain ⟨p', hp', hnd, -, honly⟩ := hh.exists_only hr hcrit
  obtain rfl := honly p hp hpc
  refine ⟨c, r, hcol, hinj, ⟨hcol.isWindow, p, hp, hnd, honly, ?_⟩, fun q hq hqc => ?_,
    fun t ht x hx => hh.mem_iff_of_notMem hr ht hx, hfar, fun s => ?_,
    fun x => (hA.1 x (Finset.notMem_empty _)).2.2, fun k => ?_, fun hs => ?_, fun hs => ?_⟩
  · exact hkind.imp id Or.inl
  · rw [honly q hq hqc]
    exact hkind.imp (·.1) (·.1)
  · exact roundDisc_subset_openRoundDisc c hh.1.le hr
      (PlaneDiagram.openRoundDisc_subset c r₀ (hlast s))
  · obtain ⟨q, q', hq, hq', -, e⟩ := hA.2.2.2.1 k
    refine ⟨q.2, q'.2, ?_⟩
    rw [← show q.1 = (V.freeCircle k).1 from hq,
      ← show q'.1 = (V'.freeCircle k.castSucc).1 from hq']
    exact e
  · exact hkind.elim (·.2.2.isDescendingOver) fun h => absurd h.2.1.isDescendingOver
      (not_isDescendingOver_one hs hfar)
  · exact hkind.elim (fun h => absurd h.2.2.isDescendingOver (not_isDescendingOver_one hs hfar))
      fun h => h.2.1.isDescendingOver

/-- A saddle has a column outside which the slices rest and which is a Morse window without an
extremum of the time. -/
theorem IsSaddlePiece.exists_morseColumn {band : D.SaddleBand} {V : D.Drawing L}
    {V' : (D.saddle band).Drawing L'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsSaddlePiece a b band V V') :
    ∃ c r₀ r, r₀ < r ∧ T.IsColumn c r a b ∧
      InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b) ∧
      T.IsMorseWindow c r a b ∧
      (∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
        ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∧
      (∀ t ∈ Icc a b, ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r →
        ((x, t) ∈ T.carrier ↔ x ∈ L.image)) ∧
      0 < r₀ ∧
      V.AgreesOutside V' (openRoundDisc c r₀) ∅ ∅ (fun x => x) (fun k => band.point (.inr k)) ∧
      V.HasTwoArcsOver c r₀ band.ends.1 band.ends.2 ∧
      V'.HasTwoArcsOver c r₀ band.newEnds.1 band.newEnds.2 ∧
      T.IsDescendingOver a c r 0 ∧ T.IsDescendingOver b c r 0 := by
  obtain ⟨c, r₀, r, hh, hr, hA, h2, h2', hno, hcol, hinj, hcrit, hla, hlb⟩ :=
    h.exists_trivialColumn hab hsub
  obtain ⟨p, hp, hnd, hpd, honly⟩ := hh.exists_only hr hcrit
  have hne := hno p hnd.1 hpd hp.2.2
  exact ⟨c, r₀, r, hr, hcol, hinj,
    ⟨hcol.isWindow, p, hp, hnd, honly,
      .inr (.inr ⟨fun h => hne (.inl h), fun h => hne (.inr h), hla, hlb⟩)⟩,
    fun q hq hqc => honly q hq hqc ▸ ⟨fun h => hne (.inl h), fun h => hne (.inr h)⟩,
    fun t ht x hx => hh.mem_iff_of_notMem hr ht hx, hh.1, hA, h2, h2',
    hla.isDescendingOver, hlb.isDescendingOver⟩

end Canon.LinkCobordism

end
