import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MorseTangles
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EulerChange
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowValue

/-!
# The events of a flat window

In a flat window no two points lie over one at one time and no tangent vector is vertical. So the
only events of a fine surface in it are non-degenerate critical points, finitely many, each alone
over its place. A small column of the time of the window that does not miss the picture is then
about one of them: over its disc one circle is born, or one dies, or two arcs are exchanged, and
the side of the window excludes one of the first two.

## Main results

* `LinkCobordism.IsFlatWindow.exists_critical_of_event`;
* `LinkCobordism.IsFlatWindow.exists_small_kinds`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c x : ℝ × ℝ} {r a b u v : ℝ}

namespace IsFlatWindow

/-- Where the picture over a place of a flat window is not in general position, there is a
non-degenerate critical point, alone over that place and without vertical tangent vector. -/
theorem exists_critical_of_event (h : T.IsFlatWindow c r a b) (hT : T.IsFine) {τ : ℝ}
    (hτ : τ ∈ Icc a b) (hx : x ∈ roundDisc c r) (hbad : ¬ T.IsGenericOver τ {x}) :
    ∃ p, p.2 = τ ∧ shadowPoint p = x ∧ T.IsNondegenerateCriticalPoint p ∧
      T.HasNoVerticalTangent p ∧
      ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p := by
  have hmem : ∀ q ∈ T.carrier, q.2 = τ → shadowPoint q = x → q ∈ T.columnPiece c r a b :=
    fun q hq hqt hqx => ⟨hq, hqx.symm ▸ hx, hqt.symm ▸ hτ⟩
  have hone : ∀ q ∈ T.carrier, ∀ q' ∈ T.carrier, q.2 = τ → q'.2 = τ → shadowPoint q = x →
      shadowPoint q' = x → q = q' := fun q hq q' hq' ht ht' hs hs' =>
    h.injOn (hmem q hq ht hs) (hmem q' hq' ht' hs')
      (Prod.ext (hs.trans hs'.symm) (ht.trans ht'.symm))
  obtain ⟨q, hq, hqt, hqx, hqc⟩ : ∃ q ∈ T.carrier, q.2 = τ ∧ shadowPoint q = x ∧
      T.IsCriticalPoint q := by
    by_contra hno
    push Not at hno
    exact hbad ⟨fun q hq => ⟨hno q hq.1 hq.2.1 hq.2.2,
        fun w hw hw₂ hw₁ => h.immersed q (hmem q hq.1 hq.2.1 hq.2.2) w hw hw₁ hw₂⟩,
      fun q hq q' hq' _ hne => absurd (hone q hq.1 q' hq'.1 hq.2.1 hq'.2.1 hq.2.2 hq'.2.2) hne,
      fun q hq q' hq' _ _ _ _ => .inl (hone q hq.1 q' hq'.1 hq.2.1 hq'.2.1 hq.2.2 hq'.2.2)⟩
  obtain ⟨-, y, hy, -, hreg | ⟨p, hpt, hpy, hnd, hv⟩⟩ :=
    hT.exists_eventPlace (h.subset hτ) fun hgen => hbad (hgen.mono (subset_univ _))
  · exact absurd hqc (hreg q hq hqt)
  obtain rfl : x = y := by_contra fun hne => hbad (hy.mono (singleton_subset_iff.2 hne))
  exact ⟨p, hpt, hpy, hnd, hv, fun q' hq' ht hs =>
    hone q' hq' p hnd.1.1 (ht.trans hpt) hpt (hs.trans hpy) hpy⟩

/-- **The small columns in a flat window**: one about an event has crossingless pieces over its
disc, and there either one circle is born and no rim is met, or one dies, as the side of the window
allows, or four ends are joined in the two ways without circles. -/
theorem exists_small_kinds (h : T.IsFlatWindow c r a b) (hT : T.IsFine) {side : Bool}
    (hside : ∀ p ∈ T.columnPiece c r a b,
      if side then ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p) :
    ∃ δ > 0, ∀ {R : ℝ} {c' : ℝ × ℝ} {r' s t : ℝ} {d : ℤ}, T.IsSmallColumn δ R c' r' s t →
      T.IsElementaryColumn c' r' s t d → Icc s t ⊆ Icc a b → c' ∈ roundDisc c r →
      ∀ {X Y : DrawnDiagram}, T.IsSliceAt s X.link → T.IsSliceAt t Y.link →
        ∀ K : T.ColumnCut c' r' s t X.drawing Y.drawing,
          (∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r') ∨
          IsEmpty (Fin (K.tangle K.discHole).numCrossings) ∧
          IsEmpty (Fin (K.tangle' K.discHole).numCrossings) ∧
          ((d = 1 ∧ IsEmpty (Fin (K.numEnds K.discHole)) ∧
              (K.tangle K.discHole).numFreeCircles = (if side then 0 else 1) ∧
              (K.tangle' K.discHole).numFreeCircles = if side then 1 else 0) ∨
            d = -1 ∧ (K.tangle K.discHole).numFreeCircles = 0 ∧
              (K.tangle' K.discHole).numFreeCircles = 0 ∧
              ∃ i, (K.tangle' K.discHole).stateOtherEnd ∅ i ≠
                  (K.tangle K.discHole).stateOtherEnd ∅ i ∧
                ∀ x, x = i ∨ x = (K.tangle K.discHole).stateOtherEnd ∅ i ∨
                  x = (K.tangle' K.discHole).stateOtherEnd ∅ i ∨
                  x = (K.tangle K.discHole).stateOtherEnd ∅
                    ((K.tangle' K.discHole).stateOtherEnd ∅ i)) := by
  classical
  let S := {p ∈ T.columnPiece c r a b | T.IsNondegenerateCriticalPoint p ∧
    T.HasNoVerticalTangent p ∧ ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p}
  have hfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun p : SpaceTime => p.2)
      (hT.finite.subset ?_) ?_
    · rintro _ ⟨p, ⟨hp, hnd, -⟩, rfl⟩
      exact ⟨h.subset hp.2.2, fun hgen => (hgen.1 p ⟨hp.1, rfl, mem_univ _⟩).1 hnd.1⟩
    · rintro p ⟨hp, hnd, -⟩ q ⟨hq, hnd', -⟩ hpq
      obtain ⟨-, y, hy, -⟩ := hT.exists_eventPlace (h.subset hp.2.2)
        fun hgen => (hgen.1 p ⟨hp.1, rfl, mem_univ _⟩).1 hnd.1
      have hplace : ∀ {z : SpaceTime}, z ∈ T.carrier → z.2 = p.2 → T.IsCriticalPoint z →
          shadowPoint z = y := fun {z} hz hzt hzc =>
        by_contra fun hne => (hy.1 z ⟨hz, hzt, hne⟩).1 hzc
      exact h.injOn hp hq (Prod.ext ((hplace hp.1 rfl hnd.1).trans
        (hplace hq.1 hpq.symm hnd'.1).symm) hpq)
  have : Finite S := hfin.to_subtype
  choose δ hδ htan using fun p : S => exists_morseColumn_tangles p.2.2.1 p.2.2.2.1 p.2.2.2.2
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ p, ε ≤ δ p := by
    have : Fintype S := Fintype.ofFinite S
    refine ⟨(insert 1 (Finset.univ.image δ)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 fun y hy => ?_, fun p => Finset.min'_le _ _ (by simp)⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      exact hδ p
  refine ⟨ε, hε, fun {R c' r' s t d} hsmall hel hst hc' {X Y} hX hY K => ?_⟩
  obtain ⟨hr, hts, ⟨τ, hτ, hbad⟩ | ⟨-, hmiss⟩⟩ := hsmall
  swap
  · exact .inl hmiss
  obtain ⟨p, rfl, rfl, hnd, hv, halone⟩ :=
    h.exists_critical_of_event hT (hst (Ioo_subset_Icc_self hτ)) hc' hbad
  have hp : p ∈ T.columnPiece c r a b := ⟨hnd.1.1, hc', hst (Ioo_subset_Icc_self hτ)⟩
  obtain ⟨h₀, h₁, -, hcase⟩ := htan ⟨p, hp, hnd, hv, halone⟩ hel (hr.trans_le (hεδ _))
    (hts.trans_le (hεδ _)) hτ hX hY K
  refine .inr ⟨h₀, h₁, hcase.imp (fun ⟨hd, hends, hfree⟩ => ⟨hd, hends, ?_⟩) id⟩
  have hpK : p ∈ T.columnPiece (shadowPoint p) r' s t :=
    hel.toIsColumn.mem_columnPiece hnd.1 (Ioo_subset_Icc_self hτ)
  rcases hel.kind with ⟨-, hI⟩ | ⟨hM, hkind⟩
  · exact absurd hnd.1 (hI.regular p hpK)
  obtain ⟨q, hq, -, huniq, hdesc⟩ := hM.exists_critical
  obtain rfl : p = q := huniq p hpK hnd.1
  have hext : IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
      IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := by
    rcases hkind p hpK hnd.1 with ⟨-, hp'⟩ | ⟨hd', -⟩
    exacts [hp', absurd (hd.symm.trans hd') (by norm_num)]
  have hU := K.isFilling K.discHole
  have hU' := K.isFilling' K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, ColumnCut.discHole, Fin.append_left,
      PictureHole.map]
    at hU hU'
  have hs := hside p hp
  cases side <;> simp only [Bool.false_eq_true, if_true, if_false] at hs ⊢
  · rcases hdesc with ⟨hmin, -⟩ | ⟨-, -, hdesc⟩ | ⟨hmin, hmax, -⟩
    · exact absurd hmin hs
    · have : (K.tangle' K.discHole).numFreeCircles ≤ 0 :=
        hdesc.isDescendingOver.numFreeCircles_le hY hU'
      omega
    · exact absurd hext (not_or.2 ⟨hmin, hmax⟩)
  · rcases hdesc with ⟨-, hdesc, -⟩ | ⟨hmax, -⟩ | ⟨hmin, hmax, -⟩
    · have : (K.tangle K.discHole).numFreeCircles ≤ 0 :=
        hdesc.isDescendingOver.numFreeCircles_le hX hU
      omega
    · exact absurd hmax hs
    · exact absurd hext (not_or.2 ⟨hmin, hmax⟩)

end IsFlatWindow

end Canon.LinkCobordism

end
