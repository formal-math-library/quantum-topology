import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.FlatIndex
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindow

/-!
# The map of a flat window

Over the disc of a flat window the pictures have no crossings, and at both times they are a single
arc. A window has no deaths or no births, and the generators of the columns inside are made of
surfaces that reach one end.

## Main results

* `LinkCobordism.IsFlatWindow.isEmpty_crossings`: nothing crosses over any smaller disc;
* `LinkCobordism.IsFlatWindow.exists_side`: no maximum, or no minimum, of the time in the window;
* `LinkCobordism.IsFlatWindow.isReachingMap_of_column`,
  `LinkCobordism.IsFlatWindow.isReachingMap_of_column_slot`: the generators of the columns inside
  are such maps, also inside cuts.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open BarNatan

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {centre c : ℝ × ℝ} {radius r a b : ℝ}

/-- Over a descending tangle with `n` circles the code has at most `n` free circles. -/
theorem IsDescendingOver.numFreeCircles_le {t : ℝ} {n : ℕ} (h : T.IsDescendingOver t c r n)
    (hL : T.IsSliceAt t L) {m : ℕ} {e : Fin m → PictureEnd} {U : VirtualTangleDiagram m}
    {point : Fin U.numCrossings → ℝ × ℝ} {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hU : L.IsFilling (.disc c r) e U point ends circle) : U.numFreeCircles ≤ n := by
  obtain ⟨p, closed, γ, rfl, hγ⟩ := h
  refine hU.numFreeCircles_le hγ.continuousOn ?_ fun j hj => hγ.rim j hj 0 (mem_insert _ _)
  rw [← hγ.cover, Link.overDisc, ← hL.1]
  rfl

namespace IsFlatWindow

/-- Over a disc inside that of a flat window, at a time of it, no two strands cross. -/
theorem isEmpty_crossings (h : T.IsFlatWindow centre radius a b) {t : ℝ} (ht : t ∈ Icc a b)
    (hL : T.IsSliceAt t L) (hsub : roundDisc c r ⊆ roundDisc centre radius) {m : ℕ}
    {e : Fin m → PictureEnd} {U : VirtualTangleDiagram m}
    {point : Fin U.numCrossings → ℝ × ℝ} {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hU : L.IsFilling (.disc c r) e U point ends circle) : IsEmpty (Fin U.numCrossings) :=
  hU.isEmpty_crossings fun i s j u hd heq => by
    have hmem : ∀ i s, L.shadow i s ∈ roundDisc c r →
        ((L.curve i s, t) : SpaceTime) ∈ T.columnPiece centre radius a b := fun i s hd =>
      ⟨hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩), hsub hd, ht⟩
    exact congrArg Prod.fst (h.injOn (hmem i s hd) (hmem j u (heq ▸ hd)) (Prod.ext heq rfl))

/-- At both times of a flat window the tangle over its disc has no crossing, no circle and two
ends. -/
theorem tangle_eq (h : T.IsFlatWindow centre radius a b) {t : ℝ} (ht : t ∈ ({a, b} : Set ℝ))
    (hL : T.IsSliceAt t L) {m : ℕ} {e : Fin m → PictureEnd} {U : VirtualTangleDiagram m}
    {point : Fin U.numCrossings → ℝ × ℝ} {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hU : L.IsFilling (.disc centre radius) e U point ends circle) :
    IsEmpty (Fin U.numCrossings) ∧ U.numFreeCircles = 0 ∧ m = 2 := by
  have htab : t ∈ Icc a b := by
    rcases ht with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  have := h.isEmpty_crossings htab hL subset_rfl hU
  obtain ⟨φ⟩ := h.arc t ht
  refine ⟨this, hU.eq_two_of_homeomorph (Homeomorph.trans ?_ φ)⟩
  exact {
    toFun := fun x => ⟨(x.1, t), hL.1.symm.subset x.2.1, rfl, x.2.2⟩
    invFun := fun p => ⟨p.1.1, hL.1.subset
      (show ((p.1.1, t) : SpaceTime) ∈ T.carrier from
        (Prod.ext rfl p.2.2.1 : p.1 = (p.1.1, t)) ▸ p.2.1), p.2.2.2⟩
    left_inv := fun x => rfl
    right_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.1.symm)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- In a flat window the time has no local maximum, or it has no local minimum. -/
theorem exists_side (h : T.IsFlatWindow centre radius a b) :
    ∃ side : Bool, ∀ p ∈ T.columnPiece centre radius a b,
      if side then ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p := by
  obtain ⟨σ, hσ, hbend⟩ := h.bends
  refine ⟨decide (0 < σ), fun p hp => ?_⟩
  have hno := not_isLocalMaxOn_of_bends hσ hp.1 (h.inner hp.2.2) (hbend p hp)
  rcases hσ.lt_or_gt with hneg | hpos
  · rw [decide_eq_false hneg.not_gt, if_neg Bool.false_ne_true]
    exact fun hmin => hno (hmin.mono fun q hq => mul_le_mul_of_nonpos_left hq hneg.le)
  · rw [decide_eq_true hpos, if_pos rfl]
    exact fun hmax => hno (hmax.mono fun q hq => mul_le_mul_of_nonneg_left hq hpos.le)

variable {X Y : DrawnDiagram} (K : T.ColumnCut centre radius a b X.drawing Y.drawing)

/-- In a flat window without local maxima of the time a generator of a column over a smaller disc
is made of surfaces that reach the end, and dually without local minima the start. -/
theorem isReachingMap_of_column (h : T.IsFlatWindow centre radius a b) {side : Bool}
    (hside : ∀ p ∈ T.columnPiece centre radius a b,
      if side then ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p)
    {s t : ℝ} {d : ℤ} (hcol : T.IsElementaryColumn c r s t d)
    (hsub : roundDisc c r ⊆ roundDisc centre radius) (hst : Icc s t ⊆ Icc a b)
    {V W : DrawnDiagram} (hV : T.IsSliceAt s V.link) (hW : T.IsSliceAt t W.link)
    (K : T.ColumnCut c r s t V.drawing W.drawing) {g : K.discBracket ⟶ K.discBracket'}
    (hg : IsDegreeGenerator (d + K.signShift) g) : IsReachingMap side d g := by
  have h₀ := K.isFilling K.discHole
  have h₁ := K.isFilling' K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, ColumnCut.discHole, Fin.append_left,
      PictureHole.map] at h₀ h₁
  have _e₀ := h.isEmpty_crossings (hst (left_mem_Icc.2 hcol.lt.le)) hV hsub h₀
  have _e₁ := h.isEmpty_crossings (hst (right_mem_Icc.2 hcol.lt.le)) hW hsub h₁
  replace hg : IsDegreeGenerator d g := by
    rwa [ColumnCut.signShift, sub_eq_zero.2 (by simp [VirtualTangleDiagram.signSum,
      VirtualTangleDiagram.numPositive, VirtualTangleDiagram.numNegative,
      Finset.eq_empty_of_isEmpty]), add_zero] at hg
  have count : ∀ {n n'}, T.IsSteadilyDescendingOver s c r n →
      T.IsSteadilyDescendingOver t c r n' → (K.tangle K.discHole).numFreeCircles ≤ n ∧
        (K.tangle' K.discHole).numFreeCircles ≤ n' := fun hs ht =>
    ⟨hs.isDescendingOver.numFreeCircles_le hV h₀, ht.isDescendingOver.numFreeCircles_le hW h₁⟩
  have key : ∀ {n n' : ℕ}, T.IsSteadilyDescendingOver s c r n →
      T.IsSteadilyDescendingOver t c r n' → (if side then n = 0 else n' = 0) →
      (n + n' : ℤ) ≤ d + 1 → IsReachingMap side d g := fun hs ht hfree hd => by
    obtain ⟨l₀, l₁⟩ := count hs ht
    refine IsDegreeGenerator.isReachingMap_of_degree ?_ (by omega) hg
    cases side <;> simp only [Bool.false_eq_true, if_true, if_false] at hfree ⊢ <;> omega
  rcases hcol.kind with ⟨rfl, hiso⟩ | ⟨hM, hkind⟩
  · exact key hiso.descending_start hiso.descending_end (by cases side <;> rfl) (by norm_num)
  obtain ⟨p, hp, hnd, -, hcase⟩ := hM.exists_critical
  have hp' : p ∈ T.columnPiece centre radius a b := ⟨hp.1, hsub hp.2.1, hst hp.2.2⟩
  have hk := hkind p hp hnd.1
  have hs' := hside p hp'
  rcases hcase with ⟨hmin, hs, ht⟩ | ⟨hmax, hs, ht⟩ | ⟨hmin, hmax, hs, ht⟩
  · cases side
    · exact absurd hmin hs'
    · rcases hk with ⟨rfl, -⟩ | ⟨-, hn, -⟩
      exacts [key hs ht rfl (by norm_num), absurd hmin hn]
  · cases side
    · rcases hk with ⟨rfl, -⟩ | ⟨-, -, hn⟩
      exacts [key hs ht rfl (by norm_num), absurd hmax hn]
    · exact absurd hmax hs'
  · rcases hk with ⟨-, hm | hm⟩ | ⟨rfl, -⟩
    exacts [absurd hm hmin, absurd hm hmax, key hs ht (by cases side <;> rfl) (by norm_num)]

/-- A generator of a column inside a flat window, put into crossingless cuts that do not change
elsewhere, reaches the end that the window's side names. -/
theorem isReachingMap_of_column_slot (h : T.IsFlatWindow centre radius a b) {side : Bool}
    (hside : ∀ p ∈ T.columnPiece centre radius a b,
      if side then ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p)
    {s t : ℝ} {d : ℤ} (hcol : T.IsElementaryColumn c r s t d)
    (hsub : roundDisc c r ⊆ roundDisc centre radius) (hst : Icc s t ⊆ Icc a b)
    {V W : DrawnDiagram} (hV : T.IsSliceAt s V.link) (hW : T.IsSliceAt t W.link)
    (K : T.ColumnCut c r s t V.drawing W.drawing) {m : ℕ} {ρ : Fin (m + 1) → Fin (1 + K.numOutside)}
    (hρ : ρ 0 = K.discHole) {n : ℕ} {E : ArcCode (fun i => K.numEnds (ρ i)) n}
    {U U' : VirtualTangleDiagram n} [IsEmpty (Fin U.numCrossings)] [IsEmpty (Fin U'.numCrossings)]
    {hU : U.IsPlanar} {hU' : U'.IsPlanar} (cE : BarNatan.Cut E (fun i => K.tangle (ρ i)) U)
    (cE' : BarNatan.Cut E (fun i => K.tangle' (ρ i)) U')
    (hsame : ∀ i, i ≠ 0 → K.tangle (ρ i) = K.tangle' (ρ i))
    {f : (K.tangle (ρ 0)).bracket ℤ (K.isPlanar _) ⟶ (K.tangle' (ρ 0)).bracket ℤ (K.isPlanar' _)}
    (hf : IsDegreeGenerator (d + K.signShift) f) :
    IsReachingMap side d (cE.map cE' hU hU' (slotFamily (hT := fun i => K.isPlanar (ρ i))
      (hT' := fun i => K.isPlanar' (ρ i)) 0 f)) := by
  have := fun i => Function.isEmpty fun x : Fin (K.tangle (ρ i)).numCrossings => cE.crossing ⟨i, x⟩
  have := fun i => Function.isEmpty fun x : Fin (K.tangle' (ρ i)).numCrossings =>
    cE'.crossing ⟨i, x⟩
  refine cE.isReachingMap_map_slot cE' hsame ?_
  have key : ∀ j, j = K.discHole →
      ∀ g : (K.tangle j).bracket ℤ (K.isPlanar _) ⟶ (K.tangle' j).bracket ℤ (K.isPlanar' _),
        IsDegreeGenerator (d + K.signShift) g → IsReachingMap side d g := by
    rintro j rfl g hg
    exact h.isReachingMap_of_column hside hcol hsub hst hV hW K hg
  exact key _ hρ f hf

end IsFlatWindow

end Canon.LinkCobordism

end
