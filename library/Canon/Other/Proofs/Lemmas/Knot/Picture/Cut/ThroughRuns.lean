import Canon.Other.Proofs.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Existence
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Runs of a link through a disc and the tangle over it

Followed from crossing to crossing, the edges of the tangle over a disc are the runs of the link
through the disc. So a crossingless tangle over a disc is another tangle there with all crossings
erased when the two links run through the disc between the same points and have no circles in it.

## Main results

* `Link.IsFilling.rel_of_run`: a run from an end leads along the tangle to a rim point;
* `Link.IsFilling.isErasure_of_runsThrough`.
-/

noncomputable section

open Set Function Sum Relation

namespace Canon.Link

variable {L L' : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {e : Fin m → PictureEnd}
  {T : VirtualTangleDiagram m} {point : Fin T.numCrossings → ℝ × ℝ}
  {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- The ends of one strand at a crossing have one point and the two directions. -/
theorem IsSlotList.add_two {P : ℝ × ℝ} {e : Fin 4 → PictureEnd} (h : L.IsSlotList P e)
    (j : Fin 4) : e (j + 2) = ((e j).1, !(e j).2) := by
  obtain ⟨_, u, w, positive, -, -, -, -, -, -, he⟩ := h
  rw [he, he]
  fin_cases j <;> simp

/-- The parameters over a crossing in a bounded interval are finitely many. -/
private theorem finite_hits {P : ℝ × ℝ} {e : Fin 4 → PictureEnd} (h : L.IsSlotList P e)
    (i : Fin L.numComponents) (s t : ℝ) : {u ∈ Ioo s t | L.shadow i u = P}.Finite := by
  obtain ⟨-, u₀, w₀, -, -, -, -, -, -, honly, -⟩ := h
  have key : ∀ x : EuclideanSpace ℝ (Fin 3), {u ∈ Ioo s t | L.curve i u = x}.Finite := fun x => by
    rcases eq_empty_or_nonempty {u ∈ Ioo s t | L.curve i u = x} with h | ⟨v, hv, hvx⟩
    · exact h ▸ finite_empty
    refine ((finite_Icc (⌊s - v⌋) ⌈t - v⌉).image fun n : ℤ => v + n).subset ?_
    rintro u ⟨hu, hux⟩
    obtain ⟨-, n, hn⟩ := L.eq_imp _ _ _ _ (hvx.trans hux.symm)
    refine ⟨n, ⟨?_, ?_⟩, hn.symm⟩
    · have : ((⌊s - v⌋ : ℤ) : ℝ) < n := by linarith [Int.floor_le (s - v), hu.1]
      exact (Int.cast_lt.1 this).le
    · have : (n : ℝ) < ((⌈t - v⌉ : ℤ) : ℝ) := by linarith [Int.le_ceil (t - v), hu.2]
      exact (Int.cast_lt.1 this).le
  refine ((key (L.curve u₀.1 u₀.2)).union (key (L.curve w₀.1 w₀.2))).subset ?_
  rintro u ⟨hu, hP⟩
  exact (honly i u hP).imp (fun h => ⟨hu, h⟩) fun h => ⟨hu, h⟩

/-- From an end at which a strand sets off, the link runs along the tangle to a rim point. -/
theorem IsFilling.rel_of_run (h : L.IsFilling (.disc c r) e T point ends circle)
    {z : ArcCode.Point (fun _ : Fin T.numCrossings => 4) m}
    (hz : (setsOff (fun x => ends x) e z).2 = true) {i : Fin L.numComponents} {s t : ℝ}
    (hs : L.curve i s = (setsOff (fun x => ends x) e z).1) (hst : s < t)
    (hin : ∀ u ∈ Ioo s t, L.shadow i u ∈ openRoundDisc c r)
    (hout : L.shadow i t ∉ openRoundDisc c r) :
    ∃ o, L.curve i t = (e o).1 ∧ (e o).2 = true ∧
      generatedSetoid T.edge T.opposite (ArcCode.crossingPointEquiv _ m z) (inr o) := by
  have hP := h.isPiece
  have hfin : ∀ s, {u ∈ Ioo s t | ∃ x, L.shadow i u = point x}.Finite := fun s => by
    refine (finite_iUnion fun x => finite_hits (hP.isHoleList x) i s t).subset ?_
    rintro u ⟨hu, x, hx⟩
    exact mem_iUnion.2 ⟨x, hu, hx⟩
  suffices ∀ (n : ℕ) (z : ArcCode.Point (fun _ : Fin T.numCrossings => 4) m) (s : ℝ),
      {u ∈ Ioo s t | ∃ x, L.shadow i u = point x}.ncard = n →
      (setsOff (fun x => ends x) e z).2 = true → L.curve i s = (setsOff (fun x => ends x) e z).1 →
      s < t → (∀ u ∈ Ioo s t, L.shadow i u ∈ openRoundDisc c r) →
      ∃ o, L.curve i t = (e o).1 ∧ (e o).2 = true ∧
        generatedSetoid T.edge T.opposite (ArcCode.crossingPointEquiv _ m z) (inr o) from
    this _ z s rfl hz hs hst hin
  clear hz hs hst hin z s
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z s hn hz hs hst hin
    obtain ⟨i', s', δ, hδ, hx, hy, -, hy', hin'⟩ := hP.runsThrough z hz
    obtain ⟨rfl, q, rfl⟩ : i' = i ∧ ∃ q : ℤ, s' = s + q := by
      obtain ⟨rfl, q, hq⟩ := L.eq_imp i i' s s' (hs.trans hx.symm)
      exact ⟨rfl, q, hq⟩
    rw [show s + q + δ = s + δ + q by ring, L.curve_add_int] at hy
    rw [show s + q + δ = s + δ + q by ring, L.shadow_add_int] at hy'
    have hsub : ∀ u ∈ Ioo s (s + δ), L.shadow i' u ∈
        (show PictureRegion _ from ⟨c, r, fun x => .crossing (point x)⟩).interior := fun u hu => by
      rw [← L.shadow_add_int i' u q]
      exact hin' _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hle : s + δ ≤ t := le_of_not_gt fun hlt => hout (hsub t ⟨hst, hlt⟩).1
    have hedge : T.edge (ArcCode.crossingPointEquiv _ m z) =
        ArcCode.crossingPointEquiv _ m (tangleArc T z) := by simp [tangleArc]
    have hflag := hP.arc_flag z
    rw [hz] at hflag
    rcases hle.eq_or_lt with heq | hlt
    · rcases hw : tangleArc T z with ⟨x, j⟩ | o
      · refine absurd ?_ hout
        rw [hw] at hy
        rw [← heq, Link.shadow, hy, show setsOff (fun x => ends x) e (inl ⟨x, j⟩) = ends x j from
          rfl, (hP.isHoleList x).shadow_mem j]
        exact hP.proper.subset x rfl
      · rw [hw] at hy hflag hedge
        refine ⟨o, by simpa [← heq, setsOff] using hy, by simpa [setsOff] using hflag,
          .rel _ _ (.inl (by simpa [ArcCode.crossingPointEquiv] using hedge))⟩
    -- a crossing on the way
    obtain ⟨x, hx⟩ : ∃ x, L.shadow i' (s + δ) = point x := by
      by_contra hno
      refine hy' ⟨hin _ ⟨by linarith, hlt⟩, fun hmem => ?_⟩
      obtain ⟨x, hx⟩ := mem_iUnion.1 hmem
      exact hno ⟨x, hx⟩
    rcases hw : tangleArc T z with ⟨x', j⟩ | o
    swap
    · refine absurd (hin _ ⟨by linarith, hlt⟩) ?_
      rw [Link.shadow, hy, hw]
      exact hP.isRimList.notMem_openRoundDisc o
    rw [hw] at hy hflag hedge
    have hmem : s + δ ∈ {u ∈ Ioo s t | ∃ x, L.shadow i' u = point x} :=
      ⟨⟨by linarith, hlt⟩, x, hx⟩
    have hsmall : {u ∈ Ioo (s + δ) t | ∃ x, L.shadow i' u = point x}.ncard <
        {u ∈ Ioo s t | ∃ x, L.shadow i' u = point x}.ncard :=
      ncard_lt_ncard ((ssubset_iff_of_subset
        (s := {u ∈ Ioo (s + δ) t | ∃ x, L.shadow i' u = point x})
        (t := {u ∈ Ioo s t | ∃ x, L.shadow i' u = point x})
        fun u hu => ⟨⟨(lt_add_of_pos_right s hδ).trans hu.1.1, hu.1.2⟩, hu.2⟩).2
            ⟨_, hmem, fun hu => lt_irrefl _ hu.1.1⟩) (hfin s)
    have hopp := (hP.isHoleList x').add_two j
    obtain ⟨o, ho, ho', hrel⟩ := ih _ (hn ▸ hsmall) (inl ⟨x', j + 2⟩) (s + δ) rfl
      (by simpa [setsOff, hopp] using hflag) (by simpa [setsOff, hopp] using hy) hlt
      fun u hu => hin u ⟨by linarith [hu.1], hu.2⟩
    refine ⟨o, ho, ho', .trans _ (ArcCode.crossingPointEquiv _ m (inl ⟨x', j⟩)) _
      (.rel _ _ (.inl hedge)) (.trans _ _ _ (.rel _ _ (.inr ?_)) hrel)⟩
    simp [ArcCode.crossingPointEquiv, UnorientedVirtualTangleDiagram.opposite]

/-- From every end at which a strand sets off the link runs on to the rim, if each component has
a point outside the disc. -/
theorem IsFilling.exists_run (h : L.IsFilling (.disc c r) e T point ends circle)
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc c r)
    {z : ArcCode.Point (fun _ : Fin T.numCrossings => 4) m}
    (hz : (setsOff (fun x => ends x) e z).2 = true) :
    ∃ i s t, L.curve i s = (setsOff (fun x => ends x) e z).1 ∧ s < t ∧
      (∀ u ∈ Ioo s t, L.shadow i u ∈ openRoundDisc c r) ∧ L.shadow i t ∉ openRoundDisc c r := by
  obtain ⟨i, s, δ, hδ, hx, -, -, -, hin⟩ := h.isPiece.runsThrough z hz
  obtain ⟨v, hv⟩ := hesc i
  set w : ℝ := v + ((-⌊v - (s + δ / 2)⌋ : ℤ) : ℝ) with hw
  have hwge : s + δ / 2 ≤ w := by
    rw [hw]; push_cast; linarith [Int.floor_le (v - (s + δ / 2))]
  have hwout : L.shadow i w ∉ openRoundDisc c r := by
    rw [hw, L.shadow_add_int]
    exact fun h => hv (le_of_lt (α := ℝ) h)
  have hclosed : IsClosed {u : ℝ | L.shadow i u ∉ openRoundDisc c r} :=
    ((isOpen_lt (by fun_prop) continuous_const : IsOpen (openRoundDisc c r)).preimage
      (L.contDiff_shadow_infty i).continuous).isClosed_compl
  obtain ⟨t, ⟨ht, htout⟩, hmin⟩ := ((isCompact_Icc (a := s + δ / 2) (b := w)).inter_right
    hclosed).exists_isLeast ⟨w, right_mem_Icc.2 hwge, hwout⟩
  refine ⟨i, s, t, hx, by linarith [ht.1], fun u hu => ?_, htout⟩
  rcases lt_or_ge u (s + δ) with hlt | hge
  · exact (hin u ⟨hu.1, hlt⟩).1
  · by_contra hno
    exact (hmin ⟨⟨by linarith, hu.2.le.trans ht.2⟩, hno⟩).not_gt hu.2

/-- A tangle over a disc has no circles if each component has a point outside the disc. -/
theorem IsFilling.isEmpty_freeCircles (h : L.IsFilling (.disc c r) e T point ends circle)
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc c r) : IsEmpty (Fin T.numFreeCircles) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨i, -, hi⟩ := h.isPiece.range_circle.subset (mem_range_self a)
  obtain ⟨u, hu⟩ := hesc i
  exact hu (le_of_lt (α := ℝ) (hi u).1)

/-- Each place of a tangle over a disc is joined through the crossings to a rim point. -/
theorem IsFilling.exists_rim (h : L.IsFilling (.disc c r) e T point ends circle)
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc c r) (y) :
    ∃ o, generatedSetoid T.edge T.opposite y (inr o) := by
  rcases y with ⟨x, j⟩ | o
  swap
  · exact ⟨o, .refl _⟩
  have key : ∀ j, (ends x j).2 = true →
      ∃ o, generatedSetoid T.edge T.opposite (inl (x, j)) (inr o) := fun j hj => by
    obtain ⟨i, s, t, hs, hst, hin, hout⟩ := h.exists_run hesc (z := inl ⟨x, j⟩) hj
    obtain ⟨o, -, -, ho⟩ := h.rel_of_run (z := inl ⟨x, j⟩) hj hs hst hin hout
    exact ⟨o, ho⟩
  cases hj : (ends x j).2
  · obtain ⟨o, ho⟩ := key (j + 2) (by rw [(h.isPiece.isHoleList x).add_two j, hj]; rfl)
    exact ⟨o, .trans _ _ _ (.rel _ _ (.inr rfl)) ho⟩
  · exact key j hj

variable {T' : VirtualTangleDiagram m} {point' : Fin T'.numCrossings → ℝ × ℝ}
  {ends' : Fin T'.numCrossings → Fin 4 → PictureEnd}
  {circle' : Fin T'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A crossingless tangle over a disc is the other tangle there with all crossings erased, if the
links run through the disc between the same points and no component lies wholly over it. -/
theorem IsFilling.isErasure_of_runsThrough (h : L.IsFilling (.disc c r) e T point ends circle)
    (h' : L'.IsFilling (.disc c r) e T' point' ends' circle') [IsEmpty (Fin T.numCrossings)]
    (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc c r)
    (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc c r)
    (hruns : ∀ x y, x ≠ y → L.RunsThrough (openRoundDisc c r) x y →
      L'.RunsThrough (openRoundDisc c r) x y)
    (f : Fin T.numCrossings → Fin T'.numCrossings) :
    T'.IsErasure Finset.univ T.toUnorientedVirtualTangleDiagram f := by
  classical
  have hP := h.isPiece
  have hr : 0 < r := hP.proper.radius_pos
  have hinjT := (h'.isPiece.isRimList.injective_shadow hr)
  have hopp' : T'.passThrough Finset.univ = T'.opposite := funext fun y => by
    rcases y with y | o <;>
      simp [UnorientedVirtualTangleDiagram.passThrough, UnorientedVirtualTangleDiagram.opposite]
  have hinv : Involutive T'.opposite := by
    rintro (⟨x, j⟩ | o)
    · simp [UnorientedVirtualTangleDiagram.opposite, add_assoc]
    · rfl
  have hedge : ∀ o, ∃ o', T.edge (inr o) = inr o' := fun o => by
    rcases he : T.edge (inr o) with ⟨x, j⟩ | o'
    exacts [isEmptyElim x, ⟨o', rfl⟩]
  -- a strand of the crossingless tangle is one of the other
  have hstrand : ∀ o o', T.edge (inr o) = inr o' →
      generatedSetoid T'.edge T'.opposite (inr o) (inr o') := by
    suffices ∀ o o', T.edge (inr o) = inr o' → (e o).2 = false →
        generatedSetoid T'.edge T'.opposite (inr o) (inr o') by
      intro o o' ho
      cases hf : (e o).2
      · exact this o o' ho hf
      · have hback : T.edge (inr o') = inr o := by rw [← ho, T.edge_edge]
        have hflag := hP.arc_flag (inr o)
        rw [show tangleArc T (inr o) = inr o' by simp [tangleArc, ArcCode.crossingPointEquiv, ho]]
          at hflag
        exact Setoid.symm' _ (this o' o hback (by simpa [setsOff, hf] using hflag))
    intro o o' ho hf
    have hrun := hP.runsThrough (inr o) (by simp [setsOff, hf])
    rw [show tangleArc T (inr o) = inr o' by simp [tangleArc, ArcCode.crossingPointEquiv, ho]]
      at hrun
    have hU : (show PictureRegion _ from ⟨c, r, fun x => .crossing (point x)⟩).interior =
        openRoundDisc c r := by simp [PictureRegion.interior]
    rw [hU] at hrun
    have hne : (e o).1 ≠ (e o').1 := fun heq => T.edge_ne (inr o) (by
      rw [ho, hP.isRimList.injective_shadow hr (a₁ := o) (a₂ := o') (by simp only [heq])])
    obtain ⟨i, s, δ, hδ, hs, ht, -, hout, hin⟩ := hruns _ _ hne hrun
    obtain ⟨o'', ho'', -, hrel⟩ := h'.rel_of_run (z := inr o) (by simp [setsOff, hf]) hs
      (lt_add_of_pos_right s hδ) hin hout
    obtain rfl : o' = o'' := hinjT (by
      show (((e o').1 0, (e o').1 1) : ℝ × ℝ) = ((e o'').1 0, (e o'').1 1)
      rw [← ho'', ht])
    exact hrel
  refine ⟨fun x => isEmptyElim x, fun x => ⟨fun ⟨y, _⟩ => isEmptyElim y, fun hx =>
    absurd (Finset.mem_univ x) hx⟩, ?_, ?_⟩
  · rintro (⟨x, _⟩ | o)
    · exact isEmptyElim x
    obtain ⟨o', ho'⟩ := hedge o
    rw [hopp', mem_closureUnder_iff T'.edge.injective hinv.injective]
    simp only [Sum.map_inr, id, ho']
    exact hstrand o o' ho'
  · have hinvT : Injective T.opposite := by
      rintro (⟨x, _⟩ | o) (⟨y, _⟩ | o') he
      all_goals first | exact isEmptyElim x | exact isEmptyElim y | exact he
    rw [UnorientedVirtualTangleDiagram.numComponents, UnorientedVirtualTangleDiagram.numComponents,
      numClassesUnder_eq_card_quotient T'.edge.injective hinv.injective,
      numClassesUnder_eq_card_quotient T.edge.injective hinvT]
    have hzero : ∀ {n : ℕ}, IsEmpty (Fin n) → n = 0 := fun {n} hn =>
      Nat.eq_zero_of_not_pos fun hpos => hn.false ⟨0, hpos⟩
    rw [hzero (h.isEmpty_freeCircles hesc), hzero (h'.isEmpty_freeCircles hesc')]
    congr 1
    let g : (Fin T.numCrossings × Fin 4) ⊕ Fin m → (Fin T'.numCrossings × Fin 4) ⊕ Fin m :=
      Sum.elim (fun y => isEmptyElim y.1) inr
    have hg : ∀ y z, generatedSetoid T.edge T.opposite y z →
        generatedSetoid T'.edge T'.opposite (g y) (g z) := fun y z hyz => by
      induction hyz with
      | rel y z hyz =>
        rcases y with ⟨x, _⟩ | o
        · exact isEmptyElim x
        rcases hyz with rfl | rfl
        · obtain ⟨o', ho'⟩ := hedge o
          rw [ho']
          exact hstrand o o' ho'
        · exact .refl _
      | refl y => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    refine Nat.card_eq_of_bijective (Quotient.map g hg) ⟨?_, ?_⟩
    · rintro ⟨⟨x, _⟩ | o⟩
      · exact isEmptyElim x
      rintro ⟨⟨x, _⟩ | o'⟩ he
      · exact isEmptyElim x
      have hrel : generatedSetoid T'.edge T'.opposite (inr o) (inr o') := Quotient.exact he
      rcases eq_or_ne o' o with rfl | hne
      · rfl
      obtain ⟨o₁, ho₁⟩ := hedge o
      have hne₁ : o₁ ≠ o := fun e => T.edge_ne (inr o) (by rw [ho₁, e])
      obtain ⟨y, -, huniq⟩ := Gluing.existsUnique_end (p := T'.edge) T'.edge_edge hinv
        (fun x hx => absurd hx (T'.edge_ne x))
        (x := (inr o : (Fin T'.numCrossings × Fin 4) ⊕ Fin m)) (.inr rfl)
      obtain rfl : o₁ = o' := inr_injective ((huniq (inr o₁)
        ⟨fun e => hne₁ (inr_injective e), .inr rfl, hstrand o o₁ ho₁⟩).trans
        (huniq (inr o') ⟨fun e => hne (inr_injective e), .inr rfl, hrel⟩).symm)
      exact Quotient.sound (.rel _ _ (.inl ho₁))
    · rintro ⟨y⟩
      obtain ⟨o, ho⟩ := h'.exists_rim hesc' y
      exact ⟨⟦inr o⟧, Quotient.sound (Setoid.symm' _ ho)⟩

end Canon.Link

end
