import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SlicePosition
import Canon.Other.Proofs.Lemmas.Knot.Picture.CleanRadius
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MotionAgreement
import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.Count
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie

/-!
# The columns of the steps of a movie

Each step of a movie has a column during its interval of time: over an isotopy of the plane a
disc that the surface misses, and over a move or a Morse move a disc a little larger than that of
the step, in which all crossings over it lie inside the disc of the step. In particular the
drawings at the two ends have over the column the crossings of the step and no others.

## Main results

* `LinkCobordism.exists_column_of_slices_eq`: a disc outside which the slices rest grows to a
  column;
* `LinkCobordism.IsPlanarIsotopyPiece.exists_column`,
  `LinkCobordism.IsLocalIsotopyPiece.exists_column_of_move`,
  `LinkCobordism.IsLocalIsotopyPiece.exists_column_of_unmove`,
  `LinkCobordism.IsCirclePiece.exists_column`, `LinkCobordism.IsSaddlePiece.exists_column`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

open LinkHomology

/-- A closed round disc that is not a point lies in the closure of the open one. -/
theorem roundDisc_subset_closure_openRoundDisc (c : ℝ × ℝ) {r : ℝ} (hr : r ≠ 0) :
    roundDisc c r ⊆ closure (openRoundDisc c r) := by
  intro x hx
  refine mem_closure_of_tendsto (f := fun t : ℝ => c + t • (x - c)) (b := 𝓝[<] 1) ?_ ?_
  · exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 1 x
      (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hx' : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ r ^ 2 := hx
    show (c.1 + t * (x.1 - c.1) - c.1) ^ 2 + (c.2 + t * (x.2 - c.2) - c.2) ^ 2 < r ^ 2
    have hr2 : 0 < r ^ 2 := by positivity
    have ht2 : t * t < 1 := by nlinarith [ht.1, ht.2]
    nlinarith [mul_le_mul_of_nonneg_left hx' (mul_self_nonneg t), mul_lt_mul_of_pos_right ht2 hr2]

namespace LinkDiagram.Drawing

/-- There is a crossing of the move in the region over which it is drawn. -/
theorem _root_.Canon.LinkHomology.ReidemeisterMove.IsDrawnOver.nonempty
    {D D' : LinkDiagram} {L L' : Link} {m : ReidemeisterMove D D'} {V : D.Drawing L}
    {V' : D'.Drawing L'} {U : Set (ℝ × ℝ)} (h : m.IsDrawnOver V V' U) : U.Nonempty := by
  obtain ⟨hA, -⟩ := h
  cases m with
  | one M => exact ⟨_, hA.2.2.1 M.crossing (Finset.mem_singleton_self _)⟩
  | two M => exact ⟨_, hA.2.2.1 M.crossingA (Finset.mem_insert_self _ _)⟩
  | three M => exact ⟨_, hA.2.1 M.crossingA (Finset.mem_insert_self _ _)⟩
  | mirrorThree M => exact ⟨_, hA.2.1 M.crossingA (Finset.mem_insert_self _ _)⟩

/-- Every crossing of the first drawing of a move is inside the region of the move or outside
its closure. -/
theorem _root_.Canon.LinkHomology.ReidemeisterMove.IsDrawnOver.mem_or_notMem_closure
    {D D' : LinkDiagram} {L L' : Link} {m : ReidemeisterMove D D'} {V : D.Drawing L}
    {V' : D'.Drawing L'} {U : Set (ℝ × ℝ)} (h : m.IsDrawnOver V V' U)
    (x : Fin D.numCrossings) : V.crossingPoint x ∈ U ∨ V.crossingPoint x ∉ closure U := by
  have key : ∀ {s s' e f}, V.AgreesOutside V' U s s' e f →
      V.crossingPoint x ∈ U ∨ V.crossingPoint x ∉ closure U := fun {s _ _ _} hA => by
    by_cases hx : x ∈ s
    exacts [.inl (hA.2.1 x hx), .inr (hA.1 x hx).2.1]
  obtain ⟨hA, -⟩ := h
  cases m with
  | one M => exact key hA
  | two M => exact key hA
  | three M => exact key hA
  | mirrorThree M => exact key hA

end LinkDiagram.Drawing

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}

/-- A slice with a drawing is in general position as a picture. -/
theorem IsSliceAt.isGenericOver_of_drawing {t : ℝ} (h : T.IsSliceAt t L) (V : D.Drawing L) :
    T.IsGenericOver t univ :=
  h.isGenericOver (fun i s _ => V.generic.immersed i s)
    (fun _ _ hne he _ => V.generic.planeCross_ne_zero hne he)
    fun _ _ _ h₁ h₂ _ => V.generic.sameParam_or h₁ h₂

/-- Over an isotopy of the plane all pictures are in general position. -/
theorem IsPlanarIsotopyPiece.isGenericOver {V : D.Drawing L} {V' : D'.Drawing L'}
    {M : D.Relabelling D'} (h : T.IsPlanarIsotopyPiece a b V V' M) {t : ℝ} (ht : t ∈ Icc a b) :
    T.IsGenericOver t univ :=
  let ⟨γ, W, _⟩ := h
  (γ.isSliceAt t ht).isGenericOver_of_drawing (W t)

/-- When no event takes place during an interval, a column lies over a disc that the surface
misses. -/
theorem exists_missed_column (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) :
    ∃ c r, T.IsColumn c r a b ∧ ∀ p ∈ T.carrier, shadowPoint p ∉ roundDisc c r := by
  obtain ⟨B, hB⟩ := ((T.isCompact.image (f := shadowPoint)
    (by unfold shadowPoint; fun_prop)).isBounded).subset_closedBall (0 : ℝ × ℝ)
  have hout : ∀ p ∈ T.carrier, shadowPoint p ∉ roundDisc (|B| + 2, 0) 1 := fun p hp hmem => by
    have h1 := mem_closedBall_zero_iff.1 (hB ⟨p, hp, rfl⟩)
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at h1
    have h2 : ((shadowPoint p).1 - (|B| + 2)) ^ 2 + ((shadowPoint p).2 - 0) ^ 2 ≤ 1 ^ 2 := hmem
    nlinarith [le_abs_self B, abs_le.1 h1.1, sq_nonneg (shadowPoint p).2]
  have hne : ∀ p ∈ T.carrier, (p.1 0 - (|B| + 2)) ^ 2 + (p.1 1 - 0) ^ 2 ≠ (1 : ℝ) ^ 2 :=
    fun p hp e => hout p hp e.le
  exact ⟨(|B| + 2, 0), 1, ⟨one_pos, hab, hsub, hgen _ (left_mem_Icc.2 hab.le),
    hgen _ (right_mem_Icc.2 hab.le),
    fun t ht => (hgen t ht).mono (subset_univ _),
    fun p hp _ hr => absurd hr (hne p hp), fun p hp _ _ _ hr => absurd hr (hne p hp)⟩, hout⟩

/-- An isotopy of the plane has a column over a disc that the surface misses. -/
theorem IsPlanarIsotopyPiece.exists_column {V : D.Drawing L} {V' : D'.Drawing L'}
    {M : D.Relabelling D'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsPlanarIsotopyPiece a b V V' M) :
    ∃ c r, T.IsColumn c r a b ∧ ∀ p ∈ T.carrier, shadowPoint p ∉ roundDisc c r :=
  exists_missed_column hab hsub fun _ ht => h.isGenericOver ht

/-- A round disc outside which the slices rest, with no crossing of them on its rim, grows to a
column in which all crossings lie over it. -/
theorem exists_column_of_slices_eq {c : ℝ × ℝ} {r₀ ρ : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (ha : T.IsGenericOver a univ) (hb : T.IsGenericOver b univ)
    (V : D.Drawing L)
    (hV : ∀ x, V.crossingPoint x ∈ openRoundDisc c r₀ ∨ V.crossingPoint x ∉ roundDisc c r₀)
    (hrest : ∀ t ∈ Icc a b, T.slice t \ cylinderOver (openRoundDisc c r₀) =
      L.image \ cylinderOver (openRoundDisc c r₀))
    (hρ : |r₀| < ρ) :
    ∃ r ∈ Ioo |r₀| ρ, T.IsColumn c r a b ∧
      ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc a b → q.2 = p.2 → p ≠ q →
        shadowPoint p = shadowPoint q → shadowPoint p ∈ roundDisc c r →
          shadowPoint p ∈ openRoundDisc c r₀ := by
  classical
  -- the crossings outside keep away
  have hev : ∀ᶠ r in 𝓝[>] |r₀|, ∀ x, V.crossingPoint x ∉ roundDisc c r₀ →
      V.crossingPoint x ∉ roundDisc c r := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : V.crossingPoint x ∈ roundDisc c r₀
    · exact Eventually.of_forall fun r h => absurd hx h
    have hlt : r₀ ^ 2 < ((V.crossingPoint x).1 - c.1) ^ 2 + ((V.crossingPoint x).2 - c.2) ^ 2 :=
      not_le.1 hx
    filter_upwards [(((continuous_pow 2).tendsto' |r₀| (r₀ ^ 2) (sq_abs r₀)).eventually
      (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds] with r hr _
    exact not_le.2 hr
  obtain ⟨r₁, hr₁, hfar⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨r, hr, hclean⟩ := V.generic.exists_cleanRadius c (abs_nonneg r₀)
    (lt_min hr₁ hρ : |r₀| < min r₁ ρ)
  have hfar' := hfar ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hsq : r₀ ^ 2 < r ^ 2 := by
    nlinarith [sq_abs r₀, abs_nonneg r₀, hr.1]
  have hmem : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r₀ →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image) := fun t ht x hx =>
    ⟨fun h => ((hrest t ht).subset (show x ∈ T.slice t \ _ from ⟨h, hx⟩)).1,
      fun h => ((hrest t ht).superset (show x ∈ L.image \ _ from ⟨h, hx⟩)).1⟩
  refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩,
    isColumn_of_resting ((abs_nonneg _).trans_lt hr.1) hab hsub
      (isClosed_le (by fun_prop) continuous_const : IsClosed (roundDisc c r₀))
      (fun x hx => lt_of_le_of_lt (show (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ r₀ ^ 2 from hx) hsq)
      (fun t ht x hx => hmem t ht x fun h => hx (le_of_lt
        (show (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 < r₀ ^ 2 from h)))
      V.generic ha hb hclean, fun p hp q hq hpt hqt hne hsh hpr => ?_⟩
  by_contra hout
  have hx := (hmem p.2 hpt p.1 hout).1 hp
  have hy := (hmem q.2 (hqt.symm ▸ hpt) q.1 fun h => hout (by rw [hsh]; exact h)).1 hq
  obtain ⟨x, hxc⟩ := V.exists_crossingPoint_eq hx hy
    (fun e => hne (Prod.ext e hqt.symm)) hsh
  rcases hV x with h | h
  · exact hout (by rw [show shadowPoint p = V.crossingPoint x from hxc.symm]; exact h)
  · exact hfar' x h (by rw [hxc]; exact hpr)

/-- The crossing of a drawn slice is a double point of the surface over it. -/
theorem IsSliceAt.exists_pair {t : ℝ} (h : T.IsSliceAt t L) (V : D.Drawing L)
    (x : Fin D.numCrossings) :
    ∃ p ∈ T.carrier, ∃ q ∈ T.carrier, p.2 = t ∧ q.2 = p.2 ∧ p ≠ q ∧
      shadowPoint p = shadowPoint q ∧ shadowPoint p = V.crossingPoint x := by
  have hmem : ∀ i s, ((L.curve i s, t) : SpaceTime) ∈ T.carrier := fun i s =>
    h.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩)
  refine ⟨_, hmem (V.strand (x, true)).1 (V.strand (x, true)).2, _,
    hmem (V.strand (x, false)).1 (V.strand (x, false)).2, rfl, rfl,
    fun e => (V.higher x).ne' (congrArg (fun p : SpaceTime => p.1 2) e), ?_, rfl⟩
  exact V.meets x

variable {V : D.Drawing L} {V' : D'.Drawing L'} {c : ℝ × ℝ} {r₀ ρ : ℝ}

/-- A column of double points over a smaller disc has only crossings over that disc at its ends. -/
private theorem crossings_mem {r : ℝ} (hab : a ≤ b) (ha : T.IsSliceAt a L) (hb : T.IsSliceAt b L')
    (h : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc a b → q.2 = p.2 → p ≠ q →
      shadowPoint p = shadowPoint q → shadowPoint p ∈ roundDisc c r →
        shadowPoint p ∈ openRoundDisc c r₀) :
    (∀ x, V.crossingPoint x ∈ roundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀) ∧
      ∀ x, V'.crossingPoint x ∈ roundDisc c r → V'.crossingPoint x ∈ openRoundDisc c r₀ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨p, hp, q, hq, hpt, hqt, hne, hsh, hpx⟩ := ha.exists_pair V x
    exact hpx ▸ h p hp q hq (hpt.symm ▸ left_mem_Icc.2 hab) hqt hne hsh (hpx.symm ▸ hx)
  · obtain ⟨p, hp, q, hq, hpt, hqt, hne, hsh, hpx⟩ := hb.exists_pair V' x
    exact hpx ▸ h p hp q hq (hpt.symm ▸ right_mem_Icc.2 hab) hqt hne hsh (hpx.symm ▸ hx)

/-- A Reidemeister move swept out has a column a little larger than its disc, with the crossings
over it in the disc of the move. -/
theorem IsLocalIsotopyPiece.exists_column_of_move (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    {m : ReidemeisterMove D D'} (hm : m.IsDrawnOver V V' (openRoundDisc c r₀)) (hρ : |r₀| < ρ) :
    ∃ r ∈ Ioo |r₀| ρ, T.IsColumn c r a b ∧
      (∀ x, V.crossingPoint x ∈ roundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀) ∧
      ∀ x, V'.crossingPoint x ∈ roundDisc c r → V'.crossingPoint x ∈ openRoundDisc c r₀ := by
  obtain ⟨-, γ, hγ⟩ := h
  have ha := γ.isSliceAt_left
  have hr₀ : r₀ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hm.nonempty
    have : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (0 : ℝ) ^ 2 := hx
    nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2)]
  obtain ⟨r, hr, hcol, hc⟩ := exists_column_of_slices_eq hab hsub
    (ha.isGenericOver_of_drawing V) (hb.isGenericOver_of_drawing V') V
    (fun x => (hm.mem_or_notMem_closure x).imp_right
      fun hx e => hx (roundDisc_subset_closure_openRoundDisc c hr₀ e))
    (fun t ht => by rw [show T.slice t = (γ.link t).image from (γ.isSliceAt t ht).1, hγ t ht]) hρ
  exact ⟨r, hr, hcol, crossings_mem hab.le ha hb hc⟩

/-- The inverse of a Reidemeister move swept out has a column a little larger than its disc, with
the crossings over it in the disc of the move. -/
theorem IsLocalIsotopyPiece.exists_column_of_unmove (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    {m : ReidemeisterMove D' D} (hm : m.IsDrawnOver V' V (openRoundDisc c r₀)) (hρ : |r₀| < ρ) :
    ∃ r ∈ Ioo |r₀| ρ, T.IsColumn c r a b ∧
      (∀ x, V.crossingPoint x ∈ roundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀) ∧
      ∀ x, V'.crossingPoint x ∈ roundDisc c r → V'.crossingPoint x ∈ openRoundDisc c r₀ := by
  obtain ⟨-, γ, hγ⟩ := h
  have ha := γ.isSliceAt_left
  have hr₀ : r₀ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hm.nonempty
    have : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (0 : ℝ) ^ 2 := hx
    nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2)]
  have hend : L'.image \ cylinderOver (openRoundDisc c r₀) =
      L.image \ cylinderOver (openRoundDisc c r₀) := by
    rw [show L'.image = T.slice b from hb.1.symm,
      show T.slice b = (γ.link b).image from (γ.isSliceAt b (right_mem_Icc.2 hab.le)).1,
      hγ b (right_mem_Icc.2 hab.le)]
  obtain ⟨r, hr, hcol, hc⟩ := exists_column_of_slices_eq hab hsub
    (ha.isGenericOver_of_drawing V) (hb.isGenericOver_of_drawing V') V'
    (fun x => (hm.mem_or_notMem_closure x).imp_right
      fun hx e => hx (roundDisc_subset_closure_openRoundDisc c hr₀ e))
    (fun t ht => by
      rw [show T.slice t = (γ.link t).image from (γ.isSliceAt t ht).1, hγ t ht, hend]) hρ
  exact ⟨r, hr, hcol, crossings_mem hab.le ha hb hc⟩

/-- A birth or a death has a column a little larger than its disc, without crossings. -/
theorem IsCirclePiece.exists_column {D : LinkDiagram} {V : D.Drawing L}
    {V' : D.addCircle.Drawing L'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsCirclePiece a b V V') :
    ∃ c r₀, T.IsHandlePiece a b L c r₀ ∧ ∀ ρ, r₀ < ρ → ∃ r ∈ Ioo r₀ ρ, T.IsColumn c r a b ∧
      ∀ x, V.crossingPoint x ∉ roundDisc c r := by
  obtain ⟨hs, c, r₀, hh, hmiss, -, -⟩ := h
  refine ⟨c, r₀, hh, fun ρ hρ => ?_⟩
  obtain ⟨hr₀, hout, -⟩ := id hh
  have habs : |r₀| = r₀ := abs_of_pos hr₀
  have hV : ∀ x, V.crossingPoint x ∉ roundDisc c r₀ := fun x => hmiss _ _
  have hin := PlaneDiagram.openRoundDisc_subset c r₀
  obtain ⟨hga, hgb, t, ht, hL⟩ : T.IsGenericOver a univ ∧ T.IsGenericOver b univ ∧
      ∃ t ∈ Icc a b, T.IsSliceAt t L := by
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    exacts [⟨ha.isGenericOver_of_drawing V, hb.isGenericOver_of_drawing V', a,
        left_mem_Icc.2 hab.le, ha⟩,
      ⟨ha.isGenericOver_of_drawing V', hb.isGenericOver_of_drawing V, b,
        right_mem_Icc.2 hab.le, hb⟩]
  obtain ⟨r, hr, hcol, hc⟩ := exists_column_of_slices_eq hab hsub hga hgb V
    (fun x => .inr (hV x)) hout (habs.symm ▸ hρ)
  refine ⟨r, habs ▸ hr, hcol, fun x hx => hV x (hin ?_)⟩
  obtain ⟨p, hp, q, hq, hpt, hqt, hne, hsh, hpx⟩ := hL.exists_pair V x
  exact hpx ▸ hc p hp q hq (hpt.symm ▸ ht) hqt hne hsh (hpx.symm ▸ hx)

/-- A saddle has a column a little larger than its disc, without crossings. -/
theorem IsSaddlePiece.exists_column {D : LinkDiagram} {band : D.SaddleBand} {V : D.Drawing L}
    {V' : (D.saddle band).Drawing L'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsSaddlePiece a b band V V') :
    ∃ c r₀, T.IsHandlePiece a b L c r₀ ∧ ∀ ρ, r₀ < ρ → ∃ r ∈ Ioo r₀ ρ, T.IsColumn c r a b ∧
      (∀ x, V.crossingPoint x ∉ roundDisc c r) ∧ ∀ x, V'.crossingPoint x ∉ roundDisc c r := by
  obtain ⟨⟨ha, hb⟩, c, r₀, hh, hno, -, -⟩ := h
  refine ⟨c, r₀, hh, fun ρ hρ => ?_⟩
  obtain ⟨hr₀, hout, -⟩ := id hh
  have habs : |r₀| = r₀ := abs_of_pos hr₀
  obtain ⟨r, hr, hcol, hc⟩ := exists_column_of_slices_eq hab hsub
    (ha.isGenericOver_of_drawing V) (hb.isGenericOver_of_drawing V') V
    (fun x => .inr (hno x).1) hout (habs.symm ▸ hρ)
  obtain ⟨h₁, h₂⟩ := crossings_mem (V := V) (V' := V') hab.le ha hb hc
  have hin := PlaneDiagram.openRoundDisc_subset c r₀
  exact ⟨r, habs ▸ hr, hcol,
    fun x hx => (hno x).1 (hin (h₁ x hx)),
    fun x hx => (hno x).2 (hin (h₂ x hx))⟩

end LinkCobordism

end Canon
