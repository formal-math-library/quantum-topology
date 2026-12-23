/-
The surgery at a band disc whose frontier gaps are inward.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Inward
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Count

/-!
# The surgery at a band disc under a facing sheet

Take away the two sheets at each gap along the rim of a band disc with inward frontier, and glue
them to one another at the frontier. This removes pairs of opposite signs. The disc and the sheet
facing it are then one component of the folded surface: the disc is connected through the sides
that it keeps, and the sheet reaches a fold, as otherwise it would be a surface by itself.

## Main definitions

* `PatternedComplex.Pattern.IsFacingSheet.pairPerm`, `foldPerm`: the pairs and the gluing.

## Main results

* `PatternedComplex.Pattern.IsFacingSheet.isPairRemoval`, `exists_fold`: the surgery.
* `PatternedComplex.Pattern.IsFacingSheet.flagSetoid_iff`: the disc and the sheet are a component.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I u : Point P.count → Prop}

/-- Points at one gap are paired alike. -/
theorem isPaired_congr {p q : Point P.count} (e : P.upperGap s p = P.upperGap s q) :
    P.IsPaired s A I p ↔ P.IsPaired s A I q := by
  unfold IsPaired
  rw [e]

/-- Points at one gap are folded alike. -/
theorem isFolded_congr {p q : Point P.count} (e : P.upperGap s p = P.upperGap s q) :
    P.IsFolded s A I p ↔ P.IsFolded s A I q := by
  unfold IsFolded
  rw [e]

namespace IsCutBandDisc

variable (h : P.IsCutBandDisc s A I)
include h

omit h in
/-- A point of the disc that is not folded has its side kept. -/
theorem side_of_not_isFolded {p : Point P.count} (hp : A p) (hf : ¬ P.IsFolded s A I p) : I p :=
  by_contra fun hI => hf ⟨p, rfl, Or.inl ⟨hp, hI⟩⟩

/-- In the disc the pairs are the points of the rim. -/
theorem isCutRim_of_isPaired (hs : P.IsCoorientation s) {p : Point P.count} (hp : A p)
    (hf : P.IsPaired s A I p) : P.IsCutRim A I p := by
  obtain ⟨f, hf, hf'⟩ := hf
  by_cases e : p = f
  · rwa [e]
  · exact h.isCutRim_of_facing hs hf' hp e hf.symm

/-- The ends of a fold are folds. -/
theorem isFolded_arc (hs : P.IsCoorientation s) (p : Point P.count) :
    P.IsFolded s A I (P.arc p) ↔ P.IsFolded s A I p := by
  have one : ∀ p, P.IsFolded s A I p → P.IsFolded s A I (P.arc p) := fun p hp => by
    have hst := h.isStrip_of_isFolded hs hp
    obtain ⟨f, hf, hf'⟩ := hp
    refine ⟨P.arc f, ?_, hf'.imp h.frontier_arc fun e => ?_⟩
    · rw [upperGap_arc hs (hf.symm ▸ hst), upperGap_arc hs hst, hf]
    · rw [← P.arc_gluePoint]
      exact h.frontier_arc e
  exact ⟨fun e => P.arc_arc p ▸ one _ e, one p⟩

end IsCutBandDisc

namespace IsFacingSheet

variable (h : P.IsFacingSheet s A I u)
include h

/-- Mates at pairs are the two sheets of one gap. -/
theorem upperMate_mate {p : Point P.count} (hp : P.IsPaired s A I p) :
    P.upperMate s (P.upperMate s p) = p :=
  upperMate_upperMate (IsCutBandDisc.isInwardGap_of_isPaired h.coorientation h.inward hp)

omit h in
open Classical in
/-- The pairs of the surgery: the two sheets at each gap along the rim. -/
noncomputable def pairPerm (h : P.IsFacingSheet s A I u) : Perm (Point P.count) :=
  let f : Point P.count → Point P.count := fun p =>
    if P.IsPaired s A I p then P.upperMate s p else p
  have hf : Function.Involutive f := fun p => by
    by_cases hp : P.IsPaired s A I p
    · have hp' := (isPaired_congr (h.upperMate_paired hp).1).2 hp
      simp only [f, if_pos hp, if_pos hp', h.upperMate_mate hp]
    · simp only [f, if_neg hp]
  hf.toPerm f

omit h in
open Classical in
/-- The gluing of the surgery: to the mate at the frontier. -/
noncomputable def foldPerm (h : P.IsFacingSheet s A I u) : Perm (Point P.count) :=
  let f : Point P.count → Point P.count := fun p =>
    if P.IsFolded s A I p then P.upperMate s p else P.gluePoint p
  have hf : Function.Involutive f := fun p => by
    by_cases hp : P.IsFolded s A I p
    · have hp' := (isFolded_congr (h.upperMate_paired hp.isPaired).1).2 hp
      simp only [f, if_pos hp, if_pos hp', h.upperMate_mate hp.isPaired]
    · have hp' := mt (IsCutBandDisc.isFolded_gluePoint h.coorientation p).1 hp
      simp only [f, if_neg hp, if_neg hp', P.gluePoint_gluePoint]
  hf.toPerm f

/-- The pair of a point along the rim. -/
theorem pairPerm_of_isPaired {p : Point P.count} (hp : P.IsPaired s A I p) :
    h.pairPerm p = P.upperMate s p :=
  if_pos hp

/-- The points left in place are the others. -/
theorem pairPerm_eq_self_iff (p : Point P.count) : h.pairPerm p = p ↔ ¬ P.IsPaired s A I p :=
  ⟨fun e hp => (h.upperMate_paired hp).2.1 ((h.pairPerm_of_isPaired hp).symm.trans e),
    fun hp => if_neg hp⟩

/-- Pairing twice does nothing. -/
theorem pairPerm_pairPerm (p : Point P.count) : h.pairPerm (h.pairPerm p) = p :=
  h.pairPerm.symm_apply_apply p

/-- A pair is at one gap. -/
theorem upperGap_pairPerm (p : Point P.count) :
    P.upperGap s (h.pairPerm p) = P.upperGap s p := by
  by_cases hp : P.IsPaired s A I p
  · rw [h.pairPerm_of_isPaired hp]
    exact (h.upperMate_paired hp).1
  · rw [(h.pairPerm_eq_self_iff p).2 hp]

/-- A pair is on one dart. -/
theorem fst_pairPerm (p : Point P.count) : (h.pairPerm p).1 = p.1 := by
  by_cases hp : P.IsPaired s A I p
  · rw [h.pairPerm_of_isPaired hp]
    exact (h.upperMate_paired hp).2.2.2.1
  · rw [(h.pairPerm_eq_self_iff p).2 hp]

/-- Pairs have opposite signs. -/
theorem sign_pairPerm (p : Point P.count) (hp : h.pairPerm p ≠ p) :
    s (h.pairPerm p) = !s p := by
  have hp' := not_not.1 (mt (h.pairPerm_eq_self_iff p).2 hp)
  rw [h.pairPerm_of_isPaired hp']
  exact (h.upperMate_paired hp').2.2.1

/-- At the frontier the gluing is the pairing. -/
theorem foldPerm_of_isFolded {p : Point P.count} (hp : P.IsFolded s A I p) :
    h.foldPerm p = h.pairPerm p := by
  rw [h.pairPerm_of_isPaired hp.isPaired]
  exact if_pos hp

/-- Elsewhere it is that of the surface. -/
theorem foldPerm_of_not {p : Point P.count} (hp : ¬ P.IsFolded s A I p) :
    h.foldPerm p = P.gluePoint p :=
  if_neg hp

/-- The pairs are seen from the other sides of the edges. -/
theorem pairPerm_flipPoint (p : Point P.count) :
    h.pairPerm (P.flipPoint p) = P.flipPoint (h.pairPerm p) := by
  have hf := IsCutBandDisc.isPaired_flipPoint (A := A) (I := I) h.coorientation p
  by_cases hp : P.IsPaired s A I p
  · obtain ⟨h1, h2, -, -, -⟩ := h.upperMate_paired hp
    rw [h.pairPerm_of_isPaired hp, h.pairPerm_of_isPaired (hf.2 hp)]
    refine ((h.upperMate_paired (hf.2 hp)).2.2.2.2 _ ?_ fun e => h2 (P.flipPoint.injective e)).symm
    rw [upperGap_flipPoint h.coorientation, upperGap_flipPoint h.coorientation, h1]
  · rw [(h.pairPerm_eq_self_iff p).2 hp, (h.pairPerm_eq_self_iff _).2 (mt hf.1 hp)]

/-- The pairs are seen from the glued regions. -/
theorem pairPerm_gluePoint (p : Point P.count) :
    h.pairPerm (P.gluePoint p) = P.gluePoint (h.pairPerm p) := by
  have hg := IsCutBandDisc.isPaired_gluePoint (A := A) (I := I) h.coorientation p
  by_cases hp : P.IsPaired s A I p
  · rw [h.pairPerm_of_isPaired hp, h.pairPerm_of_isPaired (hg.2 hp), h.upperMate_gluePoint hp]
  · rw [(h.pairPerm_eq_self_iff p).2 hp, (h.pairPerm_eq_self_iff _).2 (mt hg.1 hp)]

/-- The gluing follows the pairs. -/
theorem pairPerm_foldPerm (p : Point P.count) :
    h.pairPerm (h.foldPerm p) = h.foldPerm (h.pairPerm p) := by
  have hc := isFolded_congr (A := A) (I := I) (h.upperGap_pairPerm p)
  by_cases hp : P.IsFolded s A I p
  · rw [h.foldPerm_of_isFolded hp, h.foldPerm_of_isFolded (hc.2 hp)]
  · rw [h.foldPerm_of_not hp, h.foldPerm_of_not (mt hc.1 hp), h.pairPerm_gluePoint]

/-- The gluing follows the arcs. -/
theorem arc_foldPerm (p : Point P.count) : P.arc (h.foldPerm p) = h.foldPerm (P.arc p) := by
  have ha := h.disc.isFolded_arc h.coorientation p
  by_cases hp : P.IsFolded s A I p
  · have hst := h.disc.isStrip_of_isFolded h.coorientation hp
    obtain ⟨h1, h2, -, -, -⟩ := h.upperMate_paired hp.isPaired
    rw [h.foldPerm_of_isFolded hp, h.foldPerm_of_isFolded (ha.2 hp),
      h.pairPerm_of_isPaired hp.isPaired, h.pairPerm_of_isPaired (ha.2 hp).isPaired]
    refine (h.upperMate_paired (ha.2 hp).isPaired).2.2.2.2 _ ?_ fun e => h2 (P.arc.injective e)
    rw [upperGap_arc h.coorientation (h1.symm ▸ hst), upperGap_arc h.coorientation hst, h1]
  · rw [h.foldPerm_of_not hp, h.foldPerm_of_not (mt ha.1 hp), P.arc_gluePoint]

/-- The sheet goes on across the sides that are not folded. -/
theorem sheet_gluePoint_iff {p : Point P.count} (hp : ¬ P.IsFolded s A I p) :
    u (P.gluePoint p) ↔ u p :=
  h.glue p fun ⟨f, _, hf, hf'⟩ => hp ⟨f, hf, hf'⟩

/-- Pairing exchanges the disc and the sheet. -/
theorem mem_pairPerm_iff {p : Point P.count} (hp : P.IsPaired s A I p) :
    (A (h.pairPerm p) ↔ u p) ∧ (u (h.pairPerm p) ↔ A p) := by
  obtain ⟨h1, h2, -, -, -⟩ := h.upperMate_paired hp
  rw [h.pairPerm_of_isPaired hp]
  exact ⟨(h.facing _ p ((isPaired_congr h1).2 hp) h2.symm h1.symm).symm,
    h.facing p _ hp h2 h1⟩

/-- The disc and the sheet are kept by the pairing. -/
theorem or_pairPerm_iff (p : Point P.count) :
    (A (h.pairPerm p) ∨ u (h.pairPerm p)) ↔ (A p ∨ u p) := by
  by_cases hp : P.IsPaired s A I p
  · rw [(h.mem_pairPerm_iff hp).1, (h.mem_pairPerm_iff hp).2, or_comm]
  · rw [(h.pairPerm_eq_self_iff p).2 hp]

/-- The disc and the sheet are kept by the gluing. -/
theorem or_foldPerm_iff (p : Point P.count) :
    (A (h.foldPerm p) ∨ u (h.foldPerm p)) ↔ (A p ∨ u p) := by
  by_cases hp : P.IsFolded s A I p
  · rw [h.foldPerm_of_isFolded hp, h.or_pairPerm_iff]
  · rw [h.foldPerm_of_not hp, h.disc.mem_gluePoint_iff hp, h.sheet_gluePoint_iff hp]

/-- **The surgery removes pairs.** -/
theorem isPairRemoval (hA : IsArcSystem P.arc) :
    IsPairRemoval P.count_flip P.arc h.pairPerm h.foldPerm where
  count_eq_zero_of_cap := P.count_eq_zero_of_cap
  isArcSystem := hA
  pair_pair := h.pairPerm_pairPerm
  fst_pair := h.fst_pairPerm
  adjacent p hne := by
    have hp := not_not.1 (mt (h.pairPerm_eq_self_iff p).2 hne)
    rw [h.pairPerm_of_isPaired hp]
    exact (upperMate_spec
      (IsCutBandDisc.isInwardGap_of_isPaired h.coorientation h.inward hp)).2.2.2.2.1
  pair_flip := h.pairPerm_flipPoint
  glue_glue p := h.foldPerm.symm_apply_apply p
  arc_glue := h.arc_foldPerm
  pair_glue := h.pairPerm_foldPerm
  fst_glue p := by
    by_cases hp : P.IsFolded s A I p
    · exact Or.inl ⟨fun e => (h.pairPerm_eq_self_iff p).1 e hp.isPaired,
        h.foldPerm_of_isFolded hp⟩
    · exact Or.inr (by rw [h.foldPerm_of_not hp, fst_gluePoint])
  glue_eq_self p hk := by
    by_cases hp : P.IsFolded s A I p
    · exact Or.inl ⟨fun e => (h.pairPerm_eq_self_iff p).1 e hp.isPaired,
        h.foldPerm_of_isFolded hp⟩
    · exact Or.inr (by rw [h.foldPerm_of_not hp, P.gluePoint_eq_self hk])
  antitone p q hp hq hk he hlt := by
    rw [h.foldPerm_of_not fun e => (h.pairPerm_eq_self_iff p).1 hp e.isPaired,
      h.foldPerm_of_not fun e => (h.pairPerm_eq_self_iff q).1 hq e.isPaired,
      P.val_gluePoint hk, P.val_gluePoint (by rwa [← he])]
    have := q.2.2
    have : P.count q.1 = P.count p.1 := congrArg P.count he.symm
    omega

/-- **Every pair reaches a fold round its edge.** -/
theorem exists_fold (p : Point P.count) (hp : h.pairPerm p ≠ p) :
    ∃ y, circleSetoid P.flipPoint h.foldPerm p y ∧ h.foldPerm y = h.pairPerm y := by
  obtain ⟨f, hf, a, ha, haA, haI⟩ := not_not.1 (mt (h.pairPerm_eq_self_iff p).2 hp)
  let T : Point P.count → Prop := fun v => ∀ r, P.upperGap s r = P.upperGap s v →
    ∃ y, circleSetoid P.flipPoint h.foldPerm r y ∧ h.foldPerm y = h.pairPerm y
  have hflip : ∀ v, T v → T (P.flipPoint v) := fun v hv r hr => by
    obtain ⟨y, hy, hy'⟩ := hv (P.flipPoint r) (by
      rw [upperGap_flipPoint h.coorientation, hr, upperGap_flipPoint h.coorientation,
        flipGap_flipGap])
    exact ⟨y, Setoid.trans' _ (circleSetoid_left _ _ r) hy, hy'⟩
  have hglue : ∀ v, T v → T (P.gluePoint v) := fun v hv r hr => by
    by_cases hr' : P.IsFolded s A I r
    · exact ⟨r, Setoid.refl' _ r, h.foldPerm_of_isFolded hr'⟩
    · obtain ⟨y, hy, hy'⟩ := hv (P.gluePoint r) (by
        rw [upperGap_gluePoint_congr h.coorientation hr, P.gluePoint_gluePoint])
      refine ⟨y, Setoid.trans' _ ?_ hy, hy'⟩
      rw [← h.foldPerm_of_not hr']
      exact circleSetoid_right _ _ r
  have key : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker T := circleSetoid_le
    (fun v => propext ⟨hflip v, fun e => P.flipPoint_flipPoint v ▸ hflip _ e⟩)
    fun v => propext ⟨hglue v, fun e => P.gluePoint_gluePoint v ▸ hglue _ e⟩
  have hTa : T a := fun r hr =>
    ⟨r, Setoid.refl' _ r, h.foldPerm_of_isFolded ⟨a, hr.symm, Or.inl ⟨haA, haI⟩⟩⟩
  exact cast (key ha).symm hTa p hf.symm

/-- **The pattern left is two-sided.** -/
theorem isCoorientation_pattern (hA : IsArcSystem P.arc) :
    (h.isPairRemoval hA).pattern.IsCoorientation
      (s ∘ oldPoint fun p => h.pairPerm p = p) where
  flip q := (congrArg s ((h.isPairRemoval hA).oldPoint_flipPoint q)).trans (h.coorientation.flip _)
  arc q := (congrArg s ((h.isPairRemoval hA).oldPoint_arc q)).trans
    ((h.isPairRemoval hA).sign_otherEnd h.coorientation.arc h.sign_pairPerm
      (partEquiv (fun p => h.pairPerm p = p) q))
  glue q hq := by
    refine (congrArg s ((h.isPairRemoval hA).oldPoint_gluePoint q)).trans ?_
    rw [h.foldPerm_of_not fun e =>
      (h.pairPerm_eq_self_iff _).1 (keep_oldPoint (fun p => h.pairPerm p = p) q) e.isPaired]
    exact h.coorientation.glue _ hq

/-- **The disc and the sheet are one component of the folded surface.** -/
theorem flagSetoid_iff (hconn : P.IsConnected) {x : Point P.count} (hx : A x ∨ u x)
    (y : Point P.count) :
    flagSetoid P.arc P.flipPoint h.foldPerm x y ↔ (A y ∨ u y) := by
  set S := flagSetoid P.arc P.flipPoint h.foldPerm with hS
  have hle : S ≤ Setoid.ker fun v => A v ∨ u v := flagSetoid_le
    (fun v => propext (or_congr (h.disc.arc v).symm (h.arc v).symm))
    (fun v => propext (or_congr (h.disc.flip v).symm (h.flip v).symm))
    fun v => propext (h.or_foldPerm_iff v).symm
  refine ⟨fun e => cast (hle e) hx, fun hy => ?_⟩
  obtain ⟨a, ha, haI⟩ := h.disc.exists_frontier
  suffices ∀ v, A v ∨ u v → S a v from Setoid.trans' S (Setoid.symm' S (this x hx)) (this y hy)
  have hdisc : ∀ b, A b → S a b := fun b hb => by
    suffices ∀ v w, Relation.EqvGen (fun v w => A v ∧
        (w = P.arc v ∨ w = P.flipPoint v ∨ w = P.pieceGlue I v)) v w → S v w from
      this a b (h.disc.connected a b ha hb)
    intro v w hvw
    induction hvw with
    | rel v w e =>
      obtain ⟨hv, rfl | rfl | rfl⟩ := e
      · exact flagSetoid_apply₀ _ _ _ v
      · exact flagSetoid_apply₁ _ _ _ v
      · by_cases hI : I v
        · rw [pieceGlue, if_pos hI,
            ← h.foldPerm_of_not fun e => h.disc.not_side_of_isFolded h.coorientation hv e hI]
          exact flagSetoid_apply₂ _ _ _ v
        · rw [pieceGlue, if_neg hI]
    | refl v => exact Setoid.refl' S v
    | symm _ _ _ ih => exact Setoid.symm' S ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' S ih ih'
  let R : Point P.count → Prop := fun v => (A v ∨ u v) ∧ ¬ S a v
  have hstep : ∀ {v w}, S v w → R v → R w := fun e ⟨e₁, e₂⟩ =>
    ⟨cast (hle e) e₁, fun e' => e₂ (Setoid.trans' S e' (Setoid.symm' S e))⟩
  have hfree : ∀ v, R v → ¬ P.IsFolded s A I v := fun v ⟨hv, hn⟩ hf => by
    rcases hv with hv | hv
    · exact hn (hdisc v hv)
    · refine hn (Setoid.trans' S (hdisc _ ((h.mem_pairPerm_iff hf.isPaired).1.2 hv)) ?_)
      rw [← h.foldPerm_of_isFolded hf]
      exact Setoid.symm' S (flagSetoid_apply₂ _ _ _ v)
  have hRg : ∀ v, R v → R (P.gluePoint v) := fun v hv => by
    have := hstep (flagSetoid_apply₂ P.arc P.flipPoint h.foldPerm v) hv
    rwa [h.foldPerm_of_not (hfree v hv)] at this
  intro v hv
  by_contra hn
  suffices ∀ p q, Relation.EqvGen
      (fun p q => q = P.arc p ∨ q = P.flipPoint p ∨ q = P.gluePoint p) p q → (R p ↔ R q) from
    ((this v a (hconn v a)).1 ⟨hv, hn⟩).2 (Setoid.refl' S a)
  intro p q hpq
  induction hpq with
  | rel p q e =>
    rcases e with rfl | rfl | rfl
    · exact ⟨hstep (flagSetoid_apply₀ _ _ _ p),
        hstep (Setoid.symm' S (flagSetoid_apply₀ _ _ _ p))⟩
    · exact ⟨hstep (flagSetoid_apply₁ _ _ _ p),
        hstep (Setoid.symm' S (flagSetoid_apply₁ _ _ _ p))⟩
    · exact ⟨hRg p, fun e => P.gluePoint_gluePoint p ▸ hRg _ e⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end IsFacingSheet

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
