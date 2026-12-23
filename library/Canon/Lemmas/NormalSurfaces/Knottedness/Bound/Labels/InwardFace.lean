/-
A flow at an inward gap gives a signed face of the surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Flow
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FlowFace
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FaceMap
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.InwardFlags

/-!
# Signed faces beside inward gaps

The flags of the two sheets beside a component of inward gaps go to the points of the surface, and
the flow of a labelling pulls back to a flow that changes its sign with the sheet. When a surgery
at the component costs more than it saves — four times its Euler characteristic is more than twice
its lake segments less lake strips, plus its marked segments — a flow that is not zero has a signed
face. Having one sign, the face has no flag at a gap without strip, where the sheets meet: so it is
a signed face of the surface.

## Main definitions

* `Pattern.sheetPoint`: the point of a sheet beside an inward gap.

## Main results

* `Pattern.IsLabelling.labelDefect_eq_zero_of_inward`: without signed faces beside
  inward gaps, no defect at them.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {P : C.Pattern} {s ℓ : Point P.count → Bool} {x₀ : Place P.count}

/-- An inward gap has points on both sides. -/
theorem IsInwardGap.pos_lt {x : Place P.count} (h : P.IsInwardGap s x) :
    0 < x.2.1 ∧ x.2.1 < P.count x.1 := by
  obtain ⟨p, q, hp, hq, -, -⟩ := h
  obtain ⟨h₁, h₂⟩ := (P.gapBefore_eq_iff).1 hq
  have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
  simp only [Point.place, Fin.val_succ] at this
  have : P.count q.1 = P.count x.1 := congrArg P.count h₁
  have := q.2.2
  omega

variable (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)

/-- The point of a sheet beside a gap: below it for `true`, above it for `false`. -/
def sheetPoint (φ : P.InwardGaps s x₀ × Bool) : Point P.count :=
  if φ.2 then ⟨φ.1.1.1, ⟨φ.1.1.2.1 - 1, by
      have := (φ.1.isInwardGap hs hx₀).pos_lt; omega⟩⟩
  else ⟨φ.1.1.1, ⟨φ.1.1.2.1, ((φ.1.isInwardGap hs hx₀).pos_lt).2⟩⟩

/-- The point of a sheet lies on the dart of the gap. -/
theorem fst_sheetPoint (φ : P.InwardGaps s x₀ × Bool) :
    (sheetPoint hs hx₀ φ).1 = φ.1.1.1 := by
  obtain ⟨x, i⟩ := φ
  cases i <;> rfl

/-- The sheets turn their upper sides to the gap. -/
theorem sheetPoint_spec (φ : P.InwardGaps s x₀ × Bool) :
    s (sheetPoint hs hx₀ φ) = φ.2 ∧ P.upperGap s (sheetPoint hs hx₀ φ) = φ.1.1 := by
  obtain ⟨x, i⟩ := φ
  have hpos := (x.isInwardGap hs hx₀).pos_lt
  obtain ⟨p, q, hp, hq, hsp, hsq⟩ := x.isInwardGap hs hx₀
  obtain ⟨hq₁, hq₂⟩ := (P.gapBefore_eq_iff).1 hq
  have hp₂ := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
  simp only [Point.place, Fin.val_succ] at hp₂
  cases i
  · rw [show sheetPoint hs hx₀ (x, false) = q from Point.ext_val hq₁.symm hq₂.symm]
    exact ⟨hsq, (upperGap_of_down hsq).trans hq⟩
  · rw [show sheetPoint hs hx₀ (x, true) = p from
      Point.ext_val (congrArg Sigma.fst hp).symm (show x.1.2.1 - 1 = p.2.1 by omega)]
    exact ⟨hsp, (upperGap_of_up hsp).trans hp⟩

/-- A sheet is told by its point. -/
theorem sheetPoint_injective : Function.Injective (sheetPoint hs hx₀) := fun φ ψ e =>
  Prod.ext (Subtype.ext ((sheetPoint_spec hs hx₀ φ).2.symm.trans
    ((congrArg (P.upperGap s) e).trans (sheetPoint_spec hs hx₀ ψ).2)))
    ((sheetPoint_spec hs hx₀ φ).1.symm.trans ((congrArg s e).trans (sheetPoint_spec hs hx₀ ψ).1))

/-- A point that turns its upper side to a gap of the component is the point of a sheet. -/
theorem eq_sheetPoint {p : Point P.count} {x : P.InwardGaps s x₀}
    (h : P.upperGap s p = x.1) : p = sheetPoint hs hx₀ (x, s p) := by
  have hd : p.1 = x.1.1 := (fst_upperGap p).symm.trans (congrArg Sigma.fst h)
  refine Point.ext_val (hd.trans (fst_sheetPoint hs hx₀ (x, s p)).symm) ?_
  have h₂ := congrArg (fun y : Place P.count => (y.2 : ℕ)) h
  cases hsp : s p
  · rw [upperGap_of_down hsp] at h₂
    simpa [gapBefore, sheetPoint] using h₂
  · rw [upperGap_of_up hsp] at h₂
    simp only [Point.place, Fin.val_succ] at h₂
    show p.2.1 = x.1.2.1 - 1
    omega

/-- Round the edge the point is seen from the other side. -/
theorem sheetPoint_turn (φ : P.InwardGaps s x₀ × Bool) :
    sheetPoint hs hx₀ (sheetTurn hs hx₀ φ) = P.flipPoint (sheetPoint hs hx₀ φ) := by
  obtain ⟨h₁, h₂⟩ := sheetPoint_spec hs hx₀ φ
  have h := eq_sheetPoint hs hx₀ (p := P.flipPoint (sheetPoint hs hx₀ φ))
    (x := gapFlip hs hx₀ φ.1) (by rw [upperGap_flipPoint hs, h₂]; rfl)
  rw [hs.flip, h₁] at h
  exact h.symm

/-- Across the gluing the point is seen from the glued region. -/
theorem sheetPoint_glue (φ : P.InwardGaps s x₀ × Bool) :
    sheetPoint hs hx₀ (sheetGlue hs hx₀ φ) = P.gluePoint (sheetPoint hs hx₀ φ) := by
  obtain ⟨h₁, h₂⟩ := sheetPoint_spec hs hx₀ φ
  by_cases hk : C.kind φ.1.1.1 = .glued
  · have hk' : C.kind (sheetPoint hs hx₀ φ).1 = .glued := by rw [fst_sheetPoint, hk]
    have h := eq_sheetPoint hs hx₀ (p := P.gluePoint (sheetPoint hs hx₀ φ))
      (x := gapGlue hs hx₀ φ.1)
      (by rw [upperGap_gluePoint hs hk', h₂, coe_gapGlue hs hx₀ hk])
    rw [hs.glue _ hk', h₁] at h
    rw [sheetGlue_of_ne hs hx₀ fun e => (gapGlue_eq_self_iff hs hx₀ _).1 e hk]
    exact h.symm
  · rw [(sheetGlue_eq_self_iff hs hx₀).2 (gapGlue_of_not hs hx₀ hk),
      P.gluePoint_eq_self (by rwa [fst_sheetPoint])]

/-- Across a strip the sheet follows the arc. -/
theorem sheetPoint_end {φ : P.InwardGaps s x₀ × Bool} (hst : P.IsStrip φ.1.1) :
    sheetPoint hs hx₀ (sheetEnd hs hx₀ φ) = P.arc (sheetPoint hs hx₀ φ) := by
  obtain ⟨h₁, h₂⟩ := sheetPoint_spec hs hx₀ φ
  have h := eq_sheetPoint hs hx₀ (p := P.arc (sheetPoint hs hx₀ φ)) (x := gapMate hs hx₀ φ.1)
    (by rw [upperGap_arc hs (by rwa [h₂]), h₂, coe_gapMate hs hx₀ hst])
  rw [hs.arc, h₁] at h
  exact h.symm

/-- The two sheets at a gap. -/
def sheetSwap (φ : P.InwardGaps s x₀ × Bool) : P.InwardGaps s x₀ × Bool :=
  (φ.1, !φ.2)

/-- The flow at a sheet. -/
theorem labelFlow_sheetPoint (φ : P.InwardGaps s x₀ × Bool) :
    P.labelFlow s ℓ (sheetPoint hs hx₀ φ) =
      if C.kind φ.1.1.1 = .glued then sideSign φ.2 * P.labelDefect ℓ φ.1.1 else 0 := by
  obtain ⟨h₁, h₂⟩ := sheetPoint_spec hs hx₀ φ
  rw [labelFlow, fst_sheetPoint, h₁, h₂]

/-- The other sheet has the opposite flow. -/
theorem labelFlow_sheetSwap (φ : P.InwardGaps s x₀ × Bool) :
    P.labelFlow s ℓ (sheetPoint hs hx₀ (sheetSwap φ)) =
      -P.labelFlow s ℓ (sheetPoint hs hx₀ φ) := by
  rw [labelFlow_sheetPoint, labelFlow_sheetPoint]
  simp only [sheetSwap, sideSign_not]
  split <;> ring

variable (hA : IsArcSystem P.arc)

include hA in
/-- The flow pulled back to the sheets is a flow. -/
theorem IsLabelling.isFlowOn_sheets (h : P.IsLabelling ℓ) :
    IsFlowOn (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀)
      (fun φ => P.labelFlow s ℓ (sheetPoint hs hx₀ φ))
      (fun φ => P.labelLevel s ℓ (sheetPoint hs hx₀ φ)) where
  apply₀ φ := by
    by_cases hst : P.IsStrip φ.1.1
    · simp only [sheetPoint_end hs hx₀ hst, (h.isFlowOn hA hs).apply₀]
    · have e : sheetEnd hs hx₀ φ = sheetSwap φ :=
        Prod.ext (gapMate_of_not hs hx₀ hst) rfl
      simp only [e]
      rw [labelFlow_sheetSwap, labelFlow_sheetPoint]
      split
      next hk => rw [h.labelDefect_eq_zero hA hst hk]; ring
      next => rfl
  corner φ := by simp only [sheetPoint_turn, (h.isFlowOn hA hs).corner]
  jump φ hφ := by
    simp only [sheetPoint_glue]
    refine (h.isFlowOn hA hs).jump _ fun e => hφ (sheetPoint_injective hs hx₀ ?_)
    rw [sheetPoint_glue, e]
  nonneg φ hφ := by
    refine (h.isFlowOn hA hs).nonneg _ ?_
    rw [← sheetPoint_glue, hφ]

/-- Changing the sheet commutes with the changes. -/
theorem sheetSwap_comm (φ : P.InwardGaps s x₀ × Bool) :
    sheetSwap (sheetEnd hs hx₀ φ) = sheetEnd hs hx₀ (sheetSwap φ) ∧
      sheetSwap (sheetTurn hs hx₀ φ) = sheetTurn hs hx₀ (sheetSwap φ) ∧
      sheetSwap (sheetGlue hs hx₀ φ) = sheetGlue hs hx₀ (sheetSwap φ) := by
  refine ⟨rfl, rfl, ?_⟩
  by_cases h : gapGlue hs hx₀ φ.1 = φ.1
  · rw [(sheetGlue_eq_self_iff hs hx₀).2 h,
      (sheetGlue_eq_self_iff hs hx₀ (φ := sheetSwap φ)).2 h]
  · rw [sheetGlue_of_ne hs hx₀ h, sheetGlue_of_ne hs hx₀ (φ := sheetSwap φ) h]
    rfl

include hs hx₀ in
/-- The sheets are connected, the surface being so. -/
theorem isConnected_sheets (hconn : P.IsConnected) :
    FlagSurface.IsConnected (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀) := by
  classical
  set rel := flagSetoid (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀)
  by_cases hall : ∀ x : P.InwardGaps s x₀, P.IsStrip x.1
  · -- all strips: the sheets are all of the surface
    intro φ ψ
    let R : Setoid (Point P.count) := Setoid.ker fun p => ∃ χ, rel φ χ ∧ sheetPoint hs hx₀ χ = p
    have step : ∀ (r : Perm (P.InwardGaps s x₀ × Bool)) (r' : Perm (Point P.count)),
        (∀ χ, rel χ (r χ)) → (∀ χ, sheetPoint hs hx₀ (r χ) = r' (sheetPoint hs hx₀ χ)) →
        (∀ p, r' (r' p) = p) → ∀ p, R p (r' p) := by
      intro r r' hr hr' hinv p
      have aux : ∀ p, (∃ χ, rel φ χ ∧ sheetPoint hs hx₀ χ = p) →
          ∃ χ, rel φ χ ∧ sheetPoint hs hx₀ χ = r' p := by
        rintro _ ⟨χ, hχ, rfl⟩
        exact ⟨r χ, Setoid.trans' _ hχ (hr χ), hr' χ⟩
      exact propext ⟨aux p, fun h => hinv p ▸ aux _ h⟩
    have hle : ∀ {p q}, Relation.EqvGen
        (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q → R p q := by
      intro p q hpq
      induction hpq with
      | rel p q e =>
        rcases e with rfl | rfl | rfl
        · exact step _ _ (flagSetoid_apply₀ _ _ _)
            (fun χ => sheetPoint_end hs hx₀ (hall χ.1)) P.arc_arc p
        · exact step _ _ (flagSetoid_apply₁ _ _ _) (sheetPoint_turn hs hx₀)
            P.flipPoint_flipPoint p
        · exact step _ _ (flagSetoid_apply₂ _ _ _) (sheetPoint_glue hs hx₀)
            P.gluePoint_gluePoint p
      | refl p => exact Setoid.refl' _ p
      | symm _ _ _ ih => exact Setoid.symm' _ ih
      | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    obtain ⟨χ, hχ, e⟩ := cast (hle (hconn (sheetPoint hs hx₀ φ) (sheetPoint hs hx₀ ψ)))
      ⟨φ, Setoid.refl' _ _, rfl⟩
    exact sheetPoint_injective hs hx₀ e ▸ hχ
  · -- at a gap without strip the sheets meet
    simp only [not_forall] at hall
    obtain ⟨z, hz⟩ := hall
    have hswap : ∀ φ ψ, rel φ ψ → rel (sheetSwap φ) (sheetSwap ψ) := by
      intro φ ψ h
      have hle : rel ≤ Setoid.comap sheetSwap rel := flagSetoid_le
        (fun χ => show rel _ _ from (sheetSwap_comm hs hx₀ χ).1 ▸ flagSetoid_apply₀ _ _ _ _)
        (fun χ => show rel _ _ from (sheetSwap_comm hs hx₀ χ).2.1 ▸ flagSetoid_apply₁ _ _ _ _)
        fun χ => show rel _ _ from (sheetSwap_comm hs hx₀ χ).2.2 ▸ flagSetoid_apply₂ _ _ _ _
      exact hle h
    have hzz : rel (z, false) (z, true) := by
      have := flagSetoid_apply₀ (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀)
        ((z, false) : P.InwardGaps s x₀ × Bool)
      rwa [sheetEnd_apply, gapMate_of_not hs hx₀ hz] at this
    have hbase : ∀ x, ∀ i, rel (z, false) (x, i) := by
      have key : ∀ x, ∃ i, rel (z, false) (x, i) := fun x => by
        refine Gaps.forall_of_connected (flagSetoid_gaps hs hx₀)
          (P := fun x => ∃ i, rel (z, false) (x, i)) ?_ ?_ ?_ ⟨false, Setoid.refl' _ _⟩ x
        · intro x
          exact ⟨fun ⟨i, h⟩ => ⟨!i, Setoid.trans' _ h (by
            have := flagSetoid_apply₁ (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀)
              ((gapFlip hs hx₀ x, i) : P.InwardGaps s x₀ × Bool)
            rwa [sheetTurn_apply, show gapFlip hs hx₀ (gapFlip hs hx₀ x) = x from
              (gapFlip hs hx₀).symm_apply_apply x] at this)⟩,
            fun ⟨i, h⟩ => ⟨!i, Setoid.trans' _ h (flagSetoid_apply₁ _ _ _ (x, i))⟩⟩
        · intro x
          exact ⟨fun ⟨i, h⟩ => ⟨!i, Setoid.trans' _ h (by
            have := flagSetoid_apply₀ (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀)
              ((gapMate hs hx₀ x, i) : P.InwardGaps s x₀ × Bool)
            rwa [sheetEnd_apply, show gapMate hs hx₀ (gapMate hs hx₀ x) = x from
              (gapMate hs hx₀).symm_apply_apply x] at this)⟩,
            fun ⟨i, h⟩ => ⟨!i, Setoid.trans' _ h (flagSetoid_apply₀ _ _ _ (x, i))⟩⟩
        · intro x
          by_cases hx : gapGlue hs hx₀ x = x
          · rw [hx]
          · have hlink : ∀ i, rel (x, i) (gapGlue hs hx₀ x, !i) := fun i => by
              have := flagSetoid_apply₂ (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀)
                ((x, i) : P.InwardGaps s x₀ × Bool)
              rwa [sheetGlue_of_ne hs hx₀ (φ := (x, i)) hx] at this
            exact ⟨fun ⟨i, h⟩ => ⟨!i, Setoid.trans' _ h (Setoid.symm' _ (by
              simpa using hlink (!i)))⟩,
              fun ⟨i, h⟩ => ⟨!i, Setoid.trans' _ h (hlink i)⟩⟩
      intro x i
      obtain ⟨j, hj⟩ := key x
      by_cases hij : j = i
      · exact hij ▸ hj
      · have := Setoid.trans' _ hzz (hswap _ _ hj)
        rwa [show sheetSwap (x, j) = (x, i) from Prod.ext rfl (by cases i <;> cases j <;> simp_all
          [sheetSwap])] at this
    intro φ ψ
    exact Setoid.trans' _ (Setoid.symm' _ (hbase φ.1 φ.2)) (hbase ψ.1 ψ.2)

include hA in
/-- **Without signed faces beside inward gaps there is no defect at them**, when four times the
Euler characteristic of each component is more than twice its lake segments less lake strips,
plus its marked segments. -/
theorem IsLabelling.labelDefect_eq_zero_of_inward (h : P.IsLabelling ℓ)
    (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hK : ∀ x₀ (hx₀ : P.IsInwardGap s x₀),
      2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) + markedSegmentCount hs hx₀ <
        4 * gapEuler hs hx₀)
    (hno : ∀ p₀, (∀ q, flagSetoid P.arc P.flipPoint
        (cutPerm P.gluePoint P.gluePoint_gluePoint (P.labelFlow s ℓ)) p₀ q →
          P.IsInwardGap s (P.upperGap s q)) →
      ¬ IsSignedFace P.arc P.flipPoint P.gluePoint P.gluePoint_gluePoint
        (P.labelFlow s ℓ) (fun p => C.mark p.1 = true) p₀)
    {x : Place P.count} (hx : P.IsInwardGap s x) (hk : C.kind x.1 = .glued) :
    P.labelDefect ℓ x = 0 := by
  classical
  by_contra hne
  have hK := hK x hx
  have hB := isBorderedSurface_sheets hs hx hA
  have hf := h.isFlowOn_sheets hs hx hA
  have hχ := two_mul_eulerChar_sheets hs hx hA
  set c := fun φ : P.InwardGaps s x × Bool => P.labelFlow s ℓ (sheetPoint hs hx φ) with hc
  have hc₀ : ∃ φ, c φ ≠ 0 := by
    refine ⟨(⟨x, Setoid.refl' _ x⟩, true), ?_⟩
    simp only [hc, labelFlow_sheetPoint, if_pos hk, sideSign, if_true]
    simpa using hne
  have hbd : ∀ φ, sheetGlue hs hx φ = φ → c φ = 0 := fun φ e => by
    simp only [hc, labelFlow_sheetPoint]
    exact if_neg ((gapGlue_eq_self_iff hs hx φ.1).1 ((sheetGlue_eq_self_iff hs hx).1 e))
  have he : Nat.card {v : Quotient (circleSetoid (sheetTurn hs hx) (sheetGlue hs hx)) //
      (∃ φ, Quotient.mk _ φ = v ∧ sheetGlue hs hx φ = φ ∧ c φ = 0) ∧
        ∃ φ, Quotient.mk _ φ = v ∧ sheetGlue hs hx φ = φ ∧ c φ ≠ 0} ≤ 0 := by
    refine (Nat.card_eq_zero.2 (Or.inl ⟨?_⟩)).le
    rintro ⟨v, -, φ, -, e₁, e₂⟩
    exact e₂ (hbd φ e₁)
  have hM : Nat.card {v : Quotient (circleSetoid (sheetTurn hs hx) (sheetGlue hs hx)) //
      ∃ φ, Quotient.mk _ φ = v ∧ sheetGlue hs hx φ = φ ∧ c φ = 0 ∧ C.mark φ.1.1.1 = true} ≤
      2 * markedSegmentCount hs hx := by
    refine le_trans ?_ (card_marked_sheets_le hs hx)
    exact Nat.card_le_card_of_injective
      (Subtype.map id fun v ⟨φ, e, e₁, _, e₂⟩ => ⟨φ, e, e₁, e₂⟩)
      (Subtype.map_injective _ Function.injective_id)
  have hM' : Nat.card {v : Quotient (circleSetoid (sheetTurn hs hx) (sheetGlue hs hx)) //
      ∃ φ, Quotient.mk _ φ = v ∧ sheetGlue hs hx φ = φ ∧ c φ = 0 ∧ C.mark φ.1.1.1 = true} ≤ 3 := by
    by_cases hfix : ∃ φ, sheetGlue hs hx φ = φ
    · have := hB.eulerChar_le_one (isConnected_sheets hs hx hconn) hfix.choose_spec
      omega
    · refine (Nat.card_eq_zero.2 (Or.inl ⟨?_⟩)).le.trans (Nat.zero_le _)
      rintro ⟨v, φ, -, e, -⟩
      exact hfix ⟨φ, e⟩
  obtain ⟨φ₀, hface⟩ := hf.exists_isSignedFace hB (isConnected_sheets hs hx hconn) hc₀ he hM'
    (Or.inr ⟨by omega, le_rfl⟩)
  set r := cutPerm (sheetGlue hs hx) hB.invol₂ c
  set rel := flagSetoid (sheetEnd hs hx) (sheetTurn hs hx) r
  -- a face of one sign has no gap without strip
  have hstrip : ∀ φ, rel φ₀ φ → P.IsStrip φ.1.1 := by
    intro φ hφ
    by_contra hst
    have hself : rel φ (sheetSwap φ) := by
      rw [← show sheetEnd hs hx φ = sheetSwap φ from Prod.ext (gapMate_of_not hs hx hst) rfl]
      exact flagSetoid_apply₀ _ _ _ _
    have hle : rel ≤ Setoid.comap sheetSwap rel := flagSetoid_le
      (fun χ => show rel _ _ from (sheetSwap_comm hs hx χ).1 ▸ flagSetoid_apply₀ _ _ _ _)
      (fun χ => show rel _ _ from (sheetSwap_comm hs hx χ).2.1 ▸ flagSetoid_apply₁ _ _ _ _)
      fun χ => show rel (sheetSwap χ) (sheetSwap (r χ)) from by
        have e : sheetSwap (r χ) = r (sheetSwap χ) := by
          simp only [r, cutPerm_apply, ← (sheetSwap_comm hs hx χ).2.2, hc, labelFlow_sheetSwap,
            neg_eq_zero]
          split <;> rfl
        rw [e]
        exact flagSetoid_apply₂ _ _ _ _
    obtain ⟨χ, hχ, hχ₀⟩ := hface.exists_ne
    have hχ' : rel φ₀ (sheetSwap χ) :=
      Setoid.trans' _ hφ (Setoid.trans' _ hself
        (hle (Setoid.trans' _ (Setoid.symm' _ hφ) hχ)))
    have hneg : c (sheetSwap χ) = -c χ := labelFlow_sheetSwap hs hx χ
    rcases hface.sign with hsign | hsign
    · have := hsign χ hχ
      have := hsign _ hχ'
      omega
    · have := hsign χ hχ
      have := hsign _ hχ'
      omega
  have hcut : ∀ φ, rel φ₀ φ → sheetPoint hs hx (r φ) =
      cutPerm P.gluePoint P.gluePoint_gluePoint (P.labelFlow s ℓ) (sheetPoint hs hx φ) :=
    fun φ _ => by
      simp only [r, cutPerm_apply, ← sheetPoint_glue, hc]
      rw [apply_ite (sheetPoint hs hx)]
  have hend : ∀ φ, rel φ₀ φ → sheetPoint hs hx (sheetEnd hs hx φ) =
      P.arc (sheetPoint hs hx φ) := fun φ hφ => sheetPoint_end hs hx (hstrip φ hφ)
  have hturn : ∀ φ, rel φ₀ φ → sheetPoint hs hx (sheetTurn hs hx φ) =
      P.flipPoint (sheetPoint hs hx φ) := fun φ _ => sheetPoint_turn hs hx φ
  refine hno _ (fun q hq => ?_) (hface.map (sheetPoint hs hx) hend hturn hcut
    (fun φ ψ _ _ e => sheetPoint_injective hs hx e) (fun φ _ e => ?_) (fun φ _ => Iff.rfl)
    (fun φ _ _ e => by rwa [fst_sheetPoint] at e) hface.sign)
  · obtain ⟨φ, -, rfl⟩ := exists_preimage_of_flagSetoid hend hturn hcut hq
    rw [(sheetPoint_spec hs hx φ).2]
    exact φ.1.isInwardGap hs hx
  · exact sheetPoint_injective hs hx ((sheetPoint_glue hs hx φ).trans e)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
