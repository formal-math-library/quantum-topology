import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Loops

/-!
# A link cut at a crossing

Cutting at the two branches of a crossing leaves two arcs, from each branch to the branch that
comes next, and the components that miss the crossing. In the oriented smoothing an arc that
arrives on one branch goes on along the other, round a corner in a quadrant of the chart at the
crossing.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon

namespace Link

variable (L : Link) (p : Bool → Fin L.numComponents × ℝ)

/-- The branch on which the arc that leaves on `b` comes back to the crossing. -/
def endBranch (b : Bool) : Bool := if (p b).1 = (p (!b)).1 then !b else b

/-- The arcs from the crossing to itself, and the components that miss it. -/
abbrev Piece := {k : Fin L.numComponents // ∀ b, (p b).1 ≠ k} ⊕ Bool

variable {L p}

/-- The point `a` further on from the start of a piece. -/
def piecePoint (β : L.Piece p) (a : ℝ) : Fin L.numComponents × ℝ :=
  Sum.elim (fun k => (k.1, a)) (fun b => ((p b).1, (p b).2 + a)) β

/-- The parameter length of a piece. -/
def pieceLength : L.Piece p → ℝ :=
  Sum.elim (fun _ => 1) fun b => circleGap (p b).2 (p (L.endBranch p b)).2

/-- The piece that follows in the oriented smoothing. -/
def pieceNext : L.Piece p → L.Piece p := Sum.map id fun b => !L.endBranch p b

/-- An arc ends on the component on which it starts. -/
lemma endBranch_fst (b : Bool) : (p (L.endBranch p b)).1 = (p b).1 := by
  unfold endBranch
  split_ifs with h
  exacts [h.symm, rfl]

/-- Going on along the other branch twice leads back to the start. -/
lemma endBranch_not_endBranch (b : Bool) : L.endBranch p (!L.endBranch p b) = !b := by
  by_cases h : (p b).1 = (p (!b)).1
  · simp [endBranch, h]
  · simp [endBranch, h, Ne.symm h]

/-- The next piece is an involution. -/
lemma pieceNext_involutive : Involutive (pieceNext : L.Piece p → L.Piece p) := by
  rintro (k | b) <;> simp [pieceNext, endBranch_not_endBranch]

/-- Pieces have positive length. -/
lemma pieceLength_pos (β : L.Piece p) : 0 < pieceLength β := by
  cases β
  exacts [one_pos, circleGap_pos _ _]

/-- Pieces are no longer than a full turn. -/
lemma pieceLength_le_one (β : L.Piece p) : pieceLength β ≤ 1 := by
  cases β
  exacts [le_rfl, circleGap_le_one _ _]

/-- An arc ends on its end branch, up to whole turns. -/
lemma exists_start_add_pieceLength (b : Bool) :
    ∃ k : ℤ, (p b).2 + pieceLength (.inr b : L.Piece p) = (p (L.endBranch p b)).2 + k :=
  exists_add_circleGap _ _

/-- The end of an arc is the start of the branch on which it arrives. -/
lemma sameParam_piecePoint_end (b : Bool) (x : ℝ) :
    SameParam (piecePoint (.inr (L.endBranch p b) : L.Piece p) x)
      (piecePoint (.inr b : L.Piece p) (pieceLength (.inr b : L.Piece p) + x)) := by
  obtain ⟨k, hk⟩ := exists_start_add_pieceLength (L := L) (p := p) b
  exact ⟨endBranch_fst b, k, by simp only [piecePoint, Sum.elim_inr]; linarith⟩

section Decomposition

variable (hne : ¬SameParam (p true) (p false))

include hne in
/-- The two arcs of a component through both branches make up one turn. -/
lemma pieceLength_of_fst_eq {b : Bool} (h : (p b).1 = (p (!b)).1) :
    pieceLength (.inr b : L.Piece p) + pieceLength (.inr (!b) : L.Piece p) = 1 := by
  have hb : ¬ ∃ k : ℤ, (p b).2 = (p (!b)).2 + k := fun ⟨k, hk⟩ => hne (by
    cases b
    exacts [⟨h.symm, k, hk⟩, SameParam.symm ⟨h.symm, k, hk⟩])
  simp [pieceLength, endBranch, h, circleGap_swap hb]

include hne in
/-- Every parameter of the link lies on a piece. -/
lemma exists_piecePoint (q : Fin L.numComponents × ℝ) :
    ∃ β : L.Piece p, ∃ a ∈ Ico 0 (pieceLength β), SameParam (piecePoint β a) q := by
  by_cases hk : ∀ b, (p b).1 ≠ q.1
  · exact ⟨.inl ⟨q.1, hk⟩, Int.fract q.2, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      L.sameParam_fract' q⟩
  simp only [not_forall, not_not] at hk
  obtain ⟨b, hb⟩ := hk
  have hq : SameParam ((p b).1, (p b).2 + Int.fract (q.2 - (p b).2)) q :=
    ⟨hb, ⌊q.2 - (p b).2⌋, by linarith [Int.fract_add_floor (q.2 - (p b).2)]⟩
  rcases lt_or_ge (Int.fract (q.2 - (p b).2)) (pieceLength (.inr b : L.Piece p)) with h | h
  · exact ⟨.inr b, _, ⟨Int.fract_nonneg _, h⟩, hq⟩
  · have hbb : (p b).1 = (p (!b)).1 := by
      by_contra hbb
      simp [pieceLength, endBranch, hbb] at h
      linarith [Int.fract_lt_one (q.2 - (p b).2)]
    refine ⟨.inr (!b), Int.fract (q.2 - (p b).2) - pieceLength (.inr b : L.Piece p),
      ⟨by linarith, ?_⟩, SameParam.trans ?_ hq⟩
    · linarith [pieceLength_of_fst_eq hne hbb, Int.fract_lt_one (q.2 - (p b).2)]
    · have := sameParam_piecePoint_end (L := L) (p := p) b
        (Int.fract (q.2 - (p b).2) - pieceLength (.inr b : L.Piece p))
      rw [add_sub_cancel, show L.endBranch p b = !b from if_pos hbb] at this
      exact this

include hne in
/-- A parameter of the link lies on one piece only. -/
lemma piecePoint_injective {β β' : L.Piece p} {a a' : ℝ} (ha : a ∈ Ico 0 (pieceLength β))
    (ha' : a' ∈ Ico 0 (pieceLength β')) (h : SameParam (piecePoint β a) (piecePoint β' a')) :
    β = β' ∧ a = a' := by
  have hfr : ∀ x y : ℝ, x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → (∃ k : ℤ, y = x + k) → x = y := by
    rintro x y hx hy ⟨k, hk⟩
    rw [← Int.fract_eq_self.2 hx, ← Int.fract_eq_self.2 hy, hk, Int.fract_add_intCast]
  have hlt : ∀ {β : L.Piece p} {a}, a ∈ Ico 0 (pieceLength β) → a ∈ Ico (0 : ℝ) 1 :=
    fun {β} _ ha => ⟨ha.1, ha.2.trans_le (pieceLength_le_one β)⟩
  obtain ⟨h₁, k, hk⟩ := h
  rcases β with i | b <;> rcases β' with i' | b' <;>
    simp only [piecePoint, Sum.elim_inl, Sum.elim_inr] at h₁ hk
  · exact ⟨congrArg Sum.inl (Subtype.ext h₁), hfr a a' (hlt ha) (hlt ha') ⟨k, hk⟩⟩
  · exact absurd h₁.symm (i.2 b')
  · exact absurd h₁ (i'.2 b)
  · by_cases hb : b' = b
    · subst hb
      exact ⟨rfl, hfr a a' (hlt ha) (hlt ha') ⟨k, by linarith⟩⟩
    exfalso
    obtain rfl : b' = !b := Bool.eq_not.2 hb
    have hl := pieceLength_of_fst_eq hne h₁
    obtain ⟨m, hm⟩ := exists_start_add_pieceLength (L := L) (p := p) b
    rw [show L.endBranch p b = !b from if_pos h₁] at hm
    have := hfr a (pieceLength (.inr b : L.Piece p) + a') (hlt ha)
      ⟨by linarith [pieceLength_pos (.inr b : L.Piece p), ha'.1], by linarith [ha'.2]⟩
      ⟨k + m, by push_cast; linarith⟩
    linarith [ha.2, ha'.1]

end Decomposition

/-- The data of a smoothing at the crossing with branches `p`: a square of radius `radius` in
which the chart is good, and the profile of the corners. -/
structure CornerData (L : Link) (p : Bool → Fin L.numComponents × ℝ) where
  /-- Half the side of the square. -/
  radius : ℝ
  /-- The first chart coordinate along the incoming branch, as a function of the sum of both. -/
  profile : ℝ → ℝ
  /-- A step from `0` to `1` inside the square. -/
  step : ℝ → ℝ
  radius_pos : 0 < radius
  radius_lt : ∀ b : Bool, 4 * radius < pieceLength (.inr b : L.Piece p)
  not_sameParam : ¬SameParam (p true) (p false)
  meet : L.shadow (p true).1 (p true).2 = L.shadow (p false).1 (p false).2
  contDiff_profile : ContDiff ℝ ∞ profile
  contDiff_step : ContDiff ℝ ∞ step
  profile_zero : profile 0 < 0
  profile_le : ∀ x, profile x ≤ 0 ∧ profile x ≤ x ∧
    (|x| ≤ radius → -radius ≤ profile x ∧ x - radius ≤ profile x)
  profile_left : ∀ x, x ≤ -radius → profile x = x ∧ step x = 0
  profile_right : ∀ x, radius ≤ x → profile x = 0 ∧ step x = 1
  injOn : InjOn (L.crossingChart (p true) (p false))
    (Icc (-radius) radius ×ˢ Icc (-radius) radius)
  transverse : ∀ u ∈ Icc (-radius) radius ×ˢ Icc (-radius) radius,
    planeCross (deriv (L.shadow (p true).1) ((p true).2 + u.1))
      (deriv (L.shadow (p false).1) ((p false).2 + u.2)) ≠ 0
  axes : ∀ u ∈ Icc (-radius) radius ×ˢ Icc (-radius) radius, ∀ r : Fin L.numComponents × ℝ,
    L.shadow r.1 r.2 = L.crossingChart (p true) (p false) u →
      u.2 = 0 ∧ SameParam r ((p true).1, (p true).2 + u.1) ∨
        u.1 = 0 ∧ SameParam r ((p false).1, (p false).2 + u.2)

/-- Every crossing of a link in general position can be smoothed. -/
theorem IsGeneric.nonempty_cornerData (hL : L.IsGeneric)
    (hne : ¬SameParam (p true) (p false))
    (hmeet : L.shadow (p true).1 (p true).2 = L.shadow (p false).1 (p false).2) :
    Nonempty (CornerData L p) := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b : Bool,
      4 * ε < pieceLength (.inr b : L.Piece p) := by
    refine eventually_all.2 fun b => Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      (by simpa using pieceLength_pos (.inr b : L.Piece p))
  obtain ⟨ε, ⟨⟨hinj, hdet, haxes⟩, hlt⟩, hε : 0 < ε⟩ :=
    (((hL.eventually_crossingChart hne hmeet).and hsmall).and self_mem_nhdsWithin).exists
  obtain ⟨A, ρ, hA, hρ, h0, hle, hl, hr⟩ := exists_cornerProfile hε
  exact ⟨⟨ε, A, ρ, hε, hlt, hne, hmeet, hA, hρ, h0, hle, hl, hr, hinj, hdet, haxes⟩⟩

namespace CornerData

variable (K : CornerData L p)

/-- The corner that arrives on the branch `!b` and leaves on `b`. -/
def corner (b : Bool) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  L.curve (p (!b)).1 ((p (!b)).2 + K.profile x) + L.curve (p b).1 ((p b).2 + (x - K.profile x)) -
    ((1 - K.step x) • L.curve (p b).1 (p b).2 + K.step x • L.curve (p (!b)).1 (p (!b)).2)

/-- The curve of a piece after the smoothing. -/
def pieceCurve (β : L.Piece p) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun k => L.curve k.1) (fun b x =>
    if x < pieceLength (.inr b : L.Piece p) / 2 then K.corner b x
    else K.corner (!L.endBranch p b) (x - pieceLength (.inr b : L.Piece p))) β

/-- The chart coordinates of a corner. -/
def coord (b : Bool) (x : ℝ) : ℝ × ℝ :=
  if b then (x - K.profile x, K.profile x) else (K.profile x, x - K.profile x)

/-- After the square a corner runs along the branch on which it leaves. -/
lemma corner_right {b : Bool} {x : ℝ} (h : K.radius ≤ x) :
    K.corner b x = L.curve (p b).1 ((p b).2 + x) := by
  simp [corner, K.profile_right x h]

/-- Before the square a corner runs along the branch on which it arrives. -/
lemma corner_left {b : Bool} {x : ℝ} (h : x ≤ -K.radius) :
    K.corner b x = L.curve (p (!b)).1 ((p (!b)).2 + x) := by
  simp [corner, K.profile_left x h]

/-- Corners are smooth. -/
lemma contDiff_corner (b : Bool) : ContDiff ℝ ∞ (K.corner b) := by
  have := K.contDiff_profile
  have := K.contDiff_step
  exact (((L.smooth _).comp (contDiff_const.add K.contDiff_profile)).add
    ((L.smooth _).comp (contDiff_const.add (contDiff_id.sub K.contDiff_profile)))).sub
    (((contDiff_const.sub K.contDiff_step).smul contDiff_const).add
      (K.contDiff_step.smul contDiff_const))

/-- Inside the square the chart coordinates of a corner stay in the square. -/
lemma coord_mem {b : Bool} {x : ℝ} (h : |x| ≤ K.radius) :
    K.coord b x ∈ Icc (-K.radius) K.radius ×ˢ Icc (-K.radius) K.radius := by
  obtain ⟨h₁, h₂, h₃⟩ := K.profile_le x
  obtain ⟨h₃, h₄⟩ := h₃ h
  have hr := K.radius_pos
  cases b <;> simp [coord] <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end CornerData

end Link

end Canon
