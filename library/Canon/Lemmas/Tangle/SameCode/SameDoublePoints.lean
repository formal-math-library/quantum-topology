/-
Two tangles with the same double points are isotopic.
-/
import Canon.Lemmas.Analysis.IdentityOnInterval
import Canon.Lemmas.Diagram.Layout.Held.Forest
import Canon.Lemmas.Diagram.Layout.Held.FreeArcs
import Canon.Lemmas.Diagram.Layout.OfMarking
import Canon.Lemmas.Tangle.SameCode.Layout

/-!
# Tangles with the same double points

Two tangles in one box with the same end points, whose plane diagrams have their double points at
the same places, with the same branches in front and the same signs, are isotopic with fixed end
points.

## Main results

* `TangleB.HasDoublePoints.fixedEndIsotopic`: the two tangles are isotopic.
-/

open Set Filter Topology Diagram Diagram.Layout
open scoped ContDiff

noncomputable section

namespace TangleB

variable {k l : ℕ} {Γ : Type} [Finite Γ] {S R : TangleB k l} {δ ε : ℝ} {upper lower : Γ → Place k l}
  {positive : Γ → Bool}

/-- For every small `δ` the branches of the double points are marks. -/
theorem eventually_areMarks (hmid : ∀ a i, (Sum.elim upper lower a).1 = Sum.inl i →
      (Sum.elim upper lower a).2 ∈ Ioo (0 : ℝ) 1)
    (hinj : ∀ a b, SamePlace (Sum.elim upper lower a) (Sum.elim upper lower b) → a = b) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), AreMarks upper lower δ := by
  have h : ∀ a, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, (Sum.elim upper lower a).1 = Sum.inl i →
      (Sum.elim upper lower a).2 ∈ Ioo δ (1 - δ) := by
    intro a
    by_cases ha : ∃ i, (Sum.elim upper lower a).1 = Sum.inl i
    · obtain ⟨i, hi⟩ := ha
      have h1 := hmid a i hi
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1.1),
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.2 h1.2))] with δ h2 h3 _ _
      exact ⟨h2, by linarith⟩
    · exact .of_forall fun δ i hi => absurd ⟨i, hi⟩ ha
  filter_upwards [eventually_all.2 h, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with δ h1 h2 using ⟨h2.1, h2.2, h1, hinj⟩

/-- The points of the tangle off the end pieces are not held. -/
theorem AreMarks.circlePoint_notMem (hm : AreMarks upper lower δ) {u : Place k l}
    (hu : u.2 ∈ body δ u.1) :
    circlePoint u ∉ (hm.frame positive).held (hm.ghosts positive) := by
  intro h
  obtain ⟨i, t, ht, hs⟩ := (hm.mem_held_iff positive).1 h
  obtain ⟨hc, n, hn⟩ := samePoint_circlePoint_iff.1 hs
  obtain ⟨x, s⟩ := u
  obtain rfl : x = Sum.inl i := hc
  have hu : s ∈ Ioo δ (1 - δ) := hu
  simp only at hn
  have h3 : (n : ℝ) < 0 := by linarith [ht.1, hu.2]
  have h4 : (-1 : ℝ) < n := by linarith [ht.2, hu.1]
  have h3' : n < 0 := by exact_mod_cast h3
  have h4' : -1 < n := by exact_mod_cast h4
  omega

/-- A tangle with a margin fits its held part, with squeezing functions that rest on the
rectangle. -/
theorem HasMargin.heldEnds (hS : S.HasMargin δ) (hm : AreMarks upper lower δ) {θ : Fin 3 → ℝ → ℝ}
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hθ' : ∀ i t, 0 < deriv (θ i) t)
    (hbox : ∀ v h, boxMap θ v h ∈ openBox S.width S.height) (h1 : θ 1 0 = 0) (h2 : θ 2 δ = δ)
    (h3 : θ 2 (S.height - δ) = S.height - δ) :
    S.HeldEnds δ θ ((hm.frame positive).held (hm.ghosts positive)) (S.boxOutside δ) where
  pos := hS.pos
  lt_half := hS.lt.trans (by norm_num)
  contDiff := hθ
  deriv_pos := hθ'
  mem_openBox := hbox
  arc_free i t ht := hm.circlePoint_notMem (u := (Sum.inl i, t)) ht
  arc_held i t ht := by
    have h0 := hS.pos
    refine (hm.mem_held_iff positive).2 ?_
    rcases ht with rfl | rfl
    · refine ⟨i, 1 + t, ⟨by linarith, le_rfl⟩, rfl, -1, ?_⟩
      simp only [circlePoint]
      push_cast
      ring
    · exact ⟨i, 1 - δ, ⟨le_rfl, by linarith⟩, SamePoint.refl _⟩
  circle_free j t := hm.circlePoint_notMem (u := (Sum.inr j, t)) (mem_univ _)
  over_outside i t ht ht' v h he := by
    have h0 := hS.pos
    have hmono : ∀ i, StrictMono (θ i) := fun i => strictMono_of_deriv_pos (hθ' i)
    have key : ∀ (e : Fin k × Bool) τ, 0 ≤ τ → τ ≤ δ →
        boxMap θ v h = S.arc e.1 (if e.2 then 1 - τ else τ) → v ∈ S.boxOutside δ ∧ h = 0 := by
      intro e τ hτ0 hτ he
      rw [hS.ends e τ (by rw [abs_of_nonneg hτ0]; linarith)] at he
      simp only [boxMap, Prod.mk.injEq] at he
      refine ⟨Or.inr ?_, neg_eq_zero.1 ((hmono 1).injective (he.2.1.trans h1.symm))⟩
      have he := he.2.2
      split_ifs at he
      · exact fun h' => not_lt.2 hτ (he ▸ h2 ▸ (hmono 2) h'.1)
      · intro h'
        have := (hmono 2) h'.2
        rw [he, h3] at this
        linarith
    by_cases c1 : t ≤ δ
    · exact key (i, false) t ht.1 c1 he
    · refine key (i, true) (1 - t) (by linarith [ht.2]) ?_ (by simpa using he)
      by_contra c2
      exact ht' ⟨not_le.1 c1, by linarith⟩

/-- The closed diagram of a tangle lifts to the tangle. -/
theorem IsDrawn.isLift (hS : S.HasMargin δ) (hR : R.HasMargin δ) (hE : R.endPoint = S.endPoint)
    (hw : R.width = S.width) (hH : R.height = S.height) {c : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 2)} {z : Fin (k + l) → ℝ → ℝ}
    (hp : R.IsDrawn δ c p z) {θ : Fin 3 → ℝ → ℝ}
    (h0 : ∀ s ∈ Icc (δ / 2) (S.width - δ / 2), θ 0 s = s)
    (h1 : ∀ s ∈ Icc (-1 + δ / 2) (1 - δ / 2), θ 1 s = s)
    (h2 : ∀ s ∈ Icc (δ / 2) (S.height - δ / 2), θ 2 s = s) :
    S.LiftsEnds δ θ p z ∧ S.IsLift δ θ p z R := by
  have hδ := hS.pos
  have hlt := hS.lt
  have key : ∀ x, ∀ t ∈ body (δ / 2) x, liftCurve θ p z x t = R.curve x t := by
    intro x t ht
    have hin := hR.picture_notMem (by linarith) (by linarith) ht
    simp only [boxOutside, outside, mem_ofPred_eq, not_or, not_not, hw, hH] at hin
    have hs := (hR.side x t (body_subset_familyDomain (by linarith) x ht)).2
    rw [liftCurve, (hp.eq_body x t ht).1, (hp.eq_body x t ht).2, boxMap,
      h0 _ (Ioo_subset_Icc_self hin.1), h2 _ (Ioo_subset_Icc_self hin.2), picHeight, neg_neg,
      h1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    rfl
  have hend : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t ∉ Ioo δ (1 - δ) → R.arc i t = S.arc i t := by
    intro i t ht ht'
    refine hS.arc_eq hR hE hH ?_
    by_cases c1 : t ≤ δ
    · exact Or.inl (abs_le.2 ⟨by linarith [ht.1], by linarith⟩)
    · refine Or.inr (abs_le.2 ⟨by linarith [ht.2], ?_⟩)
      by_contra c2
      exact ht' ⟨not_le.1 c1, by linarith⟩
  refine ⟨fun i t ht => ?_, hw, hH, fun i t ht => ?_,
    fun j t => (key (Sum.inr j) t (mem_univ _)).symm⟩
  · have hb : t ∈ Ioo (δ / 2) (1 - δ / 2) := by
      rcases ht with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hn : |t| < 2 * δ ∨ |1 - t| < 2 * δ := by
      rcases ht with rfl | rfl
      · exact Or.inl (by rw [abs_of_pos hδ]; linarith)
      · exact Or.inr (by rw [sub_sub_cancel, abs_of_pos hδ]; linarith)
    have hev : ∀ᶠ u in 𝓝 t, |u| < 2 * δ ∨ |1 - u| < 2 * δ := by
      rcases hn with hn | hn
      · exact ((continuous_abs.tendsto t).eventually (gt_mem_nhds hn)).mono fun _ => Or.inl
      · exact (((continuous_const.sub continuous_id).abs.tendsto t).eventually
          (gt_mem_nhds hn)).mono fun _ => Or.inr
    filter_upwards [isOpen_Ioo.mem_nhds hb, hev] with u hu hu'
    rw [key (Sum.inl i) u hu]
    exact hS.arc_eq hR hE hH (hu'.imp le_of_lt le_of_lt)
  · rw [liftArc]
    split_ifs with h
    · exact (key (Sum.inl i) t ⟨by linarith [h.1], by linarith [h.2]⟩).symm
    · exact hend i t ht h

/-- **Two tangles with the same double points are isotopic.**  The tangles lie in one box, have
standard ends at the same end points, and one list gives the double points of both: their places,
the branches in front and the signs. -/
theorem HasDoublePoints.fixedEndIsotopic (hdS : S.HasDoublePoints upper lower positive)
    (hdR : R.HasDoublePoints upper lower positive)
    (hmid : ∀ a i, (Sum.elim upper lower a).1 = Sum.inl i →
      (Sum.elim upper lower a).2 ∈ Ioo (0 : ℝ) 1)
    (hinj : ∀ a b, SamePlace (Sum.elim upper lower a) (Sum.elim upper lower b) → a = b)
    (hw : R.width = S.width) (hH : R.height = S.height) (hE : R.endPoint = S.endPoint) (hε : 0 < ε)
    (hS : S.HasStandardEnds ε) (hR : R.HasStandardEnds ε) : S.FixedEndIsotopic R := by
  obtain ⟨δ, ⟨⟨⟨hS, hR⟩, hm⟩, hδw⟩, hδH⟩ := ((((hS.eventually_hasMargin hε).and
    (hR.eventually_hasMargin hε)).and (eventually_areMarks hmid hinj)).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds S.width_pos))).and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos S.height_pos))) |>.exists
  have hδ := hS.pos
  have hδ4 := hS.lt
  -- the closed diagrams
  obtain ⟨c, hc⟩ := hS.exists_isClosing
  obtain ⟨p, z, hp⟩ := hS.exists_isDrawn hS rfl rfl hc
  obtain ⟨q, w, hq⟩ := hS.exists_isDrawn hR hE hH hc
  -- the frame with its forest
  obtain ⟨T, hF, hspan⟩ := (hm.frame positive).exists_forestOff (hm.ghosts positive) (by
    rintro x hx y ⟨a, h⟩
    have key : ∀ b : Γ ⊕ Γ, ¬ SamePoint x (circlePoint (Sum.elim upper lower b)) := fun b hb => by
      refine hm.circlePoint_notMem (positive := positive) ?_ (Frame.held_congr hb.symm hx)
      have hmid := hm.mid b
      generalize Sum.elim upper lower b = u at hmid
      obtain ⟨i | j, t⟩ := u
      · exact hmid i rfl
      · exact mem_univ _
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact key (Sum.inl a) h
    · exact key (Sum.inr a) h)
  have hT : ∀ e ∈ T, e ∉ hm.ghosts positive := by
    obtain ⟨m, f, leaf, hmem, -, -, hfree⟩ := hF
    intro e he
    obtain ⟨a, rfl⟩ := (hmem e).1 he
    exact (hfree a).1
  obtain ⟨η, hη, hη'⟩ := ((({ hm.frame positive with tree := T } :
    Frame (k + l)).eventually_isMargin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mul_pos Real.pi_pos hδ)))).exists
  have hlp := hp.isLayoutOff hS hS rfl rfl hc hm hdS hT hη hη'
  have hlq := hq.isLayoutOff hS hR hw hH hc hm hdR hT hη hη'
  have hj := hlp.joinedOff isClosed_outside isPreconnected_compl_outside
    (fun u hu u' hu' => smoothlyJoinedIn_outside hu hu') hlq hF hspan fun x hx => by
      obtain ⟨i, t, ht, hxc, n, hn⟩ := (hm.mem_held_iff positive).1 hx
      filter_upwards [hp.eventually_held hδ ht hxc hn, hq.eventually_held hδ ht hxc hn] with u h1 h2
      rw [h1.1, h2.1]
  -- the squeezing functions
  obtain ⟨θ₀, a1, a2, a3, a4⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_eq_self (lo := 0)
    (a := δ / 2) (b := S.width - δ / 2) (hi := S.width) (by linarith) (by linarith) (by linarith)
  obtain ⟨θ₁, b1, b2, b3, b4⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_eq_self (lo := -1)
    (a := -1 + δ / 2) (b := 1 - δ / 2) (hi := 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨θ₂, c1, c2, c3, c4⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_eq_self (lo := 0)
    (a := δ / 2) (b := S.height - δ / 2) (hi := S.height) (by linarith) (by linarith) (by linarith)
  have hheld := hS.heldEnds hm (positive := positive) (θ := ![θ₀, θ₁, θ₂])
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun v h => ⟨(a4 _).1, (a4 _).2, (b4 _).1, (b4 _).2, (c4 _).1, (c4 _).2⟩)
    (b3 0 ⟨by linarith, by linarith⟩) (c3 δ ⟨by linarith, by linarith⟩)
    (c3 (S.height - δ) ⟨by linarith, by linarith⟩)
  have hliftS := hp.isLift hS hS rfl rfl rfl (θ := ![θ₀, θ₁, θ₂]) a3 b3 c3
  have hliftR := hq.isLift hS hR hE hw hH (θ := ![θ₀, θ₁, θ₂]) a3 b3 c3
  exact hheld.fixedEndIsotopic hj hliftS.1 hliftS.2 hliftR.2

end TangleB
