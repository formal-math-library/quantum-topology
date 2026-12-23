import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Crossings
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.DehnHom

/-!
# The Dehn homomorphism in the charts of a knot in standard position

For a link in standard position over its crossings the square charts serve as the charts of the
homomorphism of a Dehn labelling: each open quadrant of a square has the label of its face, and
the points over a square at heights strictly between `-1` and `1` lie between the two strands.

## Main results

* `Canon.StateSurface.Crossings.exists_dehnHom`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.StateSurface.Crossings

open LinkDiagram.Visits (quarterSlot)

variable {D : LinkDiagram} {L : Link} (X : Crossings D L) (c : Fin D.numCrossings)

/-- The coordinates of the frame at a crossing, from those of the square. -/
def frameCoord (u : ℝ × ℝ) : ℝ × ℝ :=
  (X.time (c, true) + D.realSign c * (X.radius * u.1), X.time (c, false) + -(X.radius * u.2))

/-- The sign of a crossing as an integer and as a real number agree. -/
lemma sign_cast : (D.sign c : ℝ) = D.realSign c := by
  cases h : D.isPositive c <;> simp [LinkDiagram.sign, LinkDiagram.realSign, h]

/-- The sign of a crossing squares to one. -/
lemma realSign_mul_self : D.realSign c * D.realSign c = 1 := by
  unfold LinkDiagram.realSign; split_ifs <;> norm_num

/-- The square chart is the frame in other coordinates. -/
lemma scaledChart_eq (u : ℝ × ℝ) :
    X.toVisits.scaledChart X.radius c u = (X.crossFrame c).map (X.frameCoord c u) := by
  simp only [LinkDiagram.Visits.scaledChart, Link.crossingChart, PlaneFrame.map,
    LinkDiagram.Visits.crossFrame, frameCoord, sign_cast]
  rw [← X.meets c]

/-- The coordinates over the open square. -/
def box : Set (ℝ × ℝ) :=
  Ioo (X.time (c, true) - 3 * X.radius) (X.time (c, true) + 3 * X.radius) ×ˢ
    Ioo (X.time (c, false) - 3 * X.radius) (X.time (c, false) + 3 * X.radius)

/-- A point of the open square has coordinates in the box. -/
lemma frameCoord_mem {u : ℝ × ℝ} (hu : u ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3) :
    X.frameCoord c u ∈ X.box c := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have := X.radius_pos
  simp only [frameCoord, box, mem_prod, mem_Ioo, LinkDiagram.realSign]
  split_ifs <;> exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

/-- Every point of the box comes from the open square. -/
lemma exists_frameCoord {x : ℝ × ℝ} (hx : x ∈ X.box c) :
    ∃ u ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3, X.frameCoord c u = x := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have hr := X.radius_pos
  refine ⟨(D.realSign c * (x.1 - X.time (c, true)) / X.radius,
    -(x.2 - X.time (c, false)) / X.radius), ?_, ?_⟩
  · simp only [mem_prod, mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr, LinkDiagram.realSign]
    split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp only [frameCoord]
    refine Prod.ext ?_ ?_
    · rw [mul_div_cancel₀ _ hr.ne', ← mul_assoc, realSign_mul_self c]
      ring
    · field_simp
      ring

/-- The frame is injective on the box. -/
lemma injOn_map : InjOn (X.crossFrame c).map (X.box c) := by
  intro x hx y hy h
  obtain ⟨u, hu, rfl⟩ := X.exists_frameCoord c hx
  obtain ⟨v, hv, rfl⟩ := X.exists_frameCoord c hy
  rw [← X.scaledChart_eq, ← X.scaledChart_eq] at h
  rw [X.injOn_chart c (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hv) h]

/-- The square as a chart at the crossing. -/
def crossChart : X.toVisits.CrossChart c where
  chart :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((X.injOn_map c).toPartialEquiv _ _)
      ((X.crossFrame c).contDiff_map.continuous.continuousOn)
      (by
        have hbox : IsOpen (X.box c) := isOpen_Ioo.prod isOpen_Ioo
        refine IsOpenMap.of_nhds_le fun x => ?_
        obtain ⟨x, hx⟩ := x
        obtain ⟨u, hu, rfl⟩ := X.exists_frameCoord c hx
        have hne : Link.planeCross (deriv (X.crossFrame c).fst (X.frameCoord c u).1)
            (deriv (X.crossFrame c).snd (X.frameCoord c u).2) ≠ 0 := by
          have := X.cross_ne c u (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu)
          rw [sign_cast] at this
          exact this
        have hd : HasStrictFDerivAt (X.crossFrame c).map
            ((X.crossFrame c).mapDerivEquiv (X.frameCoord c u) hne : ℝ × ℝ →L[ℝ] ℝ × ℝ)
            (X.frameCoord c u) :=
          (X.crossFrame c).contDiff_map.contDiffAt.hasStrictFDerivAt'
            ((X.crossFrame c).hasFDerivAt_map _) (by simp)
        change 𝓝 ((X.crossFrame c).map (X.frameCoord c u)) ≤ _
        have e : Filter.map Subtype.val (𝓝 (⟨_, hx⟩ : X.box c)) = 𝓝 (X.frameCoord c u) :=
          (map_nhds_subtype_val _).trans (nhdsWithin_eq_nhds.2 (hbox.mem_nhds hx))
        rw [← hd.map_nhds_eq_of_equiv, ← e, Filter.map_map]
        exact le_rfl)
      (isOpen_Ioo.prod isOpen_Ioo)
  coe_chart := rfl
  center_mem := by
    change _ ∈ X.box c
    have := X.radius_pos
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  shadow_eq x hx j v h := by
    obtain ⟨u, hu, rfl⟩ := X.exists_frameCoord c (show x ∈ X.box c from hx)
    change L.shadow j v = (X.crossFrame c).map _ at h
    rw [← X.scaledChart_eq] at h
    rcases X.meets_chart c u (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu) (j, v) h with
      ⟨h0, hj, k, hk⟩ | ⟨h0, hj, k, hk⟩
    · simp only [sign_cast] at hk
      exact .inl ⟨by simp [frameCoord, h0], hj, -k, by
        simp only [frameCoord, LinkDiagram.Visits.time]; push_cast; linarith⟩
    · simp only at hk
      exact .inr ⟨by simp [frameCoord, h0], hj, -k, by
        simp only [frameCoord, LinkDiagram.Visits.time]; push_cast; linarith⟩

/-- A point of the complement over a point of the open square at a height strictly between `-1`
and `1` lies between the strands, and the coordinates of its chart are those of that point. -/
theorem mem_between {q : ↥L.complement} {u : ℝ × ℝ}
    (hu : u ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3)
    (hq : groundPoint q.1 = X.toVisits.scaledChart X.radius c u) (hz : |q.1 2| < 1) :
    q ∈ (X.crossChart c).between ∧ (X.crossChart c).coord q = X.frameCoord c u := by
  have hmem : X.frameCoord c u ∈ (X.crossChart c).chart.source := X.frameCoord_mem c hu
  have hq' : groundPoint q.1 = (X.crossChart c).chart (X.frameCoord c u) :=
    hq.trans (X.scaledChart_eq c u)
  have hcoord : (X.crossChart c).coord q = X.frameCoord c u := by
    rw [LinkDiagram.Visits.CrossChart.coord, hq', OpenPartialHomeomorph.left_inv _ hmem]
  have hr := X.radius_pos
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  refine ⟨⟨hq' ▸ (X.crossChart c).chart.map_source hmem, ?_, ?_⟩, hcoord⟩ <;> rw [hcoord]
  · have := X.height_visit c false (-(X.radius * u.2)) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
    simp only [Bool.false_eq_true, if_false] at this
    simp only [frameCoord, LinkDiagram.Visits.comp, LinkDiagram.Visits.time, this]
    exact hz1
  · have := X.height_visit c true (D.realSign c * (X.radius * u.1))
      (abs_le.2 (by unfold LinkDiagram.realSign; split_ifs <;> constructor <;> nlinarith))
    simp only [if_true] at this
    simp only [frameCoord, LinkDiagram.Visits.comp, LinkDiagram.Visits.time, this]
    exact hz2

variable {G : Type*}

/-- Each open quadrant of a square has the label of the face with that corner. -/
theorem faceLabel_scaledChart {R : Fin D.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
    (hφ : X.toVisits.IsFaceLabel R φ) {u : ℝ × ℝ} (hu : u ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3)
    (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0) :
    φ (X.toVisits.scaledChart X.radius c u) =
      R (c, quarterSlot (decide (0 < u.1)) (decide (u.2 < 0))) := by
  obtain ⟨η, hη, hquart⟩ := hφ.quarter c
  have hr := X.radius_pos
  let S : Set (ℝ × ℝ) := {v | v ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 ∧ 0 < u.1 * v.1 ∧ 0 < u.2 * v.2}
  have hS : IsPreconnected S :=
    (((convex_Ioo (-3 : ℝ) 3).prod (convex_Ioo (-3 : ℝ) 3)).inter
      ((convex_halfSpace_gt (f := fun v : ℝ × ℝ => u.1 * v.1)
        ⟨fun a b => mul_add _ _ _, fun a b => by simp; ring⟩ 0).inter
      (convex_halfSpace_gt (f := fun v : ℝ × ℝ => u.2 * v.2)
        ⟨fun a b => mul_add _ _ _, fun a b => by simp; ring⟩ 0))).isPreconnected
  have hcont : Continuous fun v : ℝ × ℝ => X.toVisits.scaledChart X.radius c v := by
    simp only [X.scaledChart_eq]
    exact (X.crossFrame c).contDiff_map.continuous.comp (by unfold frameCoord; fun_prop)
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hconst : IsLocallyConstant fun v : S => φ (X.toVisits.scaledChart X.radius c v.1) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v =>
      (hcont.comp continuous_subtype_val).continuousAt.eventually (hφ.eventually_eq _ ?_)
    intro j t ht
    rcases X.meets_chart c v.1 (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self v.2.1) (j, t) ht
      with ⟨h, -⟩ | ⟨h, -⟩
    · simpa [h] using v.2.2.2
    · simpa [h] using v.2.2.1
  -- a point of the same quadrant close to the crossing
  set s := min 1 (η / (4 * X.radius))
  have hs : 0 < s := lt_min one_pos (by positivity)
  have hsη : 3 * (X.radius * s) < η := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * X.radius)).1
      (min_le_right 1 (η / (4 * X.radius)))
    nlinarith [mul_pos hr hs]
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hu
  have hsu : (s * u.1, s * u.2) ∈ S := by
    have hs1 : s ≤ 1 := min_le_left _ _
    have k1 := mul_self_pos.2 h1
    have k2 := mul_self_pos.2 h2
    exact ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩,
      show 0 < u.1 * (s * u.1) by nlinarith [mul_pos hs k1],
      show 0 < u.2 * (s * u.2) by nlinarith [mul_pos hs k2]⟩
  have huS : u ∈ S := ⟨⟨⟨a1, a2⟩, b1, b2⟩, mul_self_pos.2 h1, mul_self_pos.2 h2⟩
  rw [hconst.apply_eq_of_preconnectedSpace ⟨u, huS⟩ ⟨_, hsu⟩, X.scaledChart_eq]
  simp only [frameCoord]
  rw [hquart _ _ ?_ ?_ ?_ ?_]
  · congr 2
    · refine congrArg₂ quarterSlot (decide_eq_decide.2 ?_) (decide_eq_decide.2 ?_)
      · rw [← mul_assoc, realSign_mul_self c, one_mul,
          mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hs]
      · rw [neg_pos, mul_neg_iff]
        simp [hr, hr.not_gt, mul_neg_iff, hs, hs.not_gt]
  · have := mul_lt_mul_of_pos_left a1 (mul_pos hr hs)
    have := mul_lt_mul_of_pos_left a2 (mul_pos hr hs)
    unfold LinkDiagram.realSign
    split_ifs <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have := mul_lt_mul_of_pos_left b1 (mul_pos hr hs)
    have := mul_lt_mul_of_pos_left b2 (mul_pos hr hs)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · exact mul_ne_zero (fun h => by simpa [h] using realSign_mul_self c)
      (mul_ne_zero hr.ne' (mul_ne_zero hs.ne' h1))
  · exact neg_ne_zero.2 (mul_ne_zero hr.ne' (mul_ne_zero hs.ne' h2))

/-- Face values that obey Dehn's relation give a homomorphism of the fundamental group, with the
quotients of the face labels on loops through the points seen from below and with the jump
`R (c, 2) * (R (c, 1))⁻¹` across the upper strand on those between the strands in a square. -/
theorem exists_dehnHom [Group G] (hconn : D.toUnorientedDiagram.IsConnected)
    {R : Fin D.numCrossings × Fin 4 → G} (hface : ∀ x, R (D.turn (D.edge x)) = R x)
    (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹)
    {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion) :
    ∃ (φ : ℝ × ℝ → G) (ψ : FundamentalGroup ↥L.complement x₀ →* G),
      X.toVisits.IsFaceLabel R φ ∧
      (∀ a b γ, IsEdgeLoop L.upperRegion L.lowerRegion a b γ →
        ψ γ = φ (groundPoint b.1) * (φ (groundPoint a.1))⁻¹) ∧
      ∀ c a b γ, IsEdgeLoop L.upperRegion (X.crossChart c).between a b γ →
        ψ γ = (X.crossChart c).bridgeLabel R b * ((X.crossChart c).bridgeLabel R a)⁻¹ := by
  obtain ⟨φ, hφ⟩ := X.toVisits.exists_isFaceLabel hconn R hface
  have hdisj : Pairwise (Function.onFun Disjoint fun c => (X.crossChart c).chart.target) := by
    intro c d hcd
    refine (X.disjoint_chart c d hcd).mono ?_ ?_ <;>
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := X.exists_frameCoord _ hx
      exact ⟨u, prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu, X.scaledChart_eq _ u⟩
  obtain ⟨ψ, hψ⟩ := X.toVisits.exists_dehnHom hφ hdehn X.crossChart hdisj (fun c x hx h1 h2 => by
    obtain ⟨u, hu, rfl⟩ := X.exists_frameCoord c (show x ∈ X.box c from hx)
    change φ ((X.crossFrame c).map _) = _
    have hr := X.radius_pos
    rw [← X.scaledChart_eq, X.faceLabel_scaledChart c hφ hu
      (fun h => h1 (by simp [frameCoord, h])) (fun h => h2 (by simp [frameCoord, h]))]
    congr 2
    simp only [frameCoord, add_sub_cancel_left]
    rw [← mul_assoc, realSign_mul_self c, one_mul]
    refine congrArg₂ quarterSlot (decide_eq_decide.2 (mul_pos_iff_of_pos_left hr).symm)
      (decide_eq_decide.2 ?_)
    rw [neg_pos, mul_neg_iff]
    simp [hr, hr.not_gt]) hx₀
  exact ⟨φ, ψ, hφ, hψ⟩

/-- The label between the strands is `R (c, 2) * (R (c, 1))⁻¹` on the side of slot `2` and `1` on
the side of slot `0`. -/
theorem bridgeLabel_eq [Group G] (R : Fin D.numCrossings × Fin 4 → G) {q : ↥L.complement}
    {u : ℝ × ℝ} (h : (X.crossChart c).coord q = X.frameCoord c u) :
    (X.crossChart c).bridgeLabel R q = if u.2 < 0 then R (c, 2) * (R (c, 1))⁻¹ else 1 := by
  have hr := X.radius_pos
  simp only [LinkDiagram.Visits.CrossChart.bridgeLabel, h, frameCoord, add_sub_cancel_left,
    neg_pos, mul_neg_iff, hr, hr.not_gt, true_and, false_and, or_false]

end Canon.StateSurface.Crossings
