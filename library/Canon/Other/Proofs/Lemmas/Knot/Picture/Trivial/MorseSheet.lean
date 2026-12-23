import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseData
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.RegularFibre
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.SaddlePieces

/-!
# The sheet of a Morse point alone over its place

Where nothing else lies over a non-degenerate critical point without vertical tangent vector, all
of the surface over a small disc during a short time is one sheet of the Morse coordinates,
projected injectively. At the time of a saddle the sheet meets each small circle about the place
in one point of each quadrant.

## Main definitions

* `LinkCobordism.MorseData.IsSheetOver`.

## Main results

* `LinkCobordism.MorseData.exists_isSheetOver`;
* `LinkCobordism.MorseData.IsSheetOver.pos_iff_of_isPreconnected`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A branch meets a circle about its place at most once on each side. -/
theorem Branch.eq_of_distSq_eq {x : ℝ × ℝ} {t : ℝ} (B : T.Branch x t) {s u : ℝ}
    (hs : s ∈ Icc (-B.width) B.width) (hu : u ∈ Icc (-B.width) B.width) (h0 : 0 ≤ s * u)
    (h : distSq x (B.curve s) = distSq x (B.curve u)) : s = u := by
  have hd : ∀ v ∈ Icc (-B.width) B.width, ContinuousAt (fun w => distSq x (B.curve w)) v :=
    fun v hv => by
      have := (B.smooth v hv).continuousAt
      unfold distSq
      fun_prop
  rcases mul_nonneg_iff.1 h0 with ⟨hs0, hu0⟩ | ⟨hs0, hu0⟩
  · have hsub : Icc 0 B.width ⊆ Icc (-B.width) B.width :=
      Icc_subset_Icc_left (by linarith [B.pos])
    have hmono : StrictMonoOn (fun w => distSq x (B.curve w)) (Icc 0 B.width) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun v hv => (hd v (hsub hv)).continuousWithinAt) fun v hv => by
          rw [interior_Icc] at hv
          exact pos_of_mul_pos_right (B.radial v (hsub (Ioo_subset_Icc_self hv)) hv.1.ne') hv.1.le
    exact hmono.injOn ⟨hs0, hs.2⟩ ⟨hu0, hu.2⟩ h
  · have hsub : Icc (-B.width) 0 ⊆ Icc (-B.width) B.width :=
      Icc_subset_Icc_right (by linarith [B.pos])
    have hanti : StrictAntiOn (fun w => distSq x (B.curve w)) (Icc (-B.width) 0) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun v hv => (hd v (hsub hv)).continuousWithinAt) fun v hv => by
          rw [interior_Icc] at hv
          have := B.radial v (hsub (Ioo_subset_Icc_self hv)) hv.2.ne
          nlinarith [hv.2]
    exact hanti.injOn ⟨hs.1, hs0⟩ ⟨hu.1, hu0⟩ h

namespace MorseData

variable {p : SpaceTime}

/-- Within `δ` of the critical point in the picture and in time the surface is the sheet with the
coordinates `coord`, projected injectively. -/
structure IsSheetOver (D : T.MorseData p) (coord : SpaceTime → ℝ × ℝ) (δ : ℝ) : Prop where
  /-- The size is positive. -/
  pos : 0 < δ
  /-- The points are those with the given coordinates. -/
  point_coord : ∀ q ∈ T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ), D.point (coord q) = q
  /-- The coordinates are continuous. -/
  continuousOn : ContinuousOn coord (T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ))
  /-- The sheet projects injectively. -/
  injOn : InjOn shadowPoint (T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ))
  /-- Small coordinates give points of the surface. -/
  mem : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ δ → D.point w ∈ T.carrier ∧ ContinuousAt D.point w
  /-- At the time of a saddle there is at most one point at a distance in each quadrant. -/
  rim_injective : D.ρ = -D.σ → ∀ q ∈ T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ),
    ∀ q' ∈ T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ), q.2 = p.2 → q'.2 = p.2 →
      distSq (shadowPoint p) q.1 = distSq (shadowPoint p) q'.1 →
      (0 < (coord q).1 ↔ 0 < (coord q').1) → (0 < (coord q).2 ↔ 0 < (coord q').2) → q = q'
  /-- At the time of a saddle the surface meets the small circles. -/
  exists_rim : D.ρ = -D.σ → ∀ r ∈ Ioo 0 δ,
    ∃ q ∈ T.carrier, q.2 = p.2 ∧ distSq (shadowPoint p) q.1 = r ^ 2

variable (D : T.MorseData p)

/-- A non-degenerate critical point alone over its place, without vertical tangent vector, has
such a sheet. -/
theorem exists_isSheetOver (hv : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) :
    ∃ coord δ, D.IsSheetOver coord δ := by
  have hproj := D.projection_ne_zero hv
  obtain ⟨N, hN, hNinj, -⟩ := D.exists_projection_injective hproj
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hN D.smooth) D.local_spec)
  set x := shadowPoint p
  -- the two branches of a saddle
  have hbranch : D.ρ = -D.σ → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∃ B : T.Branch x p.2, ∀ s, B.curve s = D.map (ε * s, s) := fun hρ ε hε => by
    have hσ : D.σ ≠ 0 := by rcases D.sign_σ with a | a <;> simp [a]
    obtain ⟨B, -, hB⟩ := T.exists_diagonalBranch D.smooth D.injective D.local_spec hσ hρ hε
      (x := x) (fun h => by simpa using hproj _ h) (by rw [D.map_apply_zero]; rfl) univ_mem
    exact ⟨B, hB⟩
  obtain ⟨η₁, hη₁, hwidth⟩ : ∃ η > 0, D.ρ = -D.σ → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∃ B : T.Branch x p.2, η ≤ B.width ∧ ∀ s, B.curve s = D.map (ε * s, s) := by
    by_cases hρ : D.ρ = -D.σ
    · obtain ⟨B₁, h₁⟩ := hbranch hρ 1 (.inl rfl)
      obtain ⟨B₂, h₂⟩ := hbranch hρ (-1) (.inr rfl)
      refine ⟨min B₁.width B₂.width, lt_min B₁.pos B₂.pos, fun _ ε hε => ?_⟩
      rcases hε with rfl | rfl
      exacts [⟨B₁, min_le_left _ _, h₁⟩, ⟨B₂, min_le_right _ _, h₂⟩]
    · exact ⟨1, one_pos, fun h => absurd h hρ⟩
  set η := min η₁ (ρ₀ / 2)
  have hη : 0 < η := lt_min hη₁ (half_pos hρ₀)
  set K : Set (ℝ × ℝ) := Metric.closedBall 0 η
  have hgood : ∀ {w}, w ∈ K → w ∈ N ∧ ContinuousAt D.point w ∧ D.point w ∈ T.carrier :=
    fun {w} hw => by
    obtain ⟨⟨h₁, h₂⟩, h₃, -⟩ := hball (Metric.closedBall_subset_ball
      ((min_le_right η₁ _).trans_lt (half_lt_self hρ₀)) hw)
    exact ⟨h₁, (show ContDiffAt ℝ ∞ D.map w from h₂).continuousAt.prodMk (by fun_prop), h₃⟩
  have hK : ∀ {w}, w ∈ K → |w.1| ≤ η ∧ |w.2| ≤ η := fun {w} hw => by
    rwa [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hw
  have hinj : InjOn D.point K := fun v hv w hw e => hNinj (hgood hv).1 (hgood hw).1
    (congrArg shadowPoint e)
  set coord := invFunOn D.point K
  have hcoord : ∀ {w}, w ∈ K → coord (D.point w) = w := fun hw => hinj.leftInvOn_invFunOn hw
  have hc : ContinuousOn coord (D.point '' K) := by
    refine continuousOn_iff_isClosed.2 fun P hP => ⟨D.point '' (K ∩ P),
      (((isCompact_closedBall _ _).inter_right hP).image_of_continuousOn
        fun w hw => (hgood hw.1).2.1.continuousWithinAt).isClosed, Set.ext fun q => ?_⟩
    constructor
    · rintro ⟨hq, w, hw, rfl⟩
      rw [mem_preimage, hcoord hw] at hq
      exact ⟨⟨w, ⟨hw, hq⟩, rfl⟩, w, hw, rfl⟩
    · rintro ⟨⟨w, ⟨hw, hwP⟩, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hcoord hw], w, hw, rfl⟩
  -- the sheet is everything near the point
  obtain ⟨δ₁, hδ₁, hcover⟩ : ∃ δ > 0,
      T.columnPiece x δ (p.2 - δ) (p.2 + δ) ⊆ D.point '' K := by
    have hnear := T.eventually_near_fibre (x := x) (t := p.2)
      (fun _ => {y | y ∈ T.carrier → ∃ w ∈ K, D.point w = y}) fun ⟨q, hq⟩ => by
        obtain rfl : q = p := halone q hq.1 hq.2.1 hq.2.2
        exact eventually_nhdsWithin_iff.1 (D.cover K (Metric.closedBall_mem_nhds _ hη))
    obtain ⟨r, hr, (hr0 : 0 < r)⟩ := (hnear.and self_mem_nhdsWithin).exists
    obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff_ball.1 hr
    refine ⟨min r (ε / 2), lt_min hr0 (half_pos hε), fun q hq => ?_⟩
    obtain ⟨-, h⟩ := hεball q.2 (by
      rw [Real.ball_eq_Ioo]
      constructor <;> linarith [hq.2.2.1, hq.2.2.2, min_le_right r (ε / 2)]) q hq.1 rfl
      ((show (q.1 0 - x.1) ^ 2 + (q.1 1 - x.2) ^ 2 ≤ min r (ε / 2) ^ 2 from hq.2.1).trans
        (pow_le_pow_left₀ (lt_min hr0 (half_pos hε)).le (min_le_left _ _) 2))
    exact h hq.1
  -- how far the branches reach
  obtain ⟨δ₂, hδ₂, hreach⟩ : ∃ δ > 0, D.ρ = -D.σ →
      ∀ r ∈ Ioo 0 δ, ∃ q ∈ T.carrier, q.2 = p.2 ∧ distSq x q.1 = r ^ 2 := by
    by_cases hρ : D.ρ = -D.σ
    swap
    · exact ⟨1, one_pos, fun h => absurd h hρ⟩
    obtain ⟨B, -, -⟩ := hwidth hρ 1 (.inl rfl)
    have hw : B.width ∈ Icc (-B.width) B.width := ⟨by linarith [B.pos], le_rfl⟩
    have h0 : distSq x (B.curve 0) = 0 := by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 B.center
      simp only [shadowPoint] at h₁ h₂
      simp [distSq, h₁, h₂]
    have hne : distSq x (B.curve B.width) ≠ 0 := fun h => B.pos.ne
      (B.eq_of_distSq_eq (s := 0) (u := B.width) ⟨by linarith [B.pos], B.pos.le⟩ hw
        (zero_mul _).ge (h0.trans h.symm))
    have hpos : 0 < distSq x (B.curve B.width) := lt_of_le_of_ne (by unfold distSq; positivity)
      hne.symm
    refine ⟨√(distSq x (B.curve B.width)), Real.sqrt_pos.2 hpos, fun _ r hr => ?_⟩
    have hr2 : r ^ 2 ≤ distSq x (B.curve B.width) := by
      rw [← Real.sq_sqrt hpos.le]
      exact pow_le_pow_left₀ hr.1.le hr.2.le 2
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc B.pos.le (f := fun s => distSq x (B.curve s))
      (fun s hs => by
        have := (B.smooth s ⟨by linarith [B.pos, hs.1], hs.2⟩).continuousAt
        exact (by unfold distSq; fun_prop : ContinuousAt _ s).continuousWithinAt)
      ⟨h0.trans_le (sq_nonneg r), hr2⟩
    exact ⟨_, (B.mem s ⟨by linarith [B.pos, hs.1], hs.2⟩).self_of_nhds, rfl, hsr⟩
  refine ⟨coord, min (η ^ 2) (min δ₁ δ₂), lt_min (by positivity) (lt_min hδ₁ hδ₂), ?_, ?_, ?_, ?_,
    ?_, fun hρ r hr => hreach hρ r ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans
      (min_le_right _ _))⟩⟩
  all_goals
    set δ := min (η ^ 2) (min δ₁ δ₂)
    have hsub : T.columnPiece x δ (p.2 - δ) (p.2 + δ) ⊆ D.point '' K := fun q hq => hcover
      ⟨hq.1, (show (q.1 0 - x.1) ^ 2 + (q.1 1 - x.2) ^ 2 ≤ δ ^ 2 from hq.2.1).trans
          (pow_le_pow_left₀ (le_of_lt (lt_min (by positivity) (lt_min hδ₁ hδ₂)))
            ((min_le_right _ _).trans (min_le_left _ _)) 2),
        by
          have : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
          constructor <;> linarith [hq.2.2.1, hq.2.2.2]⟩
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := hsub hq
    rw [hcoord hw]
  · exact hc.mono hsub
  · intro q hq q' hq' e
    obtain ⟨v, hv, rfl⟩ := hsub hq
    obtain ⟨w, hw, rfl⟩ := hsub hq'
    rw [hNinj (hgood hv).1 (hgood hw).1 e]
  · intro w hw
    have hwη : w.1 ^ 2 + w.2 ^ 2 ≤ η ^ 2 := hw.trans (min_le_left _ _)
    have hwK : w ∈ K := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.2]) hη.le,
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.1]) hη.le⟩
    exact ⟨(hgood hwK).2.2, (hgood hwK).2.1⟩
  · intro hρ q hq q' hq' hqt hqt' hd e₁ e₂
    obtain ⟨v, hv, rfl⟩ := hsub hq
    obtain ⟨w, hw, rfl⟩ := hsub hq'
    rw [hcoord hv, hcoord hw] at e₁ e₂
    have hσ : D.σ ≠ 0 := by rcases D.sign_σ with a | a <;> simp [a]
    have hline : ∀ u : ℝ × ℝ, (D.point u).2 = p.2 →
        u.1 = (if (0 < u.1 ↔ 0 < u.2) then 1 else -1) * u.2 := fun u hu => by
      simp only [point, hρ] at hu
      rcases sq_eq_sq_iff_eq_or_eq_neg.1
        (show u.1 ^ 2 = u.2 ^ 2 from mul_left_cancel₀ hσ (by linarith)) with h | h
      · rw [if_pos (by rw [h]), one_mul, h]
      · by_cases h0 : u.2 = 0
        · simp [h, h0]
        · rw [if_neg (fun hiff => ?_), neg_one_mul, h]
          rw [h] at hiff
          rcases lt_or_gt_of_ne h0 with g | g <;> simp [g, g.not_gt] at hiff
    set ε : ℝ := if (0 < v.1 ↔ 0 < v.2) then 1 else -1 with hεdef
    have hεw : (if (0 < w.1 ↔ 0 < w.2) then (1 : ℝ) else -1) = ε := by simp [hεdef, e₁, e₂]
    obtain ⟨B, hBw, hB⟩ := hwidth hρ ε (by simp only [ε]; split_ifs <;> simp)
    have hv₁ : v = (ε * v.2, v.2) := Prod.ext (hline v hqt) rfl
    have hw₁ : w = (ε * w.2, w.2) := Prod.ext (by rw [← hεw]; exact hline w hqt') rfl
    have hin : ∀ u ∈ K, u.2 ∈ Icc (-B.width) B.width := fun u hu =>
      abs_le.1 ((hK hu).2.trans ((min_le_left _ _).trans hBw))
    have h2 : v.2 = w.2 := B.eq_of_distSq_eq (hin v hv) (hin w hw)
      (mul_nonneg_iff.2 ((lt_or_ge 0 v.2).imp (fun g => ⟨g.le, (e₂.1 g).le⟩)
        fun g => ⟨g, not_lt.1 fun g' => (e₂.2 g').not_ge g⟩)) (by
      rw [hB, hB, ← hv₁, ← hw₁]
      exact hd)
    rw [hv₁, hw₁, h2]

variable {D} {coord : SpaceTime → ℝ × ℝ} {δ : ℝ}

/-- On a connected set of the sheet a coordinate that vanishes nowhere keeps its sign. -/
theorem IsSheetOver.pos_iff_of_isPreconnected (h : D.IsSheetOver coord δ) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) {S : Set SpaceTime} (hS : IsPreconnected S)
    (hsub : S ⊆ T.columnPiece (shadowPoint p) δ (p.2 - δ) (p.2 + δ))
    (hne : ∀ q ∈ S, f (coord q) ≠ 0) {q q' : SpaceTime} (hq : q ∈ S) (hq' : q' ∈ S) :
    0 < f (coord q) ↔ 0 < f (coord q') := by
  suffices ∀ q ∈ S, ∀ q' ∈ S, 0 < f (coord q) → 0 < f (coord q') from
    ⟨this q hq q' hq', this q' hq' q hq⟩
  intro a ha b hb hpos
  by_contra hneg
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hb ha
    (hf.comp_continuousOn (h.continuousOn.mono hsub))
    ⟨not_lt.1 hneg, hpos.le⟩
  exact hne z hz hz0

end MorseData

end Canon.LinkCobordism

end
