import Canon.Other.Proofs.Lemmas.Knot.Alexander.Tilt

/-!
# The body of a tilted piece

The frozen capped piece of a slab, without the cap at the outer circle, is the body. Tilted, it
lies over the open unit disc, and a chart at a circle gives one of the tilted body.

## Main definitions

* `Canon.Alexander.Slicing.SlabShear.body`

## Main results

* `Canon.Alexander.Slicing.SlabShear.body_cases`
* `Canon.Alexander.Slicing.SlabShear.Tilt.exists_chart_of_frame`
-/

noncomputable section

open Set Filter Function Metric Bornology
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing.SlabShear

variable {S : Set (ℂ × ℝ)} {D : Slicing S} {T : Set (ℂ × ℝ)} (P : D.SlabShear T)
  (O : Fin D.numCircles)

/-- The rim of the cap at the outer circle, in the frozen coordinates. -/
def rim : Set (ℂ × ℝ) := P.frame O '' (sphere 0 1 ×ˢ {D.depth O})

/-- The frozen trimmed piece with the caps at the inner circles. -/
def closedBody : Set (ℂ × ℝ) :=
  P.frozen '' D.trimmed T ∪ ⋃ j ∈ {j | D.Borders T j ∧ j ≠ O}, P.frame j '' capModel (D.depth j)

/-- The frozen capped piece without the closed cap at the outer circle. -/
def body : Set (ℂ × ℝ) := P.closedBody O \ P.rim O

/-- A point of the frozen piece between the stops. -/
def IsMiddle (q : ℂ × ℝ) : Prop :=
  q.2 ∈ Ioo (P.bottom + D.width / 2) (P.top - D.width / 2) ∧
    (q.1, P.freeze q.2) ∈ P.shear '' T

/-- A middle point lies over the region. -/
lemma fst_mem_region_of_isMiddle {q : ℂ × ℝ} (hq : P.IsMiddle q) : q.1 ∈ P.region := by
  obtain ⟨-, p, hp, hpe⟩ := hq
  exact ⟨p, hp, (congrArg Prod.fst hpe :)⟩

variable {O}

/-- A point of the body is in a vertical collar, in an inner cap, or between the stops. -/
lemma body_cases {q : ℂ × ℝ} (hq : q ∈ P.body O) :
    (∃ j y t, D.Borders T j ∧ ‖y‖ = 1 ∧ t ∈ Icc (D.depth j) (D.width / 2) ∧
      (j = O → D.depth j < t) ∧ q = P.frame j (y, t)) ∨
    (∃ j y t, D.Borders T j ∧ j ≠ O ∧ ‖y‖ ≤ 1 ∧ t ∈ Icc (D.depth j / 2) (D.depth j) ∧
      ‖y‖ ^ 2 = capProfile (2 - 2 * t / D.depth j) ∧ q = P.frame j (y, t)) ∨
    P.IsMiddle q := by
  obtain ⟨hq, hrim⟩ := hq
  rcases hq with ⟨p, hp, rfl⟩ | hq
  · rcases P.mem_trimmed_cases hp with ⟨j, y, t, hj, hy, ht, rfl⟩ | ⟨hz, hm⟩
    · refine Or.inl ⟨j, y, t, hj, hy, ht, fun hjO => ?_, P.frozen_frame hj y ht.2⟩
      refine ht.1.lt_of_ne fun e => hrim ?_
      rw [P.frozen_frame hj y ht.2]
      exact ⟨(y, t), ⟨mem_sphere_zero_iff_norm.2 hy, show t = D.depth O by rw [← e, hjO]⟩,
        by rw [hjO]⟩
    · exact Or.inr (Or.inr ⟨hz, _, hm, P.shear_freeze p⟩)
  · obtain ⟨j, ⟨hj, hjO⟩, ⟨y, t⟩, ⟨ht, hy⟩, rfl⟩ := mem_iUnion₂.1 hq
    refine Or.inr (Or.inl ⟨j, y, t, hj, hjO, ?_, ⟨?_, ht⟩, hy, rfl⟩)
    · rw [← sq_le_one_iff₀ (norm_nonneg _)]
      exact hy.trans_le (capProfile_le_one _)
    · by_contra hlt
      rw [not_le] at hlt
      have hd := D.depth_pos j
      have h1 : 1 < 2 - 2 * t / D.depth j := by
        rw [lt_sub_comm, div_lt_iff₀ hd]; linarith
      rw [capProfile_eq_mul] at hy
      nlinarith [sq_nonneg ‖y‖, capFactor_pos (2 - 2 * t / D.depth j)]

/-- The closed body is compact. -/
lemma isCompact_closedBody : IsCompact (P.closedBody O) := by
  refine ((D.isCompact_trimmed P.piece).image P.frozen.continuous).union
    ((Set.toFinite _).isCompact_biUnion fun j hj => ?_)
  rw [← P.image_frozen_caps hj.1]
  exact (D.isCompact_caps T j).image P.frozen.continuous

namespace Tilt

variable {P} (τ : Tilt P O) {j k : Fin D.numCircles}

include τ

/-- The support at a circle, of thickness `c` times that of the tilt. -/
def support (c : ℝ) (j : Fin D.numCircles) : Set ℂ :=
  P.image j '' D.supportShape O j (c * τ.κ)

/-- A circle lies in its support. -/
lemma circle_mem_support {c : ℝ} (hc : 0 ≤ c) {y : ℂ} (hy : ‖y‖ = 1) :
    P.image j y ∈ τ.support c j :=
  ⟨y, sphere_subset_supportShape (mul_nonneg hc τ.κ_pos.le) (mem_sphere_zero_iff_norm.2 hy), rfl⟩

/-- An inner disc lies in its support. -/
lemma disc_mem_support {c : ℝ} (hc : 0 ≤ c) (hj : j ≠ O) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    P.image j y ∈ τ.support c j :=
  ⟨y, by
    rw [supportShape, if_neg hj, mem_closedBall_zero_iff]
    linarith [mul_nonneg hc τ.κ_pos.le], rfl⟩

/-- Supports of different circles are disjoint. -/
lemma eq_of_mem_support (hj : D.Borders T j) (hk : D.Borders T k) {x : ℂ}
    (h : x ∈ τ.support 3 j) (h' : x ∈ τ.support 3 k) : j = k :=
  by_contra fun hne => disjoint_left.1 (τ.supports_disjoint j k hj hk hne) h h'

/-- The thinner supports lie in the thicker ones. -/
lemma support_two_subset (j : Fin D.numCircles) : τ.support 2 j ⊆ τ.support 3 j :=
  image_mono (supportShape_mono (by linarith [τ.κ_pos]))

/-- A point of the region in a support is near the circle. -/
lemma annulus_of_region (hj : D.Borders T j) {c : ℝ} {y : ℂ}
    (hy : y ∈ D.supportShape O j (c * τ.κ)) (hr : P.image j y ∈ P.region) :
    |‖y‖ - 1| ≤ c * τ.κ := by
  unfold supportShape at hy
  split_ifs at hy with hjO
  · exact hy
  · have ha : P.Around O := fun x hx => ⟨x, τ.region_subset hx, τ.image_outer x⟩
    have hn : ¬ ‖y‖ ≤ 1 := fun h => disjoint_left.1
      (disjoint_region_disc τ.borders_outer ha hj hjO) hr ⟨y, mem_closedBall_zero_iff.2 h, rfl⟩
    rw [mem_closedBall_zero_iff] at hy
    rw [abs_of_pos (by linarith [not_le.1 hn])]
    linarith

/-- A middle point in a support is on the tilted collar there. -/
lemma middle_local {q : ℂ × ℝ} (hq : P.IsMiddle q) (hj : D.Borders T j) {y : ℂ}
    (hy : y ∈ D.supportShape O j (3 * τ.κ)) (e : P.image j y = q.1) :
    |‖y‖ - 1| ≤ 3 * τ.κ ∧ ∃ t, q = P.frame j (y, t) ∧ t ∈ Ioo (D.width / 2) (3 * D.width / 4) ∧
      freezeStep D.width t ≤ τ.reach j ∧ P.local' j (y, freezeStep D.width t) = 0 := by
  obtain ⟨hz, p, hp, hpe⟩ := hq
  have hp1 : (P.shear p).1 = q.1 := (congrArg Prod.fst hpe :)
  have hp2 : p.2 = P.freeze q.2 := (P.shear_snd p).symm.trans (congrArg Prod.snd hpe)
  have hann := τ.annulus_of_region hj hy (by rw [e, ← hp1]; exact ⟨p, hp, rfl⟩)
  obtain ⟨-, h0, h1⟩ := (τ.model j hj).near p (P.subset_inSlab hp) y hann (e.trans hp1.symm)
  have hreach := τ.reach_lt j hj
  have hw := D.width_pos
  have hgap := P.gap
  set t := D.side T j * (q.2 - D.height j) with ht
  have hσ : D.side T j * D.side T j = 1 := by unfold side; split_ifs <;> norm_num
  have hq2 : q.2 = D.height j + D.side T j * t := by rw [ht, ← mul_assoc, hσ]; ring
  have ht34 : t < 3 * D.width / 4 := by
    by_contra hn
    rw [not_lt] at hn
    rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2] at hq2 h1
    · have hm := P.strictMonoOn_freeze.monotoneOn
        (show P.bottom + 3 * D.width / 4 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
        (Ioo_subset_Icc_self hz) (by linarith)
      rw [P.freeze_bottom (by linarith), add_sub_cancel_left] at hm
      linarith
    · have hm := P.strictMonoOn_freeze.monotoneOn (Ioo_subset_Icc_self hz)
        (show P.top - 3 * D.width / 4 ∈ Icc _ _ from ⟨by linarith, by linarith⟩) (by linarith)
      rw [P.freeze_top (show P.top - (P.top - 3 * D.width / 4) ≤ D.width by linarith),
        sub_sub_cancel] at hm
      linarith
  have ht2 : D.width / 2 < t := by
    rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2] at hq2 <;>
      linarith [hz.1, hz.2]
  have hstep : D.side T j * (p.2 - D.height j) = freezeStep D.width t := by
    rw [hp2, hq2, P.freeze_side hj (by linarith), add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
  refine ⟨hann, t, Prod.ext e.symm hq2, ⟨ht2, ht34⟩, hstep ▸ h1, ?_⟩
  show P.sheared.toFun (P.frame j (y, freezeStep D.width t)) = 0
  have e' : P.frame j (y, freezeStep D.width t) = P.shear p := by
    refine Prod.ext (e.trans hp1.symm) ?_
    show D.height j + D.side T j * freezeStep D.width t = (P.shear p).2
    rw [P.shear_snd, ← hstep, ← mul_assoc, hσ]
    ring
  rw [e']
  exact (P.sheared.mem_iff _ (P.sheared.subset_dom ⟨p, P.piece.subset hp, rfl⟩)).1
    ⟨p, P.piece.subset hp, rfl⟩

/-- The points of collars beyond the depth are in the body. -/
lemma collar_mem_body (hj : D.Borders T j) {y : ℂ} (hy : ‖y‖ = 1) {t : ℝ}
    (ht : t ∈ Ioc (D.depth j) (D.width / 2)) : P.frame j (y, t) ∈ P.body O := by
  have hw := D.width_pos
  refine ⟨Or.inl ⟨_, P.collar_mem_trimmed hj hy ⟨ht.1.le, by linarith [ht.2]⟩,
    P.frozen_frame hj y ht.2⟩, ?_⟩
  rintro ⟨⟨y', t'⟩, ⟨hy', rfl : t' = D.depth O⟩, e⟩
  rcases eq_or_ne j O with rfl | hjO
  · exact ht.1.ne (congrArg Prod.snd ((P.frame j).injective e))
  · have h1 : P.image O y' = P.image j y := (congrArg Prod.fst e :)
    exact disjoint_left.1 (P.disjoint_image τ.borders_outer hj hjO.symm) ⟨y', hy', rfl⟩
      ⟨y, mem_sphere_zero_iff_norm.2 hy, h1.symm⟩

/-- An inner circle at the height of the outer one is at least eight times as deep. -/
lemma depth_le_of_height_eq (hj : D.Borders T j) (hne : j ≠ O) (e : D.height j = D.height O) :
    8 * D.depth O ≤ D.depth j :=
  depth_le_of_inside (inside_outer τ.borders_outer
    (fun x hx => ⟨x, τ.region_subset hx, τ.image_outer x⟩) hj hne
    (D.circleLevel_eq (z := D.height j)
      (by rw [show D.level (D.circleLevel j) = D.height j from rfl, sub_self, abs_zero]
          exact D.width_pos.le)
      (by rw [show D.level (D.circleLevel O) = D.height O from rfl, e, sub_self, abs_zero]
          exact D.width_pos.le)))

/-- The height above the outer circle exceeds its depth on the body. -/
lemma depth_lt_of_mem {q : ℂ × ℝ} (hq : q ∈ P.body O) :
    D.depth O < D.side T O * (q.2 - D.height O) := by
  have hdw := D.depth_le O
  have hd := D.depth_pos O
  have hgap := P.gap
  have key : ∀ j t, D.Borders T j → t ≤ D.width / 2 → (j = O → D.depth O < t) →
      (j ≠ O → D.depth j / 2 ≤ t) →
      D.depth O < D.side T O * (D.height j + D.side T j * t - D.height O) := by
    intro j t hj htw hjO hjne
    have hσ : D.side T O * D.side T O = 1 := by unfold side; split_ifs <;> norm_num
    rcases eq_or_ne j O with rfl | hne
    · rw [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
      exact hjO rfl
    have hdj := D.depth_pos j
    have h8 : D.height j = D.height O → 8 * D.depth O ≤ D.depth j :=
      τ.depth_le_of_height_eq hj hne
    have := hjne hne
    rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;>
      rcases P.side_of_borders τ.borders_outer with ⟨e3, e4, -⟩ | ⟨e3, e4, -⟩ <;>
      simp only [e1, e2, e3, e4, one_mul, neg_mul] <;>
      first
        | linarith [h8 (e2.trans e4.symm)]
        | linarith
  rcases P.body_cases hq with ⟨j, y, t, hj, -, ht, hjO, rfl⟩ |
      ⟨j, y, t, hj, hjO, -, ht, -, rfl⟩ | ⟨hz, -⟩
  · exact key j t hj ht.2 (fun e => e ▸ hjO e) fun _ => by linarith [ht.1, D.depth_pos j]
  · exact key j t hj (by linarith [ht.2, D.depth_le j, D.width_pos]) (fun e => absurd e hjO)
      fun _ => ht.1
  · rcases P.side_of_borders τ.borders_outer with ⟨e3, e4, -⟩ | ⟨e3, e4, -⟩ <;> rw [e3, e4] <;>
      linarith [hz.1, hz.2, D.width_pos]

/-- The tilt keeps each support and the points outside. -/
lemma total_fst_mem (hj : D.Borders T j) {q : ℂ × ℝ} (hq : q.1 ∈ τ.support 3 j) :
    (τ.total q).1 ∈ τ.support 3 j := by
  rw [τ.total_near j hj q hq]
  obtain ⟨y, hy, e⟩ := hq
  set r := (P.frame j).symm q
  have hr1 : r.1 = y := by
    show (P.image j).symm q.1 = y
    rw [← e, (P.image j).symm_apply_apply]
  refine ⟨(τ.push j r).1, ?_, rfl⟩
  by_contra hn
  have hfix : ∀ s : ℂ × ℝ, s.1 ∉ D.supportShape O j (2 * τ.κ) → τ.push j s = s := fun s hs => by
    rw [τ.push_apply, cutoff_eq_zero τ.κ_pos (by linarith [τ.κ_lt, τ.κ_pos]) hs, mul_zero,
      add_zero, one_smul]
  have h2 := hfix (τ.push j r) fun h => hn (supportShape_mono (by linarith [τ.κ_pos]) h)
  rw [(τ.push j).injective h2] at hn
  exact hn (hr1 ▸ hy)

/-- The tilted body lies over the open disc. -/
lemma total_fst_mem_ball {q : ℂ × ℝ} (hq : q ∈ P.body O) : (τ.total q).1 ∈ ball (0 : ℂ) 1 := by
  have hd := D.depth_pos O
  by_cases hin : ∃ j, D.Borders T j ∧ q.1 ∈ τ.support 3 j
  · obtain ⟨j, hj, hqj⟩ := hin
    rcases eq_or_ne j O with rfl | hjO
    · rw [τ.total_near j hj q hqj]
      set r := (P.frame j).symm q with hr
      show P.image j (τ.push j r).1 ∈ ball (0 : ℂ) 1
      rw [τ.image_outer, τ.push_apply, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have hab := abs_lt.1 (τ.push_abs j r.1 r.2)
      have hθ := amount_outer (D := D) (O := j) r.2
      have hχ := cutoff_nonneg (D := D) (O := j) (j := j) τ.κ_pos r.1
      have hle : τ.ε * D.amount j j r.2 * D.cutoff j j τ.κ_pos r.1 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos τ.ε_pos.le hθ.1) hχ
      rw [abs_of_pos (by linarith)]
      rcases P.body_cases hq with ⟨k, y, t, hk, hy, ht, hkO, e⟩ |
          ⟨k, y, t, hk, hkO, hy, -, -, e⟩ | hm
      · obtain rfl : k = j := τ.eq_of_mem_support hk hj
          (e ▸ τ.circle_mem_support (by norm_num) hy) hqj
        have hr' : r = (y, t) := by rw [hr, e, (P.frame k).symm_apply_apply]
        rw [hr', hy, mul_one]
        have hneg := hθ.2
        rw [hr'] at hneg
        have hlt := hneg (hkO rfl) (by linarith [ht.2, D.width_pos])
        rw [cutoff_eq_one τ.κ_pos (Or.inl hy)]
        nlinarith [τ.ε_pos]
      · exact absurd (τ.eq_of_mem_support hk hj (e ▸ τ.disc_mem_support (by norm_num) hkO hy) hqj) hkO
      · have hr1 : r.1 = q.1 := (τ.image_outer _).symm.trans ((P.image j).apply_symm_apply q.1)
        have := mem_ball_zero_iff.1 (τ.region_subset (P.fst_mem_region_of_isMiddle hm))
        rw [hr1] at hle hab ⊢
        nlinarith [norm_nonneg q.1]
    · exact τ.support_subset j hj hjO (τ.total_fst_mem hj hqj)
  · simp only [not_exists, not_and] at hin
    rw [τ.total_far q fun j hj h => hin j hj (τ.support_two_subset j h)]
    rcases P.body_cases hq with ⟨k, y, t, hk, hy, -, -, rfl⟩ |
        ⟨k, y, t, hk, hkO, hy, -, -, rfl⟩ | hm
    · exact absurd (τ.circle_mem_support (by norm_num) hy) (hin k hk)
    · exact absurd (τ.disc_mem_support (by norm_num) hkO hy) (hin k hk)
    · exact τ.region_subset (P.fst_mem_region_of_isMiddle hm)

/-- The rim stays where it is, over the circle. -/
lemma total_rim {q : ℂ × ℝ} (hq : q ∈ P.rim O) : τ.total q = q ∧ ‖q.1‖ = 1 := by
  obtain ⟨⟨y, t⟩, ⟨hy, rfl : t = D.depth O⟩, rfl⟩ := hq
  rw [mem_sphere_zero_iff_norm] at hy
  have h1 : (P.frame O (y, D.depth O)).1 = y := τ.image_outer y
  refine ⟨?_, by rw [h1, hy]⟩
  rw [τ.total_near O τ.borders_outer (P.frame O (y, D.depth O))
    (τ.circle_mem_support (by norm_num) hy),
    (P.frame O).symm_apply_apply, τ.push_apply, amount_eq_zero (Or.inr (Or.inl ⟨rfl, le_rfl⟩)),
    mul_zero, zero_mul, add_zero, one_smul]

/-- A chart in the coordinates at a circle gives one of the tilted body. -/
lemma exists_chart_of_frame (hj : D.Borders T j) {N : Set (ℂ × ℝ)} (hN : IsOpen N)
    (hN3 : ∀ r ∈ N, r.1 ∈ D.supportShape O j (3 * τ.κ)) {v : ℂ × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v N) (hmem : ∀ r ∈ N, P.frame j r ∈ P.body O ↔ v r = 0) {y : ℂ} {t : ℝ}
    (hr : (y, t) ∈ N)
    (hd : fderiv ℝ v (y, t) ((-(τ.ε * deriv (D.amount O j) t * D.cutoff O j τ.κ_pos y) /
      (1 + τ.ε * D.amount O j t * D.cutoff O j τ.κ_pos y +
        τ.ε * D.amount O j t * fderiv ℝ (D.cutoff O j τ.κ_pos) y y)) • y, 1) ≠ 0) :
    ∃ (N' : Set (ℂ × ℝ)) (v' : ℂ × ℝ → ℝ), IsOpen N' ∧ τ.total (P.frame j (y, t)) ∈ N' ∧
      ContDiffOn ℝ ∞ v' N' ∧ fderiv ℝ v' (τ.total (P.frame j (y, t))) (0, 1) ≠ 0 ∧
      ∀ q ∈ N', q ∈ τ.total '' P.body O ↔ v' q = 0 := by
  set Φ := (τ.push j).trans (P.frame j)
  have htot : ∀ r ∈ N, τ.total (P.frame j r) = Φ r := fun r hr => by
    rw [τ.total_near j hj (P.frame j r) ⟨r.1, hN3 r hr, rfl⟩, (P.frame j).symm_apply_apply]
    rfl
  have hq : τ.total (P.frame j (y, t)) = Φ (y, t) := htot _ hr
  rw [hq]
  refine ⟨Φ '' N, fun x => v (Φ.symm x), Φ.toHomeomorph.isOpenMap _ hN, ⟨_, hr, rfl⟩,
    hv.comp Φ.symm.contDiff.contDiffOn fun x ⟨r, hr, e⟩ => by
      rw [← e, Φ.symm_apply_apply]; exact hr, ?_, ?_⟩
  · obtain ⟨-, hpd⟩ := τ.push_deriv j y t
    set w := ((-(τ.ε * deriv (D.amount O j) t * D.cutoff O j τ.κ_pos y) /
      (1 + τ.ε * D.amount O j t * D.cutoff O j τ.κ_pos y +
        τ.ε * D.amount O j t * fderiv ℝ (D.cutoff O j τ.κ_pos) y y)) • y, (1 : ℝ))
    set σ := D.side T j
    have hσ : σ ≠ 0 := by simp only [σ]; unfold side; split_ifs <;> norm_num
    set X := Φ (y, t)
    have hX : X = P.frame j (τ.push j (y, t)) := rfl
    have hline : ∀ s : ℝ, (P.frame j).symm (X.1, X.2 + s) =
        ((τ.push j (y, t)).1, (τ.push j (y, t)).2 + σ * s) := fun s => by
      refine Prod.ext ?_ ?_
      · show (P.image j).symm X.1 = _
        exact (P.image j).symm_apply_apply _
      · show σ * (D.height j + σ * (τ.push j (y, t)).2 + s - D.height j) = _
        have : σ * σ = 1 := by simp only [σ]; unfold side; split_ifs <;> norm_num
        rw [show σ * (D.height j + σ * (τ.push j (y, t)).2 + s - D.height j) =
          (σ * σ) * (τ.push j (y, t)).2 + σ * s by ring, this, one_mul]
    have hv1 : HasFDerivAt v (fderiv ℝ v (y, t)) ((τ.push j).symm (τ.push j (y, t))) := by
      rw [(τ.push j).symm_apply_apply]
      exact ((hv.contDiffAt (hN.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasFDerivAt (fun x => v ((τ.push j).symm x))
        ((fderiv ℝ v (y, t)).comp (fderiv ℝ (τ.push j).symm (τ.push j (y, t))))
        (τ.push j (y, t)) :=
      hv1.comp _ ((τ.push j).symm.contDiff.differentiable (by simp) _).hasFDerivAt
    have hc' : HasFDerivAt (fun x => v ((τ.push j).symm x))
        ((fderiv ℝ v (y, t)).comp (fderiv ℝ (τ.push j).symm (τ.push j (y, t))))
        ((τ.push j (y, t)).1, (τ.push j (y, t)).2 + σ * 0) := by simpa using hc
    have h1 : HasDerivAt (fun s : ℝ => v (Φ.symm (X.1, X.2 + s)))
        (fderiv ℝ v (y, t) (fderiv ℝ (τ.push j).symm (τ.push j (y, t)) (0, σ))) 0 := by
      have h := hc'.comp_hasDerivAt (f := fun s : ℝ =>
          ((τ.push j (y, t)).1, (τ.push j (y, t)).2 + σ * s)) (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) _).prodMk
          ((((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add _).congr_deriv (mul_one σ)))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show v ((τ.push j).symm ((P.frame j).symm (X.1, X.2 + s))) = _
      rw [hline]
      rfl
    have hv2 : HasFDerivAt (fun x => v (Φ.symm x)) (fderiv ℝ (fun x => v (Φ.symm x)) X)
        (X.1, X.2 + 0) := by
      rw [add_zero]
      refine (DifferentiableAt.hasFDerivAt ?_)
      refine (hv.contDiffAt ?_).differentiableAt (by simp) |>.comp X
        (Φ.symm.contDiff.differentiable (by simp) X)
      show N ∈ 𝓝 (Φ.symm (Φ (y, t)))
      rw [Φ.symm_apply_apply]
      exact hN.mem_nhds hr
    have h2 : HasDerivAt (fun s : ℝ => v (Φ.symm (X.1, X.2 + s)))
        (fderiv ℝ (fun x => v (Φ.symm x)) X (0, 1)) 0 :=
      hv2.comp_hasDerivAt (f := fun s : ℝ => (X.1, X.2 + s)) (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add _))
    rw [h2.unique h1, show ((0 : ℂ), σ) = σ • ((0 : ℂ), (1 : ℝ)) by simp, map_smul, map_smul,
      hpd, smul_eq_mul]
    exact mul_ne_zero hσ hd
  · rintro _ ⟨r, hr, rfl⟩
    show Φ r ∈ τ.total '' P.body O ↔ v (Φ.symm (Φ r)) = 0
    rw [Φ.symm_apply_apply, ← hmem r hr, ← htot r hr]
    exact τ.total.injective.mem_set_image

end Tilt

end Canon.Alexander.Slicing.SlabShear

end
