import Canon.Other.Proofs.Lemmas.Manifold.Marked.PointDisc
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.Plane.StraightGerms

/-!
# Straightening disjoint arcs inside a disc around a marked point

An isotopy supported in a good disc around a marked point carries the parts of finitely many
disjoint arcs inside it onto straight sets: segments in a half disc, or their squares turned by one
angle at an interior point. Two such systems with no common point on the rim meet finitely often
inside the disc.
-/

noncomputable section

open scoped Manifold Topology unitInterval
open Set Filter Metric Function

namespace Canon

/-- The closed upper half of the unit disc. -/
def halfDisc : Set ℂ := {z | 0 ≤ z.im} ∩ closedBall 0 1

lemma convex_halfDisc : Convex ℝ halfDisc :=
  (convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)

lemma isCompact_halfDisc : IsCompact halfDisc :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)

lemma interior_halfDisc : interior halfDisc = {z | 0 < z.im} ∩ ball 0 1 := by
  rw [halfDisc, interior_inter, interior_closedBall _ one_ne_zero, Complex.interior_setOfPred_le_im]

lemma interior_halfDisc_nonempty : (interior halfDisc).Nonempty :=
  ⟨(2⁻¹ : ℝ) * Complex.I, by rw [interior_halfDisc]; norm_num⟩

/-- The open segment between two ends, each the centre or a rim point above the axis, is interior,
unless they are the same point. -/
lemma openSegment_subset_interior_halfDisc {a b : ℂ} (ha : a = 0 ∨ ‖a‖ = 1 ∧ 0 < a.im)
    (hb : b = 0 ∨ ‖b‖ = 1 ∧ 0 < b.im) (hne : a ≠ b) :
    openSegment ℝ a b ⊆ interior halfDisc := by
  have hK : ∀ {c : ℂ}, (c = 0 ∨ ‖c‖ = 1 ∧ 0 < c.im) → 0 ≤ c.im ∧ c ∈ closedBall (0 : ℂ) 1 := by
    rintro c (rfl | ⟨h, h'⟩)
    exacts [⟨le_rfl, by simp⟩, ⟨h'.le, mem_closedBall_zero_iff.2 h.le⟩]
  rw [interior_halfDisc]
  refine subset_inter (fun z hz => ?_) ?_
  · obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    rcases ha with rfl | ⟨-, ha⟩
    · rcases hb with rfl | ⟨-, hb⟩
      · exact absurd rfl hne
      · simp [mul_pos ht hb]
    · nlinarith [mul_pos hs ha, mul_nonneg ht.le (hK hb).1]
  · rw [← interior_closedBall _ one_ne_zero]
    exact (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset (hK ha).2 (hK hb).2 hne

namespace MarkedPointDisc

variable {S : MarkedSurface} {p : S.carrier} (D : MarkedPointDisc p)

/-- The map of the half disc into a disc: scaled, turned, and squared when `n = 2`. -/
def powMap (r : ℝ) (u : ℂ) (n : ℕ) (z : ℂ) : S.carrier := D.map ((r : ℂ) * (u * z ^ n))

/-- The ends of a straight set: one on the rim, the other there or at the centre, rim ends at
points of `A`. -/
def IsStraightEnds (A : Set S.carrier) (r : ℝ) (u : ℂ) (n : ℕ) (q : ℂ × ℂ) : Prop :=
  ‖q.2‖ = 1 ∧ (q.1 = 0 ∨ ‖q.1‖ = 1) ∧ q.1 ≠ q.2 ∧ 0 ≤ q.1.im ∧ 0 ≤ q.2.im ∧
    (n = 2 ∨ 0 < q.2.im) ∧ D.powMap r u n q.2 ∈ A ∧ (‖q.1‖ = 1 → D.powMap r u n q.1 ∈ A)

variable {D} {r : ℝ} {u : ℂ} {n : ℕ}

/-- The power appropriate to the kind of marked point. -/
def IsPower (D : MarkedPointDisc p) (u : ℂ) (n : ℕ) : Prop :=
  ‖u‖ = 1 ∧ (n = 2 ∧ D.model = univ ∨ n = 1 ∧ u = 1 ∧ D.model = {w | 0 ≤ w.im})

/-- The half disc goes into the closed disc. -/
lemma IsPower.mem_closedDisc (h : D.IsPower u n) (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ halfDisc) :
    (r : ℂ) * (u * z ^ n) ∈ D.model ∩ closedBall 0 r := by
  obtain ⟨hu, hn⟩ := h
  refine ⟨?_, ?_⟩
  · rcases hn with ⟨-, hm⟩ | ⟨rfl, rfl, hm⟩ <;> rw [hm]
    · trivial
    · simpa using mul_nonneg hr hz.1
  · rw [mem_closedBall_zero_iff, norm_mul, norm_mul, norm_pow, hu, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz.2))

/-- Straight sets of two systems with no common point of the rim meet finitely often. -/
theorem finite_straight_inter {A B : Set S.carrier} {v : ℂ} (hr : 0 < r) (hR : r ≤ D.radius)
    (hu : D.IsPower u n) (hv : D.IsPower v n) {q q' : ℂ × ℂ}
    (hq : D.IsStraightEnds A r u n q) (hq' : D.IsStraightEnds B r v n q')
    (hAB : Disjoint (A ∩ B) (D.rim r)) :
    (D.powMap r u n '' segment ℝ q.1 q.2 ∩ D.powMap r v n '' segment ℝ q'.1 q'.2).Finite := by
  obtain ⟨q₂, qa, -, qi₁, qi₂, qn, qA, qA'⟩ := hq
  obtain ⟨q₂', qa', qne', qi₁', qi₂', qn', qB, qB'⟩ := hq'
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hK : ∀ {a b : ℂ}, (a = 0 ∨ ‖a‖ = 1) → 0 ≤ a.im → ‖b‖ = 1 → 0 ≤ b.im →
      segment ℝ a b ⊆ halfDisc := fun ha hai hb hbi => convex_halfDisc.segment_subset
    ⟨hai, mem_closedBall_zero_iff.2 (ha.elim (fun h => by simp [h]) fun h => h.le)⟩
    ⟨hbi, mem_closedBall_zero_iff.2 hb.le⟩
  have hrim : ∀ {w b : ℂ}, D.IsPower w n → ‖b‖ = 1 → 0 ≤ b.im → D.powMap r w n b ∈ D.rim r :=
    fun {w b} hw hb hbi => ⟨_, ⟨(hw.mem_closedDisc hr.le
      ⟨hbi, mem_closedBall_zero_iff.2 hb.le⟩).1, by
        simp [hw.1, hb, abs_of_pos hr]⟩, rfl⟩
  have hsep : ∀ {b b' : ℂ}, D.powMap r u n b ∈ A → D.powMap r v n b' ∈ B → ‖b‖ = 1 → 0 ≤ b.im →
      u * b ^ n ≠ v * b' ^ n := fun {b b'} hb hb' hn1 hi e =>
    disjoint_left.1 hAB ⟨hb, by simpa [powMap, e] using hb'⟩ (hrim hu hn1 hi)
  have hn : n = 2 ∨ n = 1 ∧ u = v ∧ 0 < q.2.im ∧ 0 < q'.2.im := by
    rcases hu.2 with ⟨h, -⟩ | ⟨h, e, -⟩
    · exact .inl h
    · rcases hv.2 with ⟨h', -⟩ | ⟨-, e', -⟩
      · exact .inl h'
      · exact .inr ⟨h, e.trans e'.symm, qn.resolve_left (by omega), qn'.resolve_left (by omega)⟩
  refine ((finite_powSegment_inter (p := q.1) hu.1 hv.1 hn q₂ q₂' qa' qne' (hsep qA qB q₂ qi₂)
    fun h => hsep qA (qB' h) q₂ qi₂).image fun w => D.map ((r : ℂ) * w)).subset ?_
  rintro _ ⟨⟨z, hz, rfl⟩, y, hy, e⟩
  have hz' := hu.mem_closedDisc hr.le (hK qa qi₁ q₂ qi₂ hz)
  have hy' := hv.mem_closedDisc hr.le (hK qa' qi₁' q₂' qi₂' hy)
  exact ⟨_, ⟨mem_image_of_mem _ hz, y, hy, mul_left_cancel₀ hr0
    (D.leftInvOn.injOn (closedBall_subset hR hy') (closedBall_subset hR hz') e)⟩, rfl⟩

/-- The coordinate is continuous on the closed disc. -/
lemma continuousAt_coord (hR : r ≤ D.radius) {x : S.carrier}
    (hx : x ∈ D.map '' (D.model ∩ closedBall 0 r)) : ContinuousAt D.coord x := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact (D.mdifferentiableAt w (closedBall_subset hR hw)).continuousAt

/-- Cross-cuts of the half disc over a disc are straightened by an isotopy supported in the disc. -/
theorem exists_straighten_lifts (hr : 0 < r) (hR : r ≤ D.radius) (hu : D.IsPower u n) {κ : Type*}
    (s : Finset κ) {W : κ → ℝ → ℂ} (hW : ∀ j ∈ s, IsConvexCrossCut halfDisc (W j))
    (hends : ∀ j ∈ s, ∀ e : ℝ, e = 0 ∨ e = 1 → W j e = 0 ∨ ‖W j e‖ = 1 ∧ 0 < (W j e).im)
    (hd : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (W j '' Ioo 0 1) (W k '' Ioo 0 1))
    (hpair : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ¬(W j 0 = W k 0 ∧ W j 1 = W k 1) ∧
      ¬(W j 0 = W k 1 ∧ W j 1 = W k 0)) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      (∀ x ∉ D.powMap r u n '' interior halfDisc, φ x = x) ∧
      D.powMap r u n '' interior halfDisc ⊆ D.openDisc r ∧
      ∀ j ∈ s, φ '' (D.powMap r u n '' (W j '' Ioo 0 1)) =
        D.powMap r u n '' openSegment ℝ (W j 0) (W j 1) := by
  have hne : ∀ j ∈ s, W j 0 ≠ W j 1 := fun j hj h => zero_ne_one
    ((hW j hj).injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  obtain ⟨χ, hχ, hχW⟩ := exists_homeomorph_crossCuts_segments s convex_halfDisc isCompact_halfDisc
    hW (fun j hj => openSegment_subset_interior_halfDisc (hends j hj 0 (.inl rfl))
      (hends j hj 1 (.inr rfl)) (hne j hj)) hd hpair
  obtain ⟨H, hH, hHb, h₀, h₁, hout⟩ := exists_alexander_convex convex_halfDisc isCompact_halfDisc
    interior_halfDisc_nonempty χ hχ
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hu0 : u ≠ 0 := fun h => by simpa [h] using hu.1
  have hball : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * (u * z ^ n) ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, norm_mul, norm_pow, hu.1, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    refine mul_lt_of_lt_one_right hr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) ?_)
    rcases hu.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  set G := D.powMap r u n
  set Ω : Set ℂ := {w | n = 2 ∧ -(w / ((r : ℂ) * u)) ∈ Complex.slitPlane ∨
    n = 1 ∧ 0 < (w / ((r : ℂ) * u)).im} with hΩdef
  have hdiv : ∀ z : ℂ, (r : ℂ) * (u * z ^ n) / ((r : ℂ) * u) = z ^ n := fun z => by field_simp
  have hint : ∀ z ∈ interior halfDisc,
      (r : ℂ) * (u * z ^ n) ∈ D.model ∩ ball 0 r ∧ (r : ℂ) * (u * z ^ n) ∈ Ω := by
    intro z hz
    refine ⟨⟨(hu.mem_closedDisc hr.le (interior_subset hz)).1, ?_⟩, ?_⟩ <;>
      rw [interior_halfDisc] at hz
    · exact hball z hz.2
    · rcases hu.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · refine .inl ⟨rfl, ?_⟩
        rw [hdiv, Complex.mem_slitPlane_iff]
        have him : 0 < z.im := hz.1
        rcases eq_or_ne z.re 0 with h | h
        · left
          simp only [sq, Complex.neg_re, Complex.mul_re, h]
          nlinarith [mul_pos him him]
        · right
          simp only [sq, Complex.neg_im, Complex.mul_im, ne_eq, neg_eq_zero]
          rw [show z.re * z.im + z.im * z.re = 2 * (z.re * z.im) by ring]
          exact mul_ne_zero two_ne_zero (mul_ne_zero h him.ne')
      · exact .inr ⟨rfl, by rw [hdiv, pow_one]; exact hz.1⟩
  have hsub : G '' interior halfDisc ⊆ D.openDisc r := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ (hint z hz).1
  have himg : G '' interior halfDisc = D.openDisc r ∩ D.coord ⁻¹' Ω := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨hsub (mem_image_of_mem _ hz), ?_⟩
      show D.coord (D.map _) ∈ Ω
      rw [D.leftInvOn (ball_subset hR (hint z hz).1)]
      exact (hint z hz).2
    · rintro _ ⟨⟨w, hw, rfl⟩, hΩ⟩
      simp only [mem_preimage, D.leftInvOn (ball_subset hR hw)] at hΩ
      set z₀ : ℂ := w / ((r : ℂ) * u) with hz₀
      have hw₀ : (r : ℂ) * (u * z₀) = w := by rw [hz₀]; field_simp
      have hn₀ : ‖z₀‖ < 1 := by
        rw [hz₀, norm_div, norm_mul, hu.1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_lt_one hr]
        exact mem_ball_zero_iff.1 hw.2
      rcases hΩ with ⟨rfl, hs⟩ | ⟨rfl, hi⟩
      · refine ⟨upperSqrt z₀, ?_, by simp [G, powMap, upperSqrt_sq, hw₀]⟩
        rw [interior_halfDisc]
        refine ⟨upperSqrt_im_pos hs, mem_ball_zero_iff.2 ?_⟩
        nlinarith [norm_upperSqrt_sq z₀, norm_nonneg (upperSqrt z₀)]
      · refine ⟨z₀, ?_, by simp [G, powMap, hw₀]⟩
        rw [interior_halfDisc]
        exact ⟨hi, mem_ball_zero_iff.2 hn₀⟩
  have hopen : IsOpen (G '' interior halfDisc) := by
    rw [himg]
    refine ContinuousOn.isOpen_inter_preimage (fun x hx => (continuousAt_coord hR
      (image_mono (inter_subset_inter_right _ ball_subset_closedBall) hx)).continuousWithinAt)
      (D.isOpen_image r hR) ?_
    have hc : Continuous fun w : ℂ => w / ((r : ℂ) * u) := by fun_prop
    refine IsOpen.union ?_ ?_
    · exact isOpen_const.inter (Complex.isOpen_slitPlane.preimage hc.neg)
    · exact isOpen_const.inter (isOpen_lt continuous_const (Complex.continuous_im.comp hc))
  have hinj : InjOn G (interior halfDisc) := by
    intro z hz y hy e
    have e' := D.leftInvOn.injOn (ball_subset hR (hint z hz).1) (ball_subset hR (hint y hy).1) e
    have e'' : z ^ n = y ^ n := mul_left_cancel₀ hu0 (mul_left_cancel₀ hr0 e')
    rw [interior_halfDisc] at hz hy
    rcases hu.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 e'' with h | h
      · exact h
      · have := congrArg Complex.im h
        simp only [Complex.neg_im] at this
        linarith [show 0 < z.im from hz.1, show 0 < y.im from hy.1]
    · simpa using e''
  have hoff : ∀ z ∈ halfDisc, z ∉ interior halfDisc → G z ∉ G '' interior halfDisc := by
    rintro z hz hzi ⟨y, hy, e⟩
    have e' := D.leftInvOn.injOn (ball_subset hR (hint y hy).1)
      (closedBall_subset hR (hu.mem_closedDisc hr.le hz)) e
    obtain ⟨⟨-, hb⟩, hΩ⟩ := hint y hy
    rw [e'] at hb hΩ
    rw [interior_halfDisc] at hzi
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz.2) with h1 | h1
    · have him : z.im = 0 := by
        by_contra h
        exact hzi ⟨lt_of_le_of_ne hz.1 (Ne.symm h), mem_ball_zero_iff.2 h1⟩
      rcases hΩ with ⟨rfl, hs⟩ | ⟨rfl, hi⟩
      · rw [hdiv, Complex.mem_slitPlane_iff] at hs
        simp [sq, Complex.mul_re, Complex.mul_im, him] at hs
        nlinarith [mul_self_nonneg z.re]
      · rw [hdiv, pow_one, him] at hi
        exact lt_irrefl _ hi
    · rw [mem_ball_zero_iff, norm_mul, norm_mul, norm_pow, hu.1, h1, one_pow, one_mul, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.le] at hb
      exact lt_irrefl _ hb
  have hcont : ContinuousOn G halfDisc :=
    D.continuousOn_map.comp (by fun_prop) fun z hz =>
      closedBall_subset hR (hu.mem_closedDisc hr.le hz)
  obtain ⟨φ, hφ, hφo, hφG⟩ := exists_isIsotopicToId_of_supported isCompact_halfDisc
    interior_subset hcont hinj hopen hoff hH hHb h₀ hout fun t z hz hm => by
      exfalso
      have h0 := D.eq_of_marked _ (ball_subset hR (hint z hz).1) hm
      have hz0 : z ^ n = 0 := by simpa [hr0, hu0] using h0
      rw [interior_halfDisc] at hz
      have hz1 : (0 : ℝ) < z.im := hz.1
      rw [eq_zero_of_pow_eq_zero hz0, Complex.zero_im] at hz1
      exact lt_irrefl _ hz1
  refine ⟨φ, hφ, hφo, hsub, fun j hj => ?_⟩
  have hsubK : W j '' Ioo 0 1 ⊆ halfDisc := fun z ⟨t, ht, e⟩ =>
    e ▸ interior_subset ((hW j hj).mapsTo ht)
  show φ '' (G '' (W j '' Ioo 0 1)) = G '' openSegment ℝ (W j 0) (W j 1)
  rw [← hχW j hj, image_image φ G, image_image G χ]
  exact image_congr fun t ht => by rw [hφG _ (hsubK ht), h₁]

/-! ### The pieces in the coordinate of the disc -/

variable {ι : Type*} {a : ι → IdealArc S} {avoid : Set S.carrier}

/-- A piece in the coordinate of the disc, scaled to the unit disc and interval. -/
def pieceCoord (D : MarkedPointDisc p) (a : ι → IdealArc S) (r : ℝ) (j : ι × ℝ × ℝ) (t : ℝ) : ℂ :=
  D.coord (a j.1 (j.2.1 + t * (j.2.2 - j.2.1))) / r

/-- In the coordinate a piece is an arc of the unit disc through the model, with ends at the rim or
the centre, which it meets only there. -/
lemma IsGoodRadius.pieceCoord_spec (h : D.IsGoodRadius a avoid r) (hint : ∀ i, (a i).IsInterior)
    (hmid : ∀ i, a i (1 / 2) ∉ D.openDisc r) (hpm : p ∈ S.marked) {j : ι × ℝ × ℝ}
      (hj : D.IsPiece (a j.1) r j.2) :
    ContinuousOn (D.pieceCoord a r j) (Icc 0 1) ∧ InjOn (D.pieceCoord a r j) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (r : ℂ) * D.pieceCoord a r j t ∈ D.model ∩ closedBall 0 r ∧
      D.map ((r : ℂ) * D.pieceCoord a r j t) = a j.1 (j.2.1 + t * (j.2.2 - j.2.1))) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < ‖D.pieceCoord a r j t‖ ∧ ‖D.pieceCoord a r j t‖ < 1) ∧
    (∀ e : ℝ, e = 0 ∨ e = 1 → ‖D.pieceCoord a r j e‖ = 1 ∨ D.pieceCoord a r j e = 0) ∧
    (‖D.pieceCoord a r j 0‖ = 1 ∨ ‖D.pieceCoord a r j 1‖ = 1) ∧
    (p ∈ S.boundary → ∀ t ∈ Icc (0 : ℝ) 1,
      D.pieceCoord a r j t ≠ 0 → 0 < (D.pieceCoord a r j t).im) := by
  obtain ⟨i, u, v⟩ := j
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
  obtain ⟨huv, hmaps, hu, hv⟩ := id hj
  obtain ⟨hu0, hv1⟩ := hj.bounds
  simp only at huv hmaps hu hv hu0 hv1
  set par : ℝ → ℝ := fun t => u + t * (v - u) with hpar
  have hparI : ∀ t ∈ Icc (0 : ℝ) 1, par t ∈ Icc u v := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hparo : ∀ t ∈ Ioo (0 : ℝ) 1, par t ∈ Ioo u v := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hpar01 : ∀ t ∈ Icc (0 : ℝ) 1, par t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    Icc_subset_Icc hu0 hv1 (hparI t ht)
  have hpar0 : par 0 = u := by simp [hpar]
  have hpar1 : par 1 = v := by simp [hpar]
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, a i (par t) ∈ D.map '' (D.model ∩ closedBall 0 r) := by
    intro t ht
    have hp : p ∈ D.map '' (D.model ∩ closedBall 0 r) :=
      ⟨0, ⟨D.zero_mem_model, mem_closedBall_self h.pos.le⟩, D.map_zero⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · rw [hpar0]
      rcases hu with ⟨-, hu⟩ | ⟨rfl, hu⟩
      · rw [image_closedBall_eq]; exact .inr hu
      · rw [hu]; exact hp
    · rw [hpar1]
      rcases hv with ⟨-, hv⟩ | ⟨rfl, hv⟩
      · rw [image_closedBall_eq]; exact .inr hv
      · rw [hv]; exact hp
    · rw [image_closedBall_eq]; exact .inl (hmaps (hparo t ht))
  have hval : ∀ t, (r : ℂ) * D.pieceCoord a r (i, u, v) t = D.coord (a i (par t)) := fun t => by
    simp only [pieceCoord, hpar]; field_simp
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, (r : ℂ) * D.pieceCoord a r (i, u, v) t ∈
      D.model ∩ closedBall 0 r ∧ D.map ((r : ℂ) * D.pieceCoord a r (i, u, v) t) = a i (par t) := by
    intro t ht
    obtain ⟨w, hw, e⟩ := hcl t ht
    rw [hval, ← e, D.leftInvOn (closedBall_subset h.le_radius hw)]
    exact ⟨hw, rfl⟩
  have hnorm : ∀ t, ‖(r : ℂ) * D.pieceCoord a r (i, u, v) t‖ =
      r * ‖D.pieceCoord a r (i, u, v) t‖ := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
  have hends : ∀ e : ℝ, e = 0 ∨ e = 1 → (par e ∈ Ioo (0 : ℝ) 1 ∧
      ‖D.pieceCoord a r (i, u, v) e‖ = 1) ∨
      (par e = e ∧ D.pieceCoord a r (i, u, v) e = 0) := by
    intro e he
    have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    obtain ⟨hw, hmap⟩ := hback e heI
    have hcase : par e ∈ Ioo (0 : ℝ) 1 ∧ a i (par e) ∈ D.rim r ∨ par e = e ∧ a i (par e) = p := by
      rcases he with rfl | rfl
      · rw [hpar0]
        rcases hu with hu | ⟨rfl, hu⟩
        exacts [.inl hu, .inr ⟨rfl, hu⟩]
      · rw [hpar1]
        rcases hv with hv | ⟨rfl, hv⟩
        exacts [.inl hv, .inr ⟨rfl, hv⟩]
    rcases hcase with ⟨hI, y, hy, hy'⟩ | ⟨hI, hp⟩
    · refine .inl ⟨hI, ?_⟩
      have hyn := mem_sphere_zero_iff_norm.1 hy.2
      rw [D.leftInvOn.injOn (sphere_subset h.le_radius hy) (closedBall_subset h.le_radius hw)
        (hy'.trans hmap.symm), hnorm] at hyn
      exact (mul_eq_left₀ h.pos.ne').1 hyn
    · refine .inr ⟨hI, ?_⟩
      have e0 := D.leftInvOn.injOn (closedBall_subset h.le_radius hw)
        ⟨D.zero_mem_model, mem_closedBall_self D.radius_pos.le⟩
        ((hmap.trans hp).trans D.map_zero.symm)
      exact (mul_eq_zero.1 e0).resolve_left hr0
  have hrim : par 0 ∈ Ioo (0 : ℝ) 1 ∨ par 1 ∈ Ioo (0 : ℝ) 1 := by
    rw [hpar0, hpar1]
    rcases hu with ⟨hu, -⟩ | ⟨rfl, -⟩
    · exact .inl hu
    rcases hv with ⟨hv, -⟩ | ⟨rfl, -⟩
    · exact .inr hv
    · exact absurd (hmaps ⟨by norm_num, by norm_num⟩) (hmid i)
  refine ⟨?_, fun s hs t ht e => ?_, hback, fun t ht => ?_, fun e he => (hends e he).imp
    And.right And.right, ?_, fun hb t ht hne => ?_⟩
  · refine ContinuousOn.div_const ?_ _
    intro t ht
    exact (continuousAt_coord h.le_radius (hcl t ht)).comp_continuousWithinAt (f := a i ∘ par)
      (((a i).continuousOn.comp (f := par) (by fun_prop) hpar01) t ht)
  · have ea : a i (par s) = a i (par t) := by rw [← (hback s hs).2, ← (hback t ht).2, e]
    suffices par s = par t by
      simp only [hpar] at this
      nlinarith
    have hmarked : ∀ x ∈ Icc (0 : ℝ) 1, (x = 0 ∨ x = 1) → a i x ∈ S.marked := by
      rintro x - (rfl | rfl)
      exacts [(a i).zero_mem, (a i).one_mem]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hpar01 s hs) with hx | hx | hx <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hpar01 t ht) with hy | hy | hy
    all_goals first
      | exact (a i).injOn hx hy ea
      | exact hx.trans hy.symm
      | exact absurd (ea ▸ hmarked _ (hpar01 s hs) (by simp [hx])) ((a i).notMem_marked _ hy)
      | exact absurd (ea ▸ hmarked _ (hpar01 t ht) (by simp [hy])) ((a i).notMem_marked _ hx)
      | skip
    all_goals
      exfalso
      obtain ⟨h₀, h₁⟩ := hparI s hs
      obtain ⟨h₂, h₃⟩ := hparI t ht
      rw [hpar0, hpar1] at hrim
      rcases hrim with ⟨h₄, h₅⟩ | ⟨h₄, h₅⟩ <;> linarith
  · obtain ⟨hw, hmap⟩ := hback t (Ioo_subset_Icc_self ht)
    obtain ⟨y, hy, hy'⟩ := hmaps (hparo t ht)
    have hyw := D.leftInvOn.injOn (ball_subset h.le_radius hy) (closedBall_subset h.le_radius hw)
      (hy'.trans hmap.symm)
    refine ⟨norm_pos_iff.2 fun h0 => ?_, ?_⟩
    · rw [h0, mul_zero, D.map_zero] at hmap
      exact (a i).notMem_marked (par t) (Ioo_subset_Ioo hu0 hv1 (hparo t ht))
        (hmap ▸ (hpm : p ∈ S.marked))
    · have := mem_ball_zero_iff.1 hy.2
      rw [hyw, hnorm] at this
      exact (mul_lt_iff_lt_one_right h.pos).1 this
  · rcases hrim with hr | hr
    · exact .inl (((hends 0 (.inl rfl)).resolve_right fun h => by linarith [h.1, hr.1]).2)
    · exact .inr (((hends 1 (.inr rfl)).resolve_right fun h => by linarith [h.1, hr.2]).2)
  · obtain ⟨hw, hmap⟩ := hback t ht
    have him : 0 ≤ (D.pieceCoord a r (i, u, v) t).im := by
      rcases D.cases with ⟨-, hi⟩ | ⟨hm, -⟩
      · exact absurd hi ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right hb)
      · have := hm ▸ hw.1
        rw [mem_ofPred_eq, Complex.im_ofReal_mul] at this
        exact (mul_nonneg_iff_right_nonneg_of_pos h.pos).1 this
    refine lt_of_le_of_ne him fun h0 => ?_
    have hI : par t ∈ Ioo (0 : ℝ) 1 := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
      · exact ((hends 0 (.inl rfl)).resolve_right fun h => hne h.2).1
      · exact ((hends 1 (.inr rfl)).resolve_right fun h => hne h.2).1
      · exact Ioo_subset_Ioo hu0 hv1 (hparo t ht)
    have hbd := D.map_boundary hb _ (closedBall_subset h.le_radius hw)
      (by rw [Complex.im_ofReal_mul, ← h0, mul_zero])
    rw [hmap] at hbd
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
      (hint i (mem_image_of_mem _ hI)) hbd

/-- The power is determined by the marked point. -/
lemma IsPower.power_eq {v : ℂ} {m : ℕ} (hu : D.IsPower u n) (hv : D.IsPower v m) : n = m := by
  rcases hu.2 with ⟨rfl, h⟩ | ⟨rfl, -, h⟩ <;> rcases hv.2 with ⟨rfl, h'⟩ | ⟨rfl, -, h'⟩
  · rfl
  · have hc : -Complex.I ∈ ({w | 0 ≤ w.im} : Set ℂ) := (h.symm.trans h') ▸ mem_univ _
    simp at hc
    norm_num at hc
  · have hc : -Complex.I ∈ ({w | 0 ≤ w.im} : Set ℂ) := (h'.symm.trans h) ▸ mem_univ _
    simp at hc
    norm_num at hc
  · rfl

/-- **Straightening inside a disc**: an isotopy supported in a good disc carries the parts of
finitely many disjoint interior arcs inside it onto finitely many straight sets. At an interior
point two ends of arcs are asked for, to start from. -/
theorem IsGoodRadius.exists_straighten [Finite ι] (h : D.IsGoodRadius a avoid r)
    (hpm : p ∈ S.marked) (hint : ∀ i, (a i).IsInterior)
    (hd : Pairwise fun i i' => Disjoint (a i).inner (a i').inner)
    (hmid : ∀ i, a i (1 / 2) ∉ D.openDisc r)
    (hgerm : p ∈ S.interior → ∃ e e' : ι × Bool, e ≠ e' ∧
      a e.1 (if e.2 then 1 else 0) = p ∧ a e'.1 (if e'.2 then 1 else 0) = p) :
    ∃ (φ : S.carrier ≃ₜ S.carrier) (u : ℂ) (n : ℕ) (P : Set (ℂ × ℂ)), D.IsPower u n ∧
      MarkedSurface.IsIsotopicToId φ ∧ (∀ x ∉ D.openDisc r, φ x = x) ∧ P.Finite ∧
      (∀ q ∈ P, D.IsStraightEnds (⋃ i, (a i).inner) r u n q) ∧
      φ '' (⋃ i, (a i).inner) ∩ D.openDisc r ⊆ ⋃ q ∈ P, D.powMap r u n '' segment ℝ q.1 q.2 := by
  classical
  have hfin : {j : ι × ℝ × ℝ | D.IsPiece (a j.1) r j.2}.Finite :=
    (finite_iUnion fun i => ((finite_singleton i).prod (h.finite_isPiece i))).subset
      fun j hj => mem_iUnion.2 ⟨j.1, rfl, hj⟩
  set s := hfin.toFinset
  have hs : ∀ j, j ∈ s ↔ D.IsPiece (a j.1) r j.2 := fun j => hfin.mem_toFinset
  set w := D.pieceCoord a r
  have spec := fun j (hj : j ∈ s) => h.pieceCoord_spec hint hmid hpm ((hs j).1 hj)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
  -- a parameter of a rim end is inside the unit interval
  have hrimpar : ∀ j ∈ s, ∀ e ∈ Icc (0 : ℝ) 1, ‖w j e‖ = 1 →
      j.2.1 + e * (j.2.2 - j.2.1) ∈ Ioo (0 : ℝ) 1 := by
    intro j hj e he hn
    obtain ⟨hb, hmap⟩ := (spec j hj).2.2.1 e he
    obtain ⟨b₀, b₁⟩ := ((hs j).1 hj).bounds
    have hI : j.2.1 + e * (j.2.2 - j.2.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [he.1, ((hs j).1 hj).1], by nlinarith [he.2, ((hs j).1 hj).1]⟩
    have hnm : a j.1 (j.2.1 + e * (j.2.2 - j.2.1)) ∉ S.marked := fun hm => by
      have h0 := D.eq_of_marked _ (closedBall_subset h.le_radius hb) (hmap.symm ▸ hm)
      rw [show w j e = 0 from (mul_eq_zero.1 h0).resolve_left hr0, norm_zero] at hn
      exact zero_ne_one hn
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hI with e' | e' | e'
    exacts [absurd (e'.symm ▸ (a j.1).zero_mem) hnm, absurd (e'.symm ▸ (a j.1).one_mem) hnm, e']
  have hA : ∀ j ∈ s, ∀ e ∈ Icc (0 : ℝ) 1, ‖w j e‖ = 1 →
      D.map ((r : ℂ) * w j e) ∈ ⋃ i, (a i).inner := fun j hj e he hn =>
    mem_iUnion.2 ⟨j.1, ((spec j hj).2.2.1 e he).2 ▸ mem_image_of_mem _ (hrimpar j hj e he hn)⟩
  have hparam : ∀ j ∈ s, ∀ k ∈ s, ∀ t t' : ℝ, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      j.2.1 + t * (j.2.2 - j.2.1) ∈ Ioo (0 : ℝ) 1 → k.2.1 + t' * (k.2.2 - k.2.1) ∈ Ioo (0 : ℝ) 1 →
      w j t = w k t' →
      j.1 = k.1 ∧ j.2.1 + t * (j.2.2 - j.2.1) = k.2.1 + t' * (k.2.2 - k.2.1) := by
    intro j hj k hk t t' ht ht' hI hI' e
    have e₁ := ((spec j hj).2.2.1 t ht).2
    rw [show D.pieceCoord a r j t = w k t' from e, ((spec k hk).2.2.1 t' ht').2] at e₁
    have hjk : j.1 = k.1 := by_contra fun hne =>
      disjoint_left.1 (hd hne) (mem_image_of_mem _ hI) (e₁ ▸ mem_image_of_mem _ hI')
    exact ⟨hjk, (a j.1).injOn hI hI' (by rw [← e₁, hjk])⟩
  have hio : ∀ j ∈ s, ∀ t ∈ Ioo (0 : ℝ) 1,
      j.2.1 + t * (j.2.2 - j.2.1) ∈ Ioo j.2.1 j.2.2 ∧
      j.2.1 + t * (j.2.2 - j.2.1) ∈ Ioo (0 : ℝ) 1 := fun j hj t ht => by
    have h' := (hs j).1 hj
    have hm : j.2.1 + t * (j.2.2 - j.2.1) ∈ Ioo j.2.1 j.2.2 :=
      ⟨by nlinarith [ht.1, h'.1], by nlinarith [ht.2, h'.1]⟩
    exact ⟨hm, Ioo_subset_Ioo h'.bounds.1 h'.bounds.2 hm⟩
  -- different pieces meet at most at the centre
  have hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      w j t = w k t' → w j t = 0 := by
    intro j hj k hk hne t ht t' ht' e
    by_contra h0
    have h0' : w k t' ≠ 0 := e ▸ h0
    rcases lt_or_ge ‖w j t‖ 1 with hlt | hge
    · have inner : ∀ l ∈ s, ∀ x ∈ Icc (0 : ℝ) 1, w l x ≠ 0 → ‖w l x‖ < 1 → x ∈ Ioo (0 : ℝ) 1 := by
        intro l hl x hx hne' hlt'
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx'
        · exact ((spec l hl).2.2.2.2.1 0 (.inl rfl)).elim (fun h => absurd h hlt'.ne)
            fun h => absurd h hne'
        · exact ((spec l hl).2.2.2.2.1 1 (.inr rfl)).elim (fun h => absurd h hlt'.ne)
            fun h => absurd h hne'
        · exact hx'
      obtain ⟨m₁, i₁⟩ := hio j hj t (inner j hj t ht h0 hlt)
      obtain ⟨m₂, i₂⟩ := hio k hk t' (inner k hk t' ht' h0' (e ▸ hlt))
      obtain ⟨hjk, hpp⟩ := hparam j hj k hk t t' ht ht' i₁ i₂ e
      refine hne (Prod.ext hjk (((hs j).1 hj).eq_of_mem h.le_radius (s := _) ?_ m₁ (hpp ▸ m₂)))
      exact hjk ▸ (hs k).1 hk
    · have hn : ‖w j t‖ = 1 := by
        refine le_antisymm ?_ hge
        have hb := mem_closedBall_zero_iff.1 ((spec j hj).2.2.1 t ht).1.2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le] at hb
        exact (mul_le_iff_le_one_right h.pos).1 hb
      have hend : ∀ l ∈ s, ∀ x ∈ Icc (0 : ℝ) 1, ‖w l x‖ = 1 → x = 0 ∨ x = 1 := fun l hl x hx hn' =>
        (eq_endpoints_or_mem_Ioo_of_mem_Icc hx).imp_right fun h' => h'.resolve_right fun h'' =>
          ((spec l hl).2.2.2.1 x h'').2.ne hn'
      obtain ⟨hjk, hpp⟩ := hparam j hj k hk t t' ht ht' (hrimpar j hj t ht hn)
        (hrimpar k hk t' ht' (e ▸ hn)) e
      obtain ⟨hb, hmap⟩ := (spec j hj).2.2.1 t ht
      refine hne (Prod.ext hjk (h.eq_of_rim_end ((hs j).1 hj) (hjk ▸ (hs k).1 hk)
        (s := j.2.1 + t * (j.2.2 - j.2.1)) ?_ (hrimpar j hj t ht hn) ?_ ?_))
      · exact hmap ▸ ⟨_, ⟨hb.1, mem_sphere_zero_iff_norm.2 (by rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h.pos.le, show ‖D.pieceCoord a r j t‖ = 1 from hn, mul_one])⟩, rfl⟩
      · rcases hend j hj t ht hn with rfl | rfl <;> simp
      · rw [hpp]
        rcases hend k hk t' ht' (e ▸ hn) with rfl | rfl <;> simp
  have hdis : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (w j '' Ioo 0 1) (w k '' Ioo 0 1) := by
    intro j hj k hk hne
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
    exact norm_pos_iff.1 ((spec j hj).2.2.2.1 t ht).1
      (hsep j hj k hk hne t (Ioo_subset_Icc_self ht) t' (Ioo_subset_Icc_self ht') e.symm)
  have hpair : ∀ j ∈ s, ∀ k ∈ s, j ≠ k →
      ¬(w j 0 = w k 0 ∧ w j 1 = w k 1) ∧ ¬(w j 0 = w k 1 ∧ w j 1 = w k 0) := by
    intro j hj k hk hne
    constructor <;> rintro ⟨e₀, e₁⟩ <;>
      have h₀ := hsep j hj k hk hne 0 (by simp) _ (by simp) e₀ <;>
      have h₁ := hsep j hj k hk hne 1 (by simp) _ (by simp) e₁ <;>
      rcases (spec j hj).2.2.2.2.2.1 with h | h <;> simp [w, h₀, h₁] at h h₀ h₁
  -- points of the arcs in the disc lie on pieces
  have hcover : ∀ y ∈ (⋃ i, (a i).inner) ∩ D.openDisc r,
      ∃ j ∈ s, ∃ t ∈ Ioo (0 : ℝ) 1, D.map ((r : ℂ) * w j t) = y := by
    rintro y ⟨hy, hyD⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨J, hJ, hxJ⟩ := h.exists_isPiece i hx hyD
    have hlt : J.1 < J.2 := hJ.1
    refine ⟨(i, J), (hs _).2 hJ, (x - J.1) / (J.2 - J.1),
      ⟨div_pos (by linarith [hxJ.1]) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith [hxJ.2])⟩,
      ?_⟩
    rw [((spec _ ((hs _).2 hJ)).2.2.1 _ ⟨(div_pos (by linarith [hxJ.1]) (by linarith)).le,
      ((div_lt_one (by linarith)).2 (by linarith [hxJ.2])).le⟩).2]
    congr 1
    field_simp [(by linarith : J.2 - J.1 ≠ 0)]
    ring
  -- the rim end of a straightened piece is put second
  have hordered : ∀ {u : ℂ} {n : ℕ}, D.IsPower u n → ∀ W : (ι × ℝ × ℝ) → ℝ → ℂ, ∀ j ∈ s,
      (∀ e : ℝ, e = 0 ∨ e = 1 → W j e = 0 ∧ w j e = 0 ∨ ‖W j e‖ = 1 ∧ 0 < (W j e).im ∧
        ‖w j e‖ = 1 ∧ (r : ℂ) * (u * W j e ^ n) = (r : ℂ) * w j e) →
      W j 0 ≠ W j 1 →
      ∃ q, D.IsStraightEnds (⋃ i, (a i).inner) r u n q ∧
        segment ℝ q.1 q.2 = segment ℝ (W j 0) (W j 1) := by
    intro u n hu W j hj hW hne
    have good : ∀ e e' : ℝ, (e = 0 ∨ e = 1) → (e' = 0 ∨ e' = 1) → ‖W j e'‖ = 1 → W j e ≠ W j e' →
        D.IsStraightEnds (⋃ i, (a i).inner) r u n (W j e, W j e') := by
      intro e e' he he' hn hne'
      have hmemI : ∀ {e : ℝ}, e = 0 ∨ e = 1 → e ∈ Icc (0 : ℝ) 1 := by
        rintro e (rfl | rfl) <;> simp
      obtain ⟨-, hi', hn', hm'⟩ := (hW e' he').resolve_left fun h => by simp [h.1] at hn
      refine ⟨hn, (hW e he).imp And.left And.left, hne', ?_, hi'.le, .inr hi',
        by rw [powMap, hm']; exact hA j hj e' (hmemI he') hn', fun h1 => ?_⟩
      · rcases hW e he with ⟨h, -⟩ | h
        exacts [by simp [h], h.2.1.le]
      · obtain ⟨-, -, hn₀, hm₀⟩ := (hW e he).resolve_left fun h => by simp [h.1] at h1
        rw [powMap, hm₀]; exact hA j hj e (hmemI he) hn₀
    rcases hW 1 (.inr rfl) with ⟨h1, -⟩ | h1
    · refine ⟨(W j 1, W j 0), good 1 0 (.inr rfl) (.inl rfl) ?_ hne.symm, segment_symm ℝ _ _⟩
      exact ((hW 0 (.inl rfl)).resolve_left fun h0 => hne (h0.1.trans h1.symm)).1
    · exact ⟨_, good 0 1 (.inl rfl) (.inr rfl) h1.1 hne, rfl⟩
  rcases D.cases with ⟨hmodel, hpi⟩ | ⟨hmodel, hpb⟩
  swap
  · -- at the boundary the pieces are cross-cuts of the half disc
    have hu : D.IsPower 1 1 := ⟨norm_one, .inr ⟨rfl, rfl, hmodel⟩⟩
    have hends : ∀ j ∈ s, ∀ e : ℝ, e = 0 ∨ e = 1 → w j e = 0 ∨ ‖w j e‖ = 1 ∧ 0 < (w j e).im :=
      fun j hj e he => ((spec j hj).2.2.2.2.1 e he).symm.imp id fun hn => ⟨hn,
        (spec j hj).2.2.2.2.2.2 hpb e (by rcases he with rfl | rfl <;> simp)
          fun h0 => by simp [w, h0] at hn⟩
    have hcut : ∀ j ∈ s, IsConvexCrossCut halfDisc (w j) := by
      intro j hj
      obtain ⟨hc, hi, -, hlt, -, -, him⟩ := spec j hj
      have hfr : ∀ e : ℝ, e = 0 ∨ e = 1 → w j e ∈ frontier halfDisc := fun e he => by
        rw [isCompact_halfDisc.isClosed.frontier_eq, interior_halfDisc]
        rcases hends j hj e he with h0 | ⟨h1, h2⟩
        · simp [h0, halfDisc]
        · simp [halfDisc, h1, h2.le]
      exact ⟨hc, hi, hfr 0 (.inl rfl), hfr 1 (.inr rfl), fun t ht => by
        rw [interior_halfDisc]
        exact ⟨him hpb t (Ioo_subset_Icc_self ht) (norm_pos_iff.1 (hlt t ht).1),
          mem_ball_zero_iff.2 (hlt t ht).2⟩⟩
    obtain ⟨φ, hφ, hφo, hsub, hφW⟩ :=
      exists_straighten_lifts h.pos h.le_radius hu s hcut hends hdis hpair
    have hq : ∀ j : s, ∃ q, D.IsStraightEnds (⋃ i, (a i).inner) r 1 1 q ∧
        segment ℝ q.1 q.2 = segment ℝ (w j 0) (w j 1) := fun j => hordered hu w j j.2
      (fun e he => (hends j j.2 e he).imp (fun h => ⟨h, h⟩) fun h => ⟨h.1, h.2, h.1, by simp⟩)
      fun e => zero_ne_one ((spec j j.2).2.1 (by simp) (by simp) e)
    choose q hq hqseg using hq
    refine ⟨φ, 1, 1, range q, hu, hφ, fun x hx => hφo x fun h => hx (hsub h), finite_range _,
      by rintro _ ⟨j, rfl⟩; exact hq j, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hyD⟩
    have hyD' : y ∈ D.openDisc r := by
      by_contra hn
      rw [hφo y fun h => hn (hsub h)] at hyD
      exact hn hyD
    obtain ⟨j, hj, t, ht, rfl⟩ := hcover y ⟨hy, hyD'⟩
    refine mem_iUnion₂.2 ⟨q ⟨j, hj⟩, mem_range_self _, ?_⟩
    rw [hqseg]
    refine image_mono (openSegment_subset_segment ℝ _ _) ((hφW j hj).subset (mem_image_of_mem φ ?_))
    exact ⟨_, mem_image_of_mem _ ht, by simp [powMap]⟩
  -- at an interior point one end is first made a radius
  have hgermpiece : ∀ e : ι × Bool, a e.1 (if e.2 then 1 else 0) = p → ∃ j ∈ s, j.1 = e.1 ∧
      (if e.2 then j.2.2 = 1 else j.2.1 = 0) ∧
      w j (if e.2 then 1 else 0) = 0 := by
    rintro ⟨i, b⟩ he
    set e₀ : ℝ := if b then 1 else 0
    have he₀ : e₀ ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [e₀]
    have hDp : D.openDisc r ∈ 𝓝 p := (D.isOpen_image r h.le_radius).mem_nhds
      ⟨0, ⟨D.zero_mem_model, mem_ball_self h.pos⟩, D.map_zero⟩
    have hnear : ∀ᶠ t in 𝓝[Icc 0 1] e₀, a i t ∈ D.openDisc r :=
      ((a i).continuousOn e₀ he₀).eventually (show D.openDisc r ∈ 𝓝 (a i e₀) from he.symm ▸ hDp)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hnear
    obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < ε :=
      ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    have hclose : ∀ t ∈ Ioo (0 : ℝ) 1, |t - e₀| ≤ δ → a i t ∈ D.openDisc r := fun t ht hd' =>
      hsub ⟨by rw [mem_ball, Real.dist_eq]; exact hd'.trans_lt hδε, Ioo_subset_Icc_self ht⟩
    have hnorim : ∀ t ∈ Ioo (0 : ℝ) 1, |t - e₀| ≤ δ → a i t ∉ D.rim r := fun t ht hd' =>
      (disjoint_openDisc_rim h.le_radius).notMem_of_mem_left (hclose t ht hd')
    obtain ⟨x, hx, hxd⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, |x - e₀| = δ := by
      cases b
      · exact ⟨δ, ⟨hδ0, hδ1⟩, by simp [e₀, abs_of_pos hδ0]⟩
      · exact ⟨1 - δ, ⟨by linarith, by linarith⟩, by simp [e₀, abs_of_pos hδ0]⟩
    obtain ⟨J, hJ, hxJ⟩ := h.exists_isPiece i hx (hclose x hx hxd.le)
    have hJe : if b then J.2 = 1 else J.1 = 0 := by
      obtain ⟨-, -, h₁, h₂⟩ := hJ
      cases b
      · refine (h₁.resolve_left fun hu => hnorim J.1 hu.1 ?_ hu.2).1
        simp [e₀] at hxd ⊢
        rw [abs_of_pos hu.1.1]
        rw [abs_of_pos hx.1] at hxd
        linarith [hxJ.1]
      · refine (h₂.resolve_left fun hv => hnorim J.2 hv.1 ?_ hv.2).1
        simp [e₀] at hxd ⊢
        rw [abs_sub_comm, abs_of_pos (by linarith [hv.1.2])]
        rw [abs_sub_comm, abs_of_pos (by linarith [hx.2])] at hxd
        linarith [hxJ.2]
    refine ⟨(i, J), (hs _).2 hJ, rfl, hJe, ?_⟩
    · have hJend : (i, J).2.1 + e₀ * ((i, J).2.2 - (i, J).2.1) = e₀ := by
        cases b <;> simp [e₀] at hJe ⊢ <;> linarith
      obtain ⟨hb, hmap⟩ := (spec (i, J) ((hs (i, J)).2 hJ)).2.2.1 e₀ he₀
      rw [hJend, he] at hmap
      have h0 := D.eq_of_marked _ (closedBall_subset h.le_radius hb) (hmap.symm ▸ hpm)
      exact (mul_eq_zero.1 h0).resolve_left hr0
  obtain ⟨e, e', hee, he, he'⟩ := hgerm hpi
  obtain ⟨j₀, hj₀, hj₀i, hj₀e, hw₀⟩ := hgermpiece e he
  obtain ⟨j₁, hj₁, hj₁i, hj₁e, hw₁⟩ := hgermpiece e' he'
  have hone : ∀ j ∈ s, ∀ b : Bool, w j (if b then 1 else 0) = 0 →
      ‖w j (if b then 0 else 1)‖ = 1 := fun j hj b hz => by
    cases b <;> simp at hz ⊢
    · exact ((spec j hj).2.2.2.2.2.1).resolve_left fun h' => by simp [w, hz] at h'
    · exact ((spec j hj).2.2.2.2.2.1).resolve_right fun h' => by simp [w, hz] at h'
  have h01 : j₀ ≠ j₁ := by
    rintro rfl
    refine hee (Prod.ext (hj₀i.symm.trans hj₁i) ?_)
    by_contra hne
    have h₁' := hone j₀ hj₀ e.2 hw₀
    cases hb : e.2 <;> cases hb' : e'.2 <;> simp [hb, hb'] at hw₀ hw₁ h₁' hne <;>
      simp [hw₁] at h₁'
  set par : Bool → ℝ → ℝ := fun b t => if b then t else 1 - t with hpar
  have hparI : ∀ b, MapsTo (par b) (Icc 0 1) (Icc 0 1) := fun b t ht => by
    cases b <;> simp [par] <;> constructor <;> linarith [ht.1, ht.2]
  have hparo : ∀ b, par b '' Ioo 0 1 = Ioo (0 : ℝ) 1 := fun b => by
    cases b <;> simp [par]
  set Γ : (ι × ℝ × ℝ) → Bool → ℝ → ℂ := fun j b t => w j (par b t)
  have hΓ : ∀ j ∈ s, ∀ b : Bool, w j (if b then 1 else 0) = 0 →
      ContinuousOn (Γ j b) (Icc 0 1) ∧ InjOn (Γ j b) (Icc 0 1) ∧ ‖Γ j b 0‖ = 1 ∧ Γ j b 1 = 0 ∧
        MapsTo (Γ j b) (Ioo 0 1) (ball 0 1) := by
    intro j hj b hz
    obtain ⟨hc, hi, -, hlt, -⟩ := spec j hj
    refine ⟨hc.comp (by cases b <;> simp [par] <;> fun_prop) (hparI b),
      hi.comp (fun x _ y _ hxy => by cases b <;> simp [par] at hxy <;> linarith) (hparI b), ?_, ?_,
      fun t ht => mem_ball_zero_iff.2 (hlt _ ((hparo b).subset (mem_image_of_mem _ ht))).2⟩
    · have := hone j hj b hz
      cases b <;> simpa [Γ, par] using this
    · cases b <;> simpa [Γ, par] using hz
  obtain ⟨c₀, i₀, n₀, z₀, m₀⟩ := hΓ j₀ hj₀ e.2 hw₀
  obtain ⟨c₁, i₁, n₁, z₁, m₁⟩ := hΓ j₁ hj₁ e'.2 hw₁
  obtain ⟨χ, hχ, hχ0, hχΓ⟩ := exists_homeomorph_slit c₀ c₁ i₀ i₁ n₀ n₁ z₀ z₁ m₀ m₁
    fun t ht t' ht' e'' => by
      have h0 : Γ j₀ e.2 t = 0 :=
        hsep j₀ hj₀ j₁ hj₁ h01 _ (hparI _ ht) _ (hparI _ ht') e''
      exact ⟨i₀ ht (right_mem_Icc.2 zero_le_one) (h0.trans z₀.symm),
        i₁ ht' (right_mem_Icc.2 zero_le_one) ((e''.symm.trans h0).trans z₁.symm)⟩
  set u := Γ j₀ e.2 0
  have hu0 : u ≠ 0 := fun h' => by simp [h'] at n₀
  have hu : D.IsPower u 2 := ⟨n₀, .inl ⟨rfl, hmodel⟩⟩
  -- the first isotopy
  obtain ⟨H, hH, hHb, h₀, h₁, hout, hzero⟩ := exists_alexander_center χ hχ
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, (r : ℂ) * z ∈ D.model ∩ closedBall 0 r := fun z hz => by
    refine ⟨hmodel ▸ trivial, ?_⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
    exact mul_le_of_le_one_right h.pos.le (mem_closedBall_zero_iff.1 hz)
  have himg : (fun z => D.map ((r : ℂ) * z)) '' ball 0 1 = D.openDisc r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine mem_image_of_mem _ ⟨hmodel ▸ trivial, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
      exact mul_lt_of_lt_one_right h.pos (mem_ball_zero_iff.1 hz)
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z / r, ?_, by simp [mul_div_cancel₀ z hr0]⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
        div_lt_one h.pos]
      exact mem_ball_zero_iff.1 hz.2
  obtain ⟨φ₁, hφ₁, hφ₁o, hφ₁G⟩ := exists_isIsotopicToId_of_supported (isCompact_closedBall 0 1)
    ball_subset_closedBall (D.continuousOn_map.comp (by fun_prop) fun z hz =>
      closedBall_subset h.le_radius (hball z hz))
    (fun z hz z' hz' e'' => mul_left_cancel₀ hr0 (D.leftInvOn.injOn
      (closedBall_subset h.le_radius (hball z (ball_subset_closedBall hz)))
      (closedBall_subset h.le_radius (hball z' (ball_subset_closedBall hz'))) e''))
    (himg ▸ D.isOpen_image r h.le_radius)
    (fun z hz hzb hmem => by
      obtain ⟨y, hy, e''⟩ := hmem
      have := mul_left_cancel₀ hr0 (D.leftInvOn.injOn
        (closedBall_subset h.le_radius (hball y (ball_subset_closedBall hy)))
        (closedBall_subset h.le_radius (hball z hz)) e'')
      exact hzb (this ▸ hy))
    hH hHb h₀ (fun t x hx => hout t x (le_of_not_gt fun h' => hx (mem_ball_zero_iff.2 h')))
    fun t z hz hm => by
      have h' := D.eq_of_marked _ (closedBall_subset h.le_radius
        (hball z (ball_subset_closedBall hz))) hm
      rw [(mul_eq_zero.1 h').resolve_left hr0]
      exact hzero hχ0 t
  replace hφ₁o : ∀ x ∉ D.openDisc r, φ₁ x = x := fun x hx => hφ₁o x (by
    show x ∉ (fun z => D.map ((r : ℂ) * z)) '' ball 0 1
    rwa [himg])
  -- the other pieces lifted by the square root
  set W : (ι × ℝ × ℝ) → ℝ → ℂ := fun j t => upperSqrt (χ (w j t) / u)
  have hWsq : ∀ j t, u * W j t ^ 2 = χ (w j t) := fun j t => by
    simp only [W, upperSqrt_sq]; field_simp
  set s' := s.erase j₀
  have hχball : ∀ z : ℂ, ‖z‖ < 1 → ‖χ z‖ < 1 := fun z hz => by
    by_contra h'
    rw [χ.injective (hχ _ (not_lt.1 h'))] at h'
    exact h' hz
  have hclosed : ∀ j ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, w j t = 0 ∨ ‖w j t‖ = 1 ∨
      t ∈ Ioo (0 : ℝ) 1 ∧ ‖w j t‖ < 1 := by
    intro j hj t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · exact ((spec j hj).2.2.2.2.1 0 (.inl rfl)).symm.imp id .inl
    · exact ((spec j hj).2.2.2.2.1 1 (.inr rfl)).symm.imp id .inl
    · exact .inr (.inr ⟨ht, ((spec j hj).2.2.2.1 t ht).2⟩)
  have hslit : ∀ j ∈ s', ∀ t ∈ Icc (0 : ℝ) 1,
      -(χ (w j t) / u) ∈ Complex.slitPlane ∨ χ (w j t) / u = 0 := by
    intro j hj t ht
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.1 hj
    by_contra hn
    simp only [not_or, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_eq_zero,
      not_lt, Right.neg_nonpos_iff, not_not] at hn
    obtain ⟨⟨hre, him⟩, hz⟩ := hn
    set ρ := (χ (w j t) / u).re
    have hρ : χ (w j t) = (ρ : ℂ) * u := by
      rw [show (ρ : ℂ) = χ (w j t) / u from Complex.ext rfl (by simpa using him.symm)]
      field_simp
    have hw0 : w j t ≠ 0 := fun h' => hz (by rw [h', hχ0, zero_div])
    rcases hclosed j hjs t ht with h' | h' | ⟨ht', h'⟩
    · exact hw0 h'
    · rw [hχ _ h'.ge] at hρ
      have hρ1 : ρ = 1 := by
        have := congrArg norm hρ
        rwa [h', norm_mul, n₀, mul_one, Complex.norm_real, Real.norm_of_nonneg hre, eq_comm] at this
      rw [hρ1, Complex.ofReal_one, one_mul] at hρ
      exact hw0 (hsep j hjs j₀ hj₀ hne t ht _ (hparI e.2 (left_mem_Icc.2 zero_le_one)) hρ)
    · have hρpos : 0 < ρ := lt_of_le_of_ne hre fun h0 => hw0 (χ.injective
        (by rw [hρ, ← h0, hχ0]; simp))
      have hmem : χ (w j t) ∈ openSegment ℝ 0 u := by
        rw [← segmentArc_image_Ioo]
        refine ⟨ρ, ⟨hρpos, ?_⟩, by rw [hρ]; simp [segmentArc]⟩
        have := hχball _ h'
        rwa [hρ, norm_mul, n₀, mul_one, Complex.norm_real, Real.norm_of_nonneg hre] at this
      rw [← hχΓ, χ.injective.mem_set_image] at hmem
      obtain ⟨t₀, ht₀, e''⟩ := hmem
      exact hw0 (hsep j hjs j₀ hj₀ hne t ht _ (hparI e.2 (Ioo_subset_Icc_self ht₀)) e''.symm)
  have hWim : ∀ j ∈ s', ∀ t ∈ Icc (0 : ℝ) 1, w j t ≠ 0 → 0 < (W j t).im := by
    intro j hj t ht h0
    refine upperSqrt_im_pos ((hslit j hj t ht).resolve_right fun h' => h0 (χ.injective ?_))
    rw [hχ0]; simpa [hu0] using h'
  have hWnorm : ∀ j t, ‖W j t‖ ^ 2 = ‖χ (w j t)‖ := fun j t => by
    rw [← hWsq j t, norm_mul, n₀, one_mul, norm_pow]
  have hWzero : ∀ j t, w j t = 0 → W j t = 0 := fun j t h' => by simp [W, h', hχ0]
  have hWends : ∀ j ∈ s', ∀ x : ℝ, x = 0 ∨ x = 1 → W j x = 0 ∧ w j x = 0 ∨
      ‖W j x‖ = 1 ∧ 0 < (W j x).im ∧ ‖w j x‖ = 1 ∧
        (r : ℂ) * (u * W j x ^ 2) = (r : ℂ) * w j x := by
    intro j hj x hx
    have hjs := (Finset.mem_erase.1 hj).2
    rcases (spec j hjs).2.2.2.2.1 x hx with h' | h'
    · refine .inr ⟨?_, hWim j hj x (by rcases hx with rfl | rfl <;> simp)
        fun h0 => by simp [w, h0] at h', h', by rw [hWsq, hχ _ (le_of_eq h'.symm)]⟩
      have := hWnorm j x
      rw [hχ (w j x) (le_of_eq h'.symm)] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (this.trans h')
    · exact .inl ⟨hWzero j x h', h'⟩
  have hWcut : ∀ j ∈ s', IsConvexCrossCut halfDisc (W j) := by
    intro j hj
    have hjs := (Finset.mem_erase.1 hj).2
    obtain ⟨hc, hi, -, hlt, -⟩ := spec j hjs
    have hfr : ∀ x : ℝ, x = 0 ∨ x = 1 → W j x ∈ frontier halfDisc := fun x hx => by
      rw [isCompact_halfDisc.isClosed.frontier_eq, interior_halfDisc]
      rcases hWends j hj x hx with h0 | ⟨h1, h2, -⟩
      · simp [h0.1, halfDisc]
      · simp [halfDisc, h1, h2.le]
    refine ⟨fun t ht => (continuousAt_upperSqrt (hslit j hj t ht)).comp_continuousWithinAt
        (f := fun x => χ (w j x) / u)
        (((χ.continuous.comp_continuousOn hc).div_const u) t ht),
      fun t ht t' ht' e'' => hi ht ht' (χ.injective ?_), hfr 0 (.inl rfl), hfr 1 (.inr rfl),
      fun t ht => ?_⟩
    · rw [← hWsq j t, e'', hWsq]
    · rw [interior_halfDisc]
      obtain ⟨hp', hp''⟩ := hlt t ht
      refine ⟨hWim j hj t (Ioo_subset_Icc_self ht) (norm_pos_iff.1 hp'), mem_ball_zero_iff.2 ?_⟩
      nlinarith [hWnorm j t, norm_nonneg (W j t), hχball _ hp'']
  have hWback : ∀ j k t t', W j t = W k t' → w j t = w k t' := fun j k t t' e'' =>
    χ.injective (by rw [← hWsq j t, e'', hWsq])
  obtain ⟨φ₂, hφ₂, hφ₂o, hsub, hφ₂W⟩ := exists_straighten_lifts h.pos h.le_radius hu s' hWcut
    (fun j hj x hx => (hWends j hj x hx).imp And.left fun h' => ⟨h'.1, h'.2.1⟩)
    (fun j hj k hk hne => by
      rw [disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e''⟩
      exact disjoint_left.1 (hdis j (Finset.mem_erase.1 hj).2 k (Finset.mem_erase.1 hk).2 hne)
        (mem_image_of_mem _ ht) ⟨t', ht', hWback _ _ _ _ e''⟩)
    fun j hj k hk hne => by
      obtain ⟨p₁, p₂⟩ := hpair j (Finset.mem_erase.1 hj).2 k (Finset.mem_erase.1 hk).2 hne
      exact ⟨fun h' => p₁ ⟨hWback _ _ _ _ h'.1, hWback _ _ _ _ h'.2⟩,
        fun h' => p₂ ⟨hWback _ _ _ _ h'.1, hWback _ _ _ _ h'.2⟩⟩
  have hq : ∀ j : s', ∃ q, D.IsStraightEnds (⋃ i, (a i).inner) r u 2 q ∧
      segment ℝ q.1 q.2 = segment ℝ (W j 0) (W j 1) := fun j =>
    hordered hu W j (Finset.mem_erase.1 j.2).2 (hWends j j.2)
      fun e'' => zero_ne_one ((hWcut j j.2).injOn (by simp) (by simp) e'')
  choose q hq hqseg using hq
  refine ⟨φ₁.trans φ₂, u, 2, insert (0, 1) (range q), hu, hφ₁.trans hφ₂, fun x hx => ?_,
    (finite_range _).insert _, ?_, ?_⟩
  · show φ₂ (φ₁ x) = x
    rw [hφ₁o x hx, hφ₂o x fun h' => hx (hsub h')]
  · rintro _ (rfl | ⟨j, rfl⟩)
    · refine ⟨norm_one, .inl rfl, zero_ne_one, by simp, by simp, .inl rfl, ?_,
        fun h' => by simp at h'⟩
      show D.map ((r : ℂ) * (u * 1 ^ 2)) ∈ _
      rw [one_pow, mul_one]
      exact hA j₀ hj₀ _ (hparI e.2 (left_mem_Icc.2 zero_le_one)) n₀
    · exact hq j
  rintro _ ⟨⟨y, hy, rfl⟩, hyD⟩
  have hyD' : y ∈ D.openDisc r := by
    by_contra hn
    rw [show (φ₁.trans φ₂) y = φ₂ (φ₁ y) from rfl, hφ₁o y hn, hφ₂o y fun h' => hn (hsub h')] at hyD
    exact hn hyD
  obtain ⟨j, hj, t, ht, rfl⟩ := hcover y ⟨hy, hyD'⟩
  obtain ⟨hp', hp''⟩ := (spec j hj).2.2.2.1 t ht
  have hφ₁y : φ₁ (D.map ((r : ℂ) * w j t)) = D.map ((r : ℂ) * χ (w j t)) := by
    rw [← h₁]; exact hφ₁G _ (mem_closedBall_zero_iff.2 hp''.le)
  show φ₂ (φ₁ (D.map ((r : ℂ) * w j t))) ∈ _
  rw [hφ₁y]
  by_cases hjj : j = j₀
  · subst hjj
    obtain ⟨t₁, ht₁, e''⟩ := (hparo e.2).symm.subset ht
    have hmem : χ (w j t) ∈ openSegment ℝ 0 u := by
      rw [← hχΓ]
      exact mem_image_of_mem _ ⟨t₁, ht₁, by simp [Γ, e'']⟩
    rw [← segmentArc_image_Ioo] at hmem
    obtain ⟨ρ, hρ, hρe⟩ := hmem
    have hρu : χ (w j t) = (ρ : ℂ) * u := by rw [← hρe]; simp [segmentArc]
    have hval : D.map ((r : ℂ) * χ (w j t)) = D.powMap r u 2 (Real.sqrt ρ : ℂ) := by
      rw [powMap, hρu, ← Complex.ofReal_pow, Real.sq_sqrt hρ.1.le, mul_comm (ρ : ℂ) u]
    have hsq : (Real.sqrt ρ : ℂ) ∈ halfDisc := by
      refine ⟨by simp, mem_closedBall_zero_iff.2 ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      exact hρ.2.le
    rw [hval, hφ₂o _ fun h' => ?_]
    · refine mem_iUnion₂.2 ⟨(0, 1), mem_insert _ _, mem_image_of_mem _ ?_⟩
      rw [segment_eq_image]
      exact ⟨Real.sqrt ρ, ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hρ.2.le⟩, by simp⟩
    · obtain ⟨z, hz, e₂⟩ := h'
      have hzz := D.leftInvOn.injOn
        (closedBall_subset h.le_radius (hu.mem_closedDisc h.pos.le (interior_subset hz)))
        (closedBall_subset h.le_radius (hu.mem_closedDisc h.pos.le hsq)) e₂
      rw [interior_halfDisc] at hz
      have him : (0 : ℝ) < z.im := hz.1
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hu0 (mul_left_cancel₀ hr0 hzz)) with
        h'' | h'' <;> rw [h''] at him <;> simp at him
  · have hj' : j ∈ s' := Finset.mem_erase.2 ⟨hjj, hj⟩
    refine mem_iUnion₂.2 ⟨q ⟨j, hj'⟩, .inr (mem_range_self _), ?_⟩
    rw [hqseg]
    refine image_mono (openSegment_subset_segment ℝ _ _)
      ((hφ₂W j hj').subset (mem_image_of_mem φ₂ ?_))
    exact ⟨_, mem_image_of_mem _ ht, by rw [powMap, hWsq]⟩

end MarkedPointDisc

end Canon
