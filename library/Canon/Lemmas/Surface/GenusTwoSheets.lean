/-
The two sheets of the standard surface of genus two are open pairs of pants.
-/
import Canon.Lemmas.Surface.GenusTwoPants

/-!
# The two sheets of the standard surface of genus two

The three seams of the standard closed surface of genus two, its outer seam and the boundary
circles of its two holes, are the points of height zero.  Their complement consists of the two
sheets `z > 0` and `z < 0`.  Each sheet is projected homeomorphically onto the open unit disc of
the plane with the two closed holes removed, a connected set: the sheets are open pairs of pants,
and they are the two connected pieces into which the seams cut the surface.

## Main results

* `Surface.GenusTwo.setOf_prof_pos_eq`: the region of the plane under the sheets is the open
  unit disc without the closed discs of radius `1/6` about `±1/2`.
* `Surface.GenusTwo.isConnected_setOf_prof_pos`: this region is connected.
* `Surface.GenusTwo.exists_sheets`: the complement of the three seams is the union of two
  disjoint connected open sets, each homeomorphic to this region.
-/

open Topology Set Metric

noncomputable section

namespace Surface.GenusTwo

/-! ### The disc with two holes -/

/-- The region where the profile is positive is the open unit disc without the closed discs of
radius `1/6` about `-1/2` and `1/2`. -/
theorem setOf_prof_pos_eq :
    {w : ℂ | 0 < prof w} =
      ball (0 : ℂ) 1 \ (closedBall (-1 / 2 : ℂ) (1 / 6) ∪ closedBall (1 / 2 : ℂ) (1 / 6)) := by
  ext w
  have h1 := mem_closedBall_ofReal_iff w (-1 / 2)
  have h2 := mem_closedBall_ofReal_iff w (1 / 2)
  have e1 : (((-1 / 2 : ℝ)) : ℂ) = -1 / 2 := by push_cast; ring
  have e2 : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  have hn : ‖w‖ < 1 ↔ w.re ^ 2 + w.im ^ 2 < 1 := by
    rw [← norm_sq_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg w]
    · intro h
      nlinarith [norm_nonneg w]
  rw [mem_ofPred_eq, prof_pos_iff, mem_sdiff, mem_ball_zero_iff, mem_union, not_or, h1, h2, hn,
    not_le, not_le]
  have e3 : w.re - -1 / 2 = w.re + 1 / 2 := by ring
  rw [e3]

/-- A point of the open unit disc whose real part is less than `1/3` in absolute value lies
under the sheets. -/
theorem prof_pos_of_abs_re_lt {w : ℂ} (h : w.re ^ 2 + w.im ^ 2 < 1) (h1 : -(1 / 3) < w.re)
    (h2 : w.re < 1 / 3) : 0 < prof w :=
  (prof_pos_iff w).2 ⟨h, by nlinarith [sq_nonneg w.im], by nlinarith [sq_nonneg w.im]⟩

/-- A point of the open unit disc whose imaginary part is more than `1/6` in absolute value lies
under the sheets. -/
theorem prof_pos_of_lt_im_sq {w : ℂ} (h : w.re ^ 2 + w.im ^ 2 < 1) (h1 : 1 / 36 < w.im ^ 2) :
    0 < prof w :=
  (prof_pos_iff w).2 ⟨h, by nlinarith [sq_nonneg (w.re + 1 / 2)],
    by nlinarith [sq_nonneg (w.re - 1 / 2)]⟩

/-- A point of the open unit disc whose real part is more than `2/3` in absolute value lies
under the sheets. -/
theorem prof_pos_of_lt_re_sq {w : ℂ} (h : w.re ^ 2 + w.im ^ 2 < 1) (h1 : 4 / 9 < w.re ^ 2) :
    0 < prof w := by
  refine (prof_pos_iff w).2 ⟨h, ?_, ?_⟩
  · nlinarith [sq_nonneg w.im, sq_nonneg (w.re + 1), sq_nonneg (w.re - 2 / 3),
      sq_nonneg (w.re + 2 / 3)]
  · nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1), sq_nonneg (w.re - 2 / 3),
      sq_nonneg (w.re + 2 / 3)]

/-- The part of the open unit disc cut out by an open condition on the coordinates that is
convex. -/
theorem isPreconnected_disc_inter {s : Set ℂ} (hs : Convex ℝ s) :
    IsPreconnected {w : ℂ | w.re ^ 2 + w.im ^ 2 < 1 ∧ w ∈ s} := by
  have h : {w : ℂ | w.re ^ 2 + w.im ^ 2 < 1 ∧ w ∈ s} = ball (0 : ℂ) 1 ∩ s := by
    ext w
    rw [mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff, ← norm_sq_eq]
    refine and_congr_left fun _ => ?_
    constructor <;> intro h <;> nlinarith [norm_nonneg w]
  rw [h]
  exact ((convex_ball (0 : ℂ) 1).inter hs).isPreconnected

/-- A connected frame in the disc with two holes: a preconnected set of points under the sheets
that contains the origin and every point of the open unit disc whose imaginary part is more than
`1/6`, or whose real part is more than `2/3`, in absolute value. -/
theorem exists_isPreconnected_frame :
    ∃ F : Set ℂ, IsPreconnected F ∧ F ⊆ {w : ℂ | 0 < prof w} ∧ (0 : ℂ) ∈ F ∧
      ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 < 1 → 1 / 36 < w.im ^ 2 ∨ 4 / 9 < w.re ^ 2 → w ∈ F := by
  have pC : IsPreconnected {w : ℂ | w.re ^ 2 + w.im ^ 2 < 1 ∧
      w ∈ {w : ℂ | -(1 / 3) < w.re} ∩ {w | w.re < 1 / 3}} :=
    isPreconnected_disc_inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))
  have pA₁ : IsPreconnected {w : ℂ | w.re ^ 2 + w.im ^ 2 < 1 ∧ w ∈ {w : ℂ | 1 / 6 < w.im}} :=
    isPreconnected_disc_inter (convex_halfSpace_im_gt _)
  have pA₂ : IsPreconnected {w : ℂ | w.re ^ 2 + w.im ^ 2 < 1 ∧ w ∈ {w : ℂ | w.im < -(1 / 6)}} :=
    isPreconnected_disc_inter (convex_halfSpace_im_lt _)
  have pB₁ : IsPreconnected {w : ℂ | w.re ^ 2 + w.im ^ 2 < 1 ∧ w ∈ {w : ℂ | 2 / 3 < w.re}} :=
    isPreconnected_disc_inter (convex_halfSpace_re_gt _)
  have pB₂ : IsPreconnected {w : ℂ | w.re ^ 2 + w.im ^ 2 < 1 ∧ w ∈ {w : ℂ | w.re < -(2 / 3)}} :=
    isPreconnected_disc_inter (convex_halfSpace_re_lt _)
  have p1 := pC.union (⟨0, 1 / 2⟩ : ℂ)
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_⟩ <;> norm_num) pA₁
  have p2 := p1.union (⟨0, -(1 / 2)⟩ : ℂ)
    (Or.inl (by refine ⟨?_, ?_, ?_⟩ <;> norm_num)) (by refine ⟨?_, ?_⟩ <;> norm_num) pA₂
  have p3 := p2.union (⟨7 / 10, 1 / 2⟩ : ℂ)
    (Or.inl (Or.inr (by refine ⟨?_, ?_⟩ <;> norm_num))) (by refine ⟨?_, ?_⟩ <;> norm_num) pB₁
  have p4 := p3.union (⟨-(7 / 10), 1 / 2⟩ : ℂ)
    (Or.inl (Or.inl (Or.inr (by refine ⟨?_, ?_⟩ <;> norm_num))))
    (by refine ⟨?_, ?_⟩ <;> norm_num) pB₂
  refine ⟨_, p4, ?_,
    Or.inl (Or.inl (Or.inl (Or.inl (by refine ⟨?_, ?_, ?_⟩ <;> norm_num)))), fun w hd h => ?_⟩
  · rintro w ((((⟨h, h1, h2⟩ | ⟨h, h1⟩) | ⟨h, h1⟩) | ⟨h, h1⟩) | ⟨h, h1⟩)
    · exact prof_pos_of_abs_re_lt h h1 h2
    · have h1' : 1 / 6 < w.im := h1
      exact prof_pos_of_lt_im_sq h (by nlinarith)
    · have h1' : w.im < -(1 / 6) := h1
      exact prof_pos_of_lt_im_sq h (by nlinarith)
    · have h1' : 2 / 3 < w.re := h1
      exact prof_pos_of_lt_re_sq h (by nlinarith)
    · have h1' : w.re < -(2 / 3) := h1
      exact prof_pos_of_lt_re_sq h (by nlinarith)
  · rcases h with h | h
    · rcases lt_or_ge 0 w.im with h0 | h0
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hd, show 1 / 6 < w.im by nlinarith⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hd, show w.im < -(1 / 6) by nlinarith⟩))
    · rcases lt_or_ge 0 w.re with h0 | h0
      · exact Or.inl (Or.inr ⟨hd, show 2 / 3 < w.re by nlinarith⟩)
      · exact Or.inr ⟨hd, show w.re < -(2 / 3) by nlinarith⟩

/-- Beside a hole, the vertical segment from a point under the sheets away from the real axis,
up to the height `1/2`, stays under the sheets. -/
theorem segment_subset_setOf_prof_pos {w : ℂ} (hw : 0 < prof w) (hre : w.re ^ 2 ≤ 4 / 9)
    (him : w.im ^ 2 ≤ 1 / 36) {σ : ℝ} (hσ2 : σ ^ 2 = 1) (hσim : 0 ≤ σ * w.im) :
    segment ℝ w ⟨w.re, σ / 2⟩ ⊆ {w : ℂ | 0 < prof w} := by
  obtain ⟨hd, hh0, hh1⟩ := (prof_pos_iff w).1 hw
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  have hzre : (a • w + b • (⟨w.re, σ / 2⟩ : ℂ)).re = w.re := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [← add_mul, hab, one_mul]
  have hzim : (a • w + b • (⟨w.re, σ / 2⟩ : ℂ)).im = a * w.im + b * (σ / 2) := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  -- up to the sign, the imaginary part moves from that of `w` towards `1/2`
  have hu2 : (σ * w.im) ^ 2 = w.im ^ 2 := by rw [mul_pow, hσ2, one_mul]
  have hu6 : σ * w.im ≤ 1 / 6 := by nlinarith
  have ha1 : a = 1 - b := by linarith
  have ht1 : σ * w.im ≤ a * (σ * w.im) + b / 2 := by
    rw [ha1]
    nlinarith [mul_nonneg hb (by linarith : (0 : ℝ) ≤ 1 / 2 - σ * w.im)]
  have ht2 : a * (σ * w.im) + b / 2 ≤ 1 / 2 := by
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 / 2 - σ * w.im)]
  have him2 : (a * w.im + b * (σ / 2)) ^ 2 = (a * (σ * w.im) + b / 2) ^ 2 := by
    have : a * w.im + b * (σ / 2) = σ * (a * (σ * w.im) + b / 2) := by
      have : σ * (a * (σ * w.im) + b / 2) = σ ^ 2 * (a * w.im) + b * (σ / 2) := by ring
      rw [this, hσ2, one_mul]
    rw [this, mul_pow, hσ2, one_mul]
  have hlow : w.im ^ 2 ≤ (a * (σ * w.im) + b / 2) ^ 2 := by
    rw [← hu2]
    exact pow_le_pow_left₀ hσim ht1 2
  have hupp : (a * (σ * w.im) + b / 2) ^ 2 ≤ 1 / 4 := by
    have h0 : 0 ≤ a * (σ * w.im) + b / 2 := hσim.trans ht1
    nlinarith
  rw [mem_ofPred_eq, prof_pos_iff, hzre, hzim, him2]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The open unit disc without the two closed holes is connected. -/
theorem isConnected_setOf_prof_pos : IsConnected {w : ℂ | 0 < prof w} := by
  obtain ⟨F, pF, hFD, h0F, hF⟩ := exists_isPreconnected_frame
  refine ⟨⟨0, hFD h0F⟩, ?_⟩
  -- every other point is joined to the frame by a vertical segment
  have key : ∀ w : ℂ, 0 < prof w → ∃ S : Set ℂ, IsPreconnected S ∧ w ∈ S ∧
      S ⊆ {w : ℂ | 0 < prof w} ∧ (S ∩ F).Nonempty := by
    intro w hw
    obtain ⟨hd, -, -⟩ := (prof_pos_iff w).1 hw
    by_cases hwF : 1 / 36 < w.im ^ 2 ∨ 4 / 9 < w.re ^ 2
    · exact ⟨{w}, isPreconnected_singleton, rfl, by rintro _ rfl; exact hw, w, rfl, hF w hd hwF⟩
    rw [not_or, not_lt, not_lt] at hwF
    obtain ⟨σ, hσ2, hσim⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 ≤ σ * w.im := by
      rcases le_total 0 w.im with h | h
      · exact ⟨1, by norm_num, by linarith⟩
      · exact ⟨-1, by norm_num, by linarith⟩
    refine ⟨segment ℝ w ⟨w.re, σ / 2⟩, (convex_segment _ _).isPreconnected,
      left_mem_segment ℝ _ _, segment_subset_setOf_prof_pos hw hwF.2 hwF.1 hσ2 hσim,
      _, right_mem_segment ℝ _ _, hF _ ?_ (Or.inl ?_)⟩
    · show w.re ^ 2 + (σ / 2) ^ 2 < 1
      nlinarith [hwF.2]
    · show 1 / 36 < (σ / 2) ^ 2
      nlinarith
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨S, pS, hxS, hSD, hSF⟩ := key x hx
  obtain ⟨T, pT, hyT, hTD, hTF⟩ := key y hy
  refine ⟨S ∪ F ∪ T, union_subset (union_subset hSD hFD) hTD, Or.inl (Or.inl hxS), Or.inr hyT,
    (pS.union' hSF pF).union' ?_ pT⟩
  obtain ⟨z, hzT, hzF⟩ := hTF
  exact ⟨z, Or.inr hzF, hzT⟩

/-! ### The sheets -/

/-- The height of the point of the upper sheet over `w`. -/
theorem height_upper {w : ℂ} (hw : 0 ≤ prof w) :
    (upper w : EuclideanSpace ℝ (Fin 3)) 2 = Real.sqrt (prof w) := by
  rw [height_eq_of_coe (coe_upper hw), one_mul]

/-- The projection of the upper sheet `z > 0` onto the disc with two holes, a homeomorphism. -/
def upperSheet :
    {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2} ≃ₜ {w : ℂ | 0 < prof w} where
  toFun q := ⟨proj q.1, by
    show 0 < prof (proj q.1)
    rw [← sq_height]
    exact pow_pos q.2 2⟩
  invFun w := ⟨upper w.1, by
    show 0 < (upper w.1 : EuclideanSpace ℝ (Fin 3)) 2
    rw [height_upper w.2.le]
    exact Real.sqrt_pos.2 w.2⟩
  left_inv q := Subtype.ext (upper_proj q.2.le)
  right_inv w := Subtype.ext (proj_upper w.2.le)
  continuous_toFun := by
    exact (continuous_proj.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : ContinuousOn upper {w : ℂ | 0 < prof w} :=
      continuousOn_upper.mono fun w (hw : 0 < prof w) => show 0 ≤ prof w from hw.le
    exact (continuousOn_iff_continuous_domRestrict.1 h).subtype_mk _

/-- The reflection in the plane `z = 0` as a homeomorphism of the lower sheet `z < 0` onto the
upper sheet. -/
def lowerSheet :
    {q : standard 2 | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} ≃ₜ
      {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2} :=
  flip.subtype fun q => by
    show (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 ↔ 0 < -(q : EuclideanSpace ℝ (Fin 3)) 2
    constructor <;> intro h <;> linarith

/-- **The two pairs of pants of the surface of genus two.** The complement of the three seams of
the standard surface of genus two is the union of two disjoint connected open sets, its two
sheets, each homeomorphic to the open unit disc of the plane without the closed discs of radius
`1/6` about `-1/2` and `1/2`. -/
theorem exists_sheets :
    ∃ U V : Set (standard 2), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      U ∪ V = (⋃₀ ({range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} :
        Set (Set (standard 2))))ᶜ ∧
      IsConnected U ∧ IsConnected V ∧
      Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1 \
        (closedBall (-1 / 2 : ℂ) (1 / 6) ∪ closedBall (1 / 2 : ℂ) (1 / 6)))) ∧
      Nonempty (V ≃ₜ ↥(ball (0 : ℂ) 1 \
        (closedBall (-1 / 2 : ℂ) (1 / 6) ∪ closedBall (1 / 2 : ℂ) (1 / 6)))) := by
  have eU : {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2} ≃ₜ
      ↥(ball (0 : ℂ) 1 \ (closedBall (-1 / 2 : ℂ) (1 / 6) ∪ closedBall (1 / 2 : ℂ) (1 / 6))) :=
    upperSheet.trans (Homeomorph.setCongr setOf_prof_pos_eq)
  have hconn : ∀ {W : Set (standard 2)}, (W ≃ₜ {w : ℂ | 0 < prof w}) → IsConnected W := by
    intro W e
    have : ConnectedSpace {w : ℂ | 0 < prof w} :=
      isConnected_iff_connectedSpace.1 isConnected_setOf_prof_pos
    exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  refine ⟨{q | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2}, {q | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0},
    isOpen_lt continuous_const continuous_height, isOpen_lt continuous_height continuous_const,
    ?_, ?_, hconn upperSheet, hconn (lowerSheet.trans upperSheet), ⟨eU⟩, ⟨lowerSheet.trans eU⟩⟩
  · rw [Set.disjoint_left]
    intro q (h1 : 0 < (q : EuclideanSpace ℝ (Fin 3)) 2)
      (h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 < 0)
    exact lt_asymm h1 h2
  · ext q
    rw [mem_compl_iff, sUnion_insert, sUnion_insert, sUnion_singleton]
    constructor
    · rintro (h | h) (hq | hq | hq)
      all_goals
        obtain ⟨z, rfl⟩ := hq
        exact lt_irrefl _ (show (0 : ℝ) < 0 from h)
    · intro hq
      rcases lt_trichotomy 0 ((q : EuclideanSpace ℝ (Fin 3)) 2) with h | h | h
      · exact Or.inl h
      · exfalso
        rcases mem_seam_of_height_eq_zero h.symm with h' | ⟨i, h'⟩
        · exact hq (Or.inl h')
        · rcases eq_zero_or_eq_one i with rfl | rfl
          · exact hq (Or.inr (Or.inl h'))
          · exact hq (Or.inr (Or.inr h'))
      · exact Or.inr h

end Surface.GenusTwo
