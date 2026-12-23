import Canon.Other.Proofs.Lemmas.Knot.Alexander.Freeze
import Canon.Other.Proofs.Lemmas.Knot.Alexander.RadialPush
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Supports and amounts of the pushes in a slab

The pushes that tilt the vertical collars of a piece in a slab act near its circles: in thickened
discs for the inner circles, outwards, and in a thin annulus for the outer one, inwards.

## Main definitions

* `Canon.Alexander.Slicing.supportShape`, `Canon.Alexander.Slicing.cutoff`,
  `Canon.Alexander.Slicing.amount`

## Main results

* `Canon.Alexander.Slicing.SlabShear.eventually_supports`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing

variable {S : Set (ℂ × ℝ)} (D : Slicing S)

/-- The side of the circle's image on which a push acts: inward for the outer circle. -/
def outward (O j : Fin D.numCircles) : ℝ := if j = O then -1 else 1

/-- The shape of a support: a thin annulus for the outer circle, a thick disc for the others. -/
def supportShape (O j : Fin D.numCircles) (κ : ℝ) : Set ℂ :=
  if j = O then {y | |‖y‖ - 1| ≤ κ} else closedBall 0 (1 + κ)

/-- The cutoff of the push at a circle: one near the circle, and on the disc of an inner one. -/
def cutoff (O j : Fin D.numCircles) {κ : ℝ} (hκ : 0 < κ) (y : ℂ) : ℝ :=
  if j = O then (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) ((‖y‖ ^ 2 - 1) / κ)
  else (⟨1 + κ, 1 + 2 * κ, by linarith, by linarith⟩ : ContDiffBump (0 : ℂ)) y

/-- The factor that keeps a push away from the far part of the slab. -/
def farFactor (w t : ℝ) : ℝ := Real.smoothTransition ((w - t) / (w / 4))

/-- The amount of the push at a circle, as a function of the height above it. -/
def amount (O j : Fin D.numCircles) (t : ℝ) : ℝ :=
  if j = O then -expNegInvGlue (t - D.depth j) * farFactor D.width t
  else t * Real.smoothTransition ((t - D.depth j / 4) / (D.depth j / 4)) * farFactor D.width t

variable {D} {O j : Fin D.numCircles} {κ : ℝ}

/-- Supports shrink with the thickness. -/
lemma supportShape_mono {κ' : ℝ} (h : κ ≤ κ') :
    D.supportShape O j κ ⊆ D.supportShape O j κ' := by
  unfold supportShape
  split_ifs with hj
  · exact fun y hy => le_trans (α := ℝ) hy h
  · exact closedBall_subset_closedBall (by linarith)

/-- The supports are closed and bounded. -/
lemma isCompact_supportShape (O j : Fin D.numCircles) (κ : ℝ) :
    IsCompact (D.supportShape O j κ) := by
  unfold supportShape
  split_ifs with hj
  · exact (isCompact_closedBall (0 : ℂ) (1 + |κ|)).of_isClosed_subset
      (isClosed_le (continuous_norm.sub continuous_const).abs continuous_const) fun y hy => by
        rw [mem_closedBall_zero_iff]
        linarith [(abs_le.1 (show |‖y‖ - 1| ≤ κ from hy)).2, le_abs_self κ]
  · exact isCompact_closedBall _ _

/-- The circle is in every support. -/
lemma sphere_subset_supportShape (hκ : 0 ≤ κ) : sphere (0 : ℂ) 1 ⊆ D.supportShape O j κ := by
  intro y hy
  rw [mem_sphere_zero_iff_norm] at hy
  unfold supportShape
  split_ifs with hj
  · show |‖y‖ - 1| ≤ κ
    rw [hy, sub_self, abs_zero]; exact hκ
  · rw [mem_closedBall_zero_iff, hy]; linarith

variable (hκ : 0 < κ)

/-- The cutoff is smooth. -/
lemma contDiff_cutoff (O j : Fin D.numCircles) : ContDiff ℝ ∞ (D.cutoff O j hκ) := by
  unfold cutoff
  split_ifs with hj
  · exact (ContDiffBump.contDiff _).comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  · exact ContDiffBump.contDiff _

/-- The cutoff takes values in the unit interval. -/
lemma cutoff_nonneg (y : ℂ) : 0 ≤ D.cutoff O j hκ y := by
  unfold cutoff
  split_ifs with hj <;> exact ContDiffBump.nonneg _

/-- The cutoff is one on the circle, and on the disc of an inner circle. -/
lemma cutoff_eq_one {y : ℂ} (hy : ‖y‖ = 1 ∨ j ≠ O ∧ ‖y‖ ≤ 1) : D.cutoff O j hκ y = 1 := by
  unfold cutoff
  split_ifs with hj
  · refine ContDiffBump.one_of_mem_closedBall _ ?_
    rcases hy with h | ⟨h, -⟩
    · simp [h]
    · exact absurd hj h
  · refine ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_zero_iff.2 ?_)
    show ‖y‖ ≤ 1 + κ
    rcases hy with h | ⟨-, h⟩ <;> linarith

/-- Off the support of thickness `2κ` the cutoff vanishes. -/
lemma cutoff_eq_zero (hκ1 : κ < 1 / 2) {y : ℂ} (hy : y ∉ D.supportShape O j (2 * κ)) :
    D.cutoff O j hκ y = 0 := by
  unfold cutoff
  unfold supportShape at hy
  split_ifs at hy ⊢ with hj
  · refine ContDiffBump.zero_of_le_dist _ ?_
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hκ, le_div_iff₀ hκ]
    show 2 * κ ≤ _
    have h : 2 * κ < |‖y‖ - 1| := not_le.1 hy
    rw [show ‖y‖ ^ 2 - 1 = (‖y‖ - 1) * (‖y‖ + 1) by ring, abs_mul,
      abs_of_pos (show 0 < ‖y‖ + 1 by positivity)]
    nlinarith [abs_nonneg (‖y‖ - 1), norm_nonneg y]
  · refine ContDiffBump.zero_of_le_dist _ ?_
    rw [dist_zero_right]
    exact (not_le.1 (mt mem_closedBall_zero_iff.2 hy)).le

/-- The cutoff has compact support. -/
lemma hasCompactSupport_cutoff (hκ1 : κ < 1 / 2) : HasCompactSupport (D.cutoff O j hκ) :=
  HasCompactSupport.intro (D.isCompact_supportShape O j (2 * κ))
    fun _ hy => cutoff_eq_zero hκ hκ1 hy

omit hκ

/-- Up to three quarters of the width the far factor is one. -/
lemma farFactor_eq_one {t : ℝ} (ht : t ≤ 3 * D.width / 4) : farFactor D.width t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith [D.width_pos])).2 (by linarith))

/-- The far factor is constant up to three quarters of the width. -/
lemma deriv_farFactor {t : ℝ} (ht : t ≤ 3 * D.width / 4) : deriv (farFactor D.width) t = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun b => by
    rw [farFactor_eq_one ht]
    exact Real.smoothTransition.le_one _)

/-- The far factor is smooth. -/
lemma contDiff_farFactor (w : ℝ) : ContDiff ℝ ∞ (farFactor w) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The amounts are smooth. -/
lemma contDiff_amount (O j : Fin D.numCircles) : ContDiff ℝ ∞ (D.amount O j) := by
  have hf : ContDiff ℝ ∞ (farFactor D.width) := contDiff_farFactor _
  unfold amount
  split_ifs with hj
  · exact ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).neg).mul hf
  · exact (contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))).mul hf

/-- An amount vanishes far from its circle, and near it. -/
lemma amount_eq_zero {t : ℝ}
    (ht : D.width ≤ t ∨ (j = O ∧ t ≤ D.depth j) ∨ t ≤ D.depth j / 4) :
    D.amount O j t = 0 := by
  have hd := D.depth_pos j
  unfold amount
  rcases ht with h | ⟨hj, h⟩ | h
  · have hz : farFactor D.width t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [D.width_pos]))
    split_ifs <;> simp [hz]
  · rw [if_pos hj, expNegInvGlue.zero_of_nonpos (by linarith)]
    simp
  · split_ifs with hj
    · rw [expNegInvGlue.zero_of_nonpos (by linarith)]
      simp
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      simp

/-- The amounts are bounded. -/
lemma exists_amount_bound (O j : Fin D.numCircles) : ∃ B, ∀ t, |D.amount O j t| ≤ B :=
  (contDiff_amount O j).continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_Icc (a := D.depth j / 4) (b := D.width)) fun t ht => by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      exact amount_eq_zero (ht.elim (fun h => Or.inr (Or.inr h.le)) fun h => Or.inl h.le))

/-- The glue function increases on the positive numbers. -/
lemma deriv_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) : 0 < deriv expNegInvGlue x := by
  have he : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [expNegInvGlue, not_le.2 (show (0 : ℝ) < y from hy)]
  have hd : HasDerivAt (fun y => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * - -(x ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx.ne').neg.exp
  rw [he.deriv_eq, hd.deriv]
  exact mul_pos (Real.exp_pos _) (by rw [neg_neg]; positivity)

/-- In the working range an amount is tilted to the side of its circle. -/
lemma deriv_amount {t : ℝ} (ht : t ≤ 3 * D.width / 4) :
    (j ≠ O → D.depth j / 2 ≤ t → deriv (D.amount O j) t = 1) ∧
      (j = O → D.depth j < t → deriv (D.amount O j) t < 0) := by
  have hd := D.depth_pos j
  have hf : HasDerivAt (farFactor D.width) 0 t := by
    have hs : ContDiff ℝ ∞ (farFactor D.width) := contDiff_farFactor _
    have h := (hs.differentiable (by simp) t).hasDerivAt
    rwa [deriv_farFactor ht] at h
  have hf1 := farFactor_eq_one ht
  refine ⟨fun hj hjt => ?_, fun hj hjt => ?_⟩ <;> unfold amount
  · simp only [if_neg hj]
    set σ : ℝ → ℝ := fun t => Real.smoothTransition ((t - D.depth j / 4) / (D.depth j / 4))
    have h1 : σ t = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    have hs : HasDerivAt σ 0 t := by
      have hσ : ContDiff ℝ ∞ σ :=
        Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
      have h := (hσ.differentiable (by simp) t).hasDerivAt
      have hz : deriv σ t = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun b => by
        show σ b ≤ σ t
        rw [h1]
        exact Real.smoothTransition.le_one _)
      rwa [hz] at h
    have h := ((hasDerivAt_id t).mul hs).mul hf
    simp only [id, h1, mul_zero, add_zero, hf1, mul_one] at h
    exact h.deriv
  · simp only [if_pos hj]
    have hg : HasDerivAt (fun t => -expNegInvGlue (t - D.depth j))
        (-deriv expNegInvGlue (t - D.depth j)) t :=
      (((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
        _).hasDerivAt.comp_sub_const t (D.depth j)).neg
    have h := hg.mul hf
    simp only [mul_zero, add_zero, hf1, mul_one] at h
    rw [show deriv (fun t => -expNegInvGlue (t - D.depth j) * farFactor D.width t) t = _ from h.deriv]
    linarith [deriv_expNegInvGlue_pos (x := t - D.depth j) (by linarith)]

/-- The amount of the outer circle is never positive, and above its rim it is negative. -/
lemma amount_outer (t : ℝ) : D.amount O O t ≤ 0 ∧
    (D.depth O < t → t ≤ 3 * D.width / 4 → D.amount O O t < 0) := by
  simp only [amount, if_true]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (expNegInvGlue.nonneg _))
    (Real.smoothTransition.nonneg _), fun h1 h2 => ?_⟩
  rw [farFactor_eq_one h2, mul_one, neg_lt_zero]
  exact expNegInvGlue.pos_of_pos (by linarith)

namespace SlabShear

variable {T : Set (ℂ × ℝ)} {P : D.SlabShear T}

/-- An eventually small thickening of the shape lies in any open set containing the thin one. -/
lemma eventually_image_supportShape (j : Fin D.numCircles) {U : Set ℂ} (hU : IsOpen U)
    (hsub : P.image j '' D.supportShape O j 0 ⊆ U) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), P.image j '' D.supportShape O j κ ⊆ U := by
  obtain ⟨δ, hδ, h⟩ := (D.isCompact_supportShape O j 0).exists_cthickening_subset_open
    (hU.preimage (P.image j).continuous) (image_subset_iff.1 hsub)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with κ hκ
  refine image_subset_iff.2 (fun y hy => h (cthickening_mono (hκ.2.le.trans (min_le_left _ _)) _ ?_))
  unfold supportShape at hy ⊢
  split_ifs at hy ⊢ with hj
  · have hy' : |‖y‖ - 1| ≤ κ := hy
    have h0 : 0 < ‖y‖ := by linarith [abs_le.1 hy', hκ.2.trans_le (min_le_right δ 1)]
    refine mem_cthickening_of_dist_le _ (‖y‖⁻¹ • y) _ _ ?_ ?_
    · show |‖‖y‖⁻¹ • y‖ - 1| ≤ 0
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne', sub_self, abs_zero]
    · rw [dist_eq_norm, show y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul, sub_mul, one_mul, abs_of_pos h0,
        inv_mul_cancel₀ h0.ne']
      exact hy'
  · rw [cthickening_closedBall hκ.1.le (by norm_num)]
    rw [add_zero]
    rw [add_comm] at hy
    exact hy

/-- Around an outer unit circle the thin supports are apart, and so are thin enough thickenings;
they miss a given point of the region, and the inner ones lie in the unit disc. -/
theorem eventually_supports (hO : D.Borders T O) (hid : ∀ y, P.image O y = y)
    (hball : P.region ⊆ ball 0 1) {x₀ : ℂ} (hx₀ : x₀ ∈ P.region) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (∀ j k, D.Borders T j → D.Borders T k → j ≠ k →
        Disjoint (P.image j '' D.supportShape O j κ) (P.image k '' D.supportShape O k κ)) ∧
      ∀ j, D.Borders T j → x₀ ∉ P.image j '' D.supportShape O j κ ∧
        (j ≠ O → P.image j '' D.supportShape O j κ ⊆ ball 0 1) := by
  have ha : P.Around O := fun x hx => ⟨x, hball hx, hid x⟩
  have himO : ∀ U : Set ℂ, P.image O '' U = U := fun U => by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => by rw [hid] at e; exact e ▸ hy, fun hx => ⟨x, hx, hid x⟩⟩
  have hO0 : D.supportShape O O 0 = sphere (0 : ℂ) 1 := by
    ext y
    simp [supportShape, abs_nonpos_iff, sub_eq_zero]
  have hin0 : ∀ {j}, j ≠ O → D.supportShape O j 0 = closedBall (0 : ℂ) 1 := fun {j} h => by
    simp [supportShape, h]
  have hinball : ∀ {j}, D.Borders T j → j ≠ O →
      P.image j '' closedBall 0 1 ⊆ ball 0 1 := fun {j} hj hjO => by
    rw [← himO (ball 0 1)]
    exact closedDisc_subset_disc (sphere_subset_ball hO ha hj hjO)
  have hd0 : ∀ j k, D.Borders T j → D.Borders T k → j ≠ k →
      Disjoint (P.image j '' D.supportShape O j 0) (P.image k '' D.supportShape O k 0) := by
    intro j k hj hk hjk
    rcases eq_or_ne j O with rfl | hjO
    · rw [hO0, hin0 hjk.symm, himO]
      exact disjoint_left.2 fun x hx hx' => by
        linarith [mem_sphere_zero_iff_norm.1 hx, mem_ball_zero_iff.1 (hinball hk hjk.symm hx')]
    rcases eq_or_ne k O with rfl | hkO
    · rw [hO0, hin0 hjO, himO]
      exact disjoint_left.2 fun x hx' hx => by
        linarith [mem_sphere_zero_iff_norm.1 hx, mem_ball_zero_iff.1 (hinball hj hjO hx')]
    rw [hin0 hjO, hin0 hkO]
    exact disjoint_inner_discs hO ha hj hk hjO hkO hjk
  have hx : ∀ j, D.Borders T j → x₀ ∉ P.image j '' D.supportShape O j 0 := fun j hj => by
    rcases eq_or_ne j O with rfl | hjO
    · rw [hO0]; exact disjoint_left.1 (P.disjoint_region hj) hx₀
    · rw [hin0 hjO]; exact disjoint_left.1 (disjoint_region_disc hO ha hj hjO) hx₀
  refine Eventually.and (eventually_all.2 fun j => eventually_all.2 fun k => ?_)
    (eventually_all.2 fun j => ?_)
  · by_cases h : D.Borders T j ∧ D.Borders T k ∧ j ≠ k
    · obtain ⟨U, V, hU, hV, hjU, hkV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
        ((D.isCompact_supportShape O j 0).image (P.image j).continuous)
        ((D.isCompact_supportShape O k 0).image (P.image k).continuous) (hd0 j k h.1 h.2.1 h.2.2)
      filter_upwards [eventually_image_supportShape j hU hjU,
        eventually_image_supportShape k hV hkV] with κ h1 h2 _ _ _
      exact hUV.mono h1 h2
    · exact Eventually.of_forall fun κ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  · by_cases hj : D.Borders T j
    · by_cases hjO : j = O
      · filter_upwards [eventually_image_supportShape j isOpen_compl_singleton
          (subset_compl_singleton_iff.2 (hx j hj))] with κ h1 _
        exact ⟨fun h => h1 h rfl, fun h => absurd hjO h⟩
      · filter_upwards [eventually_image_supportShape j (isOpen_compl_singleton.inter isOpen_ball)
          (subset_inter (subset_compl_singleton_iff.2 (hx j hj))
            ((hin0 hjO).symm ▸ hinball hj hjO))] with κ h1 _
        exact ⟨fun h => (h1 h).1 rfl, fun _ y hy => (h1 hy).2⟩
    · exact Eventually.of_forall fun κ h => absurd h hj

end SlabShear

end Canon.Alexander.Slicing

end
