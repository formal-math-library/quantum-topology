import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockArcs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Place

/-!
# The arcs of a block are immersed in the picture

The arcs run straight at both ends; in between, the direction of an arc turns strictly or moves
across the upright, so its shadow has a velocity. Five of them stay below the equator of the
surface of height `1/2`, so the height does not grow upwards along them; the sixth crosses it on
the cylinder of a leg.

## Main results

* `Canon.ChainMail.coreArc_shadow_ne_zero`: the shadows of the arcs are immersed;
* `Canon.ChainMail.coreArc_near_start`, `Canon.ChainMail.coreArc_near_finish`: the straight parts;
* `Canon.ChainMail.fderiv_blockGauge_coreArc_nonpos`, `Canon.ChainMail.coreArc_silhouette`: the
  sides of the surface on which the arcs run.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma blockGauge_smul {c : ℝ} (hc : c ≠ 0) (x : E3) :
    blockGauge (c • x) = |c| * blockGauge x := by
  rw [blockGauge, blockShape_smul hc, norm_smul, Real.norm_eq_abs, blockGauge, mul_div_assoc]

lemma blockGauge_mirrorPoint (x : E3) : blockGauge (mirrorPoint x) = blockGauge x := by
  simp [blockGauge, norm_mirrorPoint, blockShape_mirrorPoint]

lemma blockGauge_surfacePoint {X : E3} (h : 0 < blockGauge X) :
    blockGauge (surfacePoint X) = 1 / 2 := by
  rw [surfacePoint, blockGauge_smul (inv_ne_zero (by positivity)), abs_of_pos (by positivity)]
  field_simp

/-- The arcs lie on the surface of height `1/2`. -/
theorem blockGauge_coreArc (positive : Bool) (n : Fin 6) (τ : ℝ) :
    blockGauge (coreArc positive n τ) = 1 / 2 := by
  unfold coreArc
  split_ifs <;>
    simp [blockGauge_mirrorPoint, blockGauge_surfacePoint (blockGauge_arcVector_pos _ _)]

/-! ### Straight parts -/

/-- Where the coordinate along the nearer leg is large, the other coordinates make a unit vector. -/
lemma surfacePoint_arcVector_near (n : Fin 6) (τ : ℝ) :
    (τ ≤ 17 / 50 → ∃ p : ℝ × ℝ, planeLength p = 1 / 16 ∧ surfacePoint (arcVector n τ) =
      axisPoint (blockArcEnds n).1.1 (2 - 4 * τ) p.1 p.2) ∧
    (33 / 50 ≤ τ → ∃ p : ℝ × ℝ, planeLength p = 1 / 16 ∧ surfacePoint (arcVector n τ) =
      axisPoint (blockArcEnds n).2.1 (4 * τ - 2) p.1 p.2) := by
  have far : ∀ (k : Fin 4) (b : ℝ) (p : ℝ × ℝ), 5 / 8 ≤ b → planeLength p = 1 →
      ∀ X, X = axisPoint k (16 * b) p.1 p.2 →
      ∃ q : ℝ × ℝ, planeLength q = 1 / 16 ∧ surfacePoint X = axisPoint k b q.1 q.2 := by
    rintro k b p hb hp _ rfl
    refine ⟨(1 / 16 : ℝ) • p, by rw [planeLength_smul (by norm_num), hp, mul_one], ?_⟩
    rw [surfacePoint_far (by linarith) hp]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 1 <;> ring
  have hu : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → ∀ c (a b : ℝ), a ^ 2 = (middleDir c t).1 ^ 2 →
      b ^ 2 = (middleDir c t).2 ^ 2 → planeLength (a, b) = 1 := fun {t} ht c a b ha hb => by
    rw [← planeLength_middleDir c ht, planeLength, planeLength, ha, hb]
  have h1 : planeLength ((0 : ℝ), (-1 : ℝ)) = 1 := by norm_num [planeLength]
  have hz : middleDir 0 0 = (1, 0) ∧ middleDir 1 0 = (1, 0) ∧ middleDir 2 0 = (1, 0) :=
    ⟨middleDir_zero (by decide), middleDir_zero (by decide), middleDir_zero (by decide)⟩
  constructor <;> intro hτ
  · have f := arcFall_eq_line hτ
    have f' := arcFall_eq_zero (τ := 1 - τ) (by linarith)
    have tr : turnShare (4 * τ - 2) = 0 := turnShare_eq_zero (by linarith)
    have hm := turnShare_mem (2 - 4 * τ)
    set T := turnShare (2 - 4 * τ) with hT
    fin_cases n
    · refine far _ _ (-(middleDir 0 T).1, (middleDir 0 T).2) (by linarith)
        (hu hm 0 _ _ (neg_sq _) rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tr, hz.2.2,
          ← hT]
      all_goals ring
    · refine far _ _ (0, -1) (by linarith) h1 _ ?_
      ext l; fin_cases l <;> simp [arcVector, axisPoint, axisDirection, blockArcEnds]
      all_goals ring
    · refine far _ _ ((middleDir 0 T).1, (middleDir 0 T).2) (by linarith)
        (hu hm 0 _ _ rfl rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tr, hz.2.2,
          ← hT]
      all_goals ring
    · refine far _ _ ((middleDir 1 T).1, (middleDir 1 T).2) (by linarith)
        (hu hm 1 _ _ rfl rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tr, hz.1,
          ← hT]
      all_goals ring
    · refine far _ _ ((middleDir 0 T).1, (middleDir 0 T).2) (by linarith)
        (hu hm 0 _ _ rfl rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tr, hz.2.1,
          ← hT]
      all_goals ring
    · refine far _ _ ((middleDir 3 T).1, (middleDir 3 T).2) (by linarith)
        (hu hm 3 _ _ rfl rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, axisPoint, axisDirection, blockArcEnds, tr, ← hT]
      all_goals ring
  · have f := arcFall_eq_zero hτ
    have f' := arcFall_eq_line (τ := 1 - τ) (by linarith)
    have tl : turnShare (2 - 4 * τ) = 0 := turnShare_eq_zero (by linarith)
    have hm := turnShare_mem (4 * τ - 2)
    set T := turnShare (4 * τ - 2) with hT
    fin_cases n
    · refine far _ _ ((middleDir 2 T).1, (middleDir 2 T).2) (by linarith)
        (hu hm 2 _ _ rfl rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tl, hz.1,
          ← hT]
      all_goals ring
    · refine far _ _ (0, -1) (by linarith) h1 _ ?_
      ext l; fin_cases l <;> simp [arcVector, axisPoint, axisDirection, blockArcEnds]
      all_goals ring
    · refine far _ _ (-(middleDir 2 T).1, (middleDir 2 T).2) (by linarith)
        (hu hm 2 _ _ (neg_sq _) rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tl, hz.1,
          ← hT]
      all_goals ring
    · refine far _ _ (-(middleDir 0 T).1, (middleDir 0 T).2) (by linarith)
        (hu hm 0 _ _ (neg_sq _) rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tl, hz.2.1,
          ← hT]
      all_goals ring
    · refine far _ _ (-(middleDir 1 T).1, (middleDir 1 T).2) (by linarith)
        (hu hm 1 _ _ (neg_sq _) rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, sideCoord, axisPoint, axisDirection, blockArcEnds, f, f', tl, hz.1,
          ← hT]
      all_goals ring
    · refine far _ _ (-(middleDir 3 T).1, (middleDir 3 T).2) (by linarith)
        (hu hm 3 _ _ (neg_sq _) rfl) _ ?_
      ext l; fin_cases l <;>
        simp [arcVector, axisPoint, axisDirection, blockArcEnds, tl, ← hT]
      all_goals ring

lemma mirrorPoint_axisPoint (k : Fin 4) (s u v : ℝ) :
    mirrorPoint (axisPoint k s u v) = axisPoint (![0, 3, 2, 1] k) s (-u) v := by
  ext l
  fin_cases k <;> fin_cases l <;> simp [mirrorPoint, axisPoint, axisDirection]

lemma mirrorArc_ends (n : Fin 6) :
    let e := blockArcEnds (mirrorArc n)
    if mirrorReverse n then
      ![0, 3, 2, 1] e.2.1 = (blockArcEnds n).1.1 ∧ ![0, 3, 2, 1] e.1.1 = (blockArcEnds n).2.1
    else
      ![0, 3, 2, 1] e.1.1 = (blockArcEnds n).1.1 ∧ ![0, 3, 2, 1] e.2.1 = (blockArcEnds n).2.1 := by
  fin_cases n <;> decide

/-- An arc runs along its first leg, on the cylinder of radius `1/16`, up to the share `17/50`. -/
theorem coreArc_near_start (positive : Bool) (n : Fin 6) {τ : ℝ} (h : τ ≤ 17 / 50) :
    ∃ p : ℝ × ℝ, planeLength p = 1 / 16 ∧
      coreArc positive n τ = axisPoint (blockArcEnds n).1.1 (2 - 4 * τ) p.1 p.2 := by
  cases positive
  swap; · exact (surfacePoint_arcVector_near n τ).1 h
  have neg : ∀ r : ℝ × ℝ, planeLength (-r.1, r.2) = planeLength r := fun r => by
    simp [planeLength]
  have hend := mirrorArc_ends n
  rw [coreArc, if_neg Bool.false_ne_true]
  cases hr : mirrorReverse n <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at hend ⊢
  · obtain ⟨p, hp, e⟩ := (surfacePoint_arcVector_near (mirrorArc n) τ).1 h
    exact ⟨(-p.1, p.2), (neg p).trans hp, by rw [e, mirrorPoint_axisPoint, hend.1]⟩
  · obtain ⟨p, hp, e⟩ := (surfacePoint_arcVector_near (mirrorArc n) (1 - τ)).2 (by linarith)
    exact ⟨(-p.1, p.2), (neg p).trans hp, by
      rw [e, mirrorPoint_axisPoint, hend.1, show 4 * (1 - τ) - 2 = 2 - 4 * τ by ring]⟩

/-- An arc runs along its last leg, on the cylinder of radius `1/16`, from the share `33/50` on. -/
theorem coreArc_near_finish (positive : Bool) (n : Fin 6) {τ : ℝ} (h : 33 / 50 ≤ τ) :
    ∃ p : ℝ × ℝ, planeLength p = 1 / 16 ∧
      coreArc positive n τ = axisPoint (blockArcEnds n).2.1 (4 * τ - 2) p.1 p.2 := by
  cases positive
  swap; · exact (surfacePoint_arcVector_near n τ).2 h
  have neg : ∀ r : ℝ × ℝ, planeLength (-r.1, r.2) = planeLength r := fun r => by
    simp [planeLength]
  have hend := mirrorArc_ends n
  rw [coreArc, if_neg Bool.false_ne_true]
  cases hr : mirrorReverse n <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at hend ⊢
  · obtain ⟨p, hp, e⟩ := (surfacePoint_arcVector_near (mirrorArc n) τ).2 h
    exact ⟨(-p.1, p.2), (neg p).trans hp, by rw [e, mirrorPoint_axisPoint, hend.2]⟩
  · obtain ⟨p, hp, e⟩ := (surfacePoint_arcVector_near (mirrorArc n) (1 - τ)).1 (by linarith)
    exact ⟨(-p.1, p.2), (neg p).trans hp, by
      rw [e, mirrorPoint_axisPoint, hend.2, show 2 - 4 * (1 - τ) = 4 * τ - 2 by ring]⟩

/-! ### Velocities -/

/-- The velocity of a curve of directions lifted to the surface. -/
lemma hasDerivAt_surfacePoint {X : ℝ → E3} {X' : E3} {τ : ℝ} (hX : HasDerivAt X X' τ)
    (h : 0 < blockGauge (X τ)) :
    HasDerivAt (fun t => surfacePoint (X t)) ((2 * blockGauge (X τ))⁻¹ • X' -
      (fderiv ℝ blockGauge (X τ) X' / (2 * blockGauge (X τ) ^ 2)) • X τ) τ := by
  have hF :=
    ((contDiffAt_blockGauge h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hX
  refine (((hF.const_mul 2).fun_inv (by positivity)).fun_smul hX).congr_deriv ?_
  simp only [Function.comp_apply]
  match_scalars <;> field_simp

/-- The fall along the nearer leg is strict until it is over. -/
lemma exists_hasDerivAt_arcFall {τ : ℝ} (h : τ ≤ 33 / 50) :
    ∃ A ≤ 0, HasDerivAt arcFall A τ ∧ (τ < 33 / 50 → A < 0) := by
  set σ := smoothTransition
  have hd : ∀ c, HasDerivAt (fun t => σ ((t - c) / (1 / 10)))
      (10 * deriv σ ((τ - c) / (1 / 10))) τ := fun c =>
    (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
      |>.comp τ (((hasDerivAt_id τ).sub_const c).div_const (1 / 10))).congr_deriv
      (by simp only [id, σ]; ring)
  have hmono : ∀ y, 0 ≤ deriv σ y := fun y => smoothTransition.monotone.deriv_nonneg
  set a := σ ((τ - 17 / 50) / (1 / 10)) with ha
  set b := σ ((τ - 14 / 25) / (1 / 10)) with hb
  set a' := 10 * deriv σ ((τ - 17 / 50) / (1 / 10)) with ha'
  set b' := 10 * deriv σ ((τ - 14 / 25) / (1 / 10)) with hb'
  have a0 : 0 ≤ a := smoothTransition.nonneg _
  have a1 : a ≤ 1 := smoothTransition.le_one _
  have b1 : b ≤ 1 := smoothTransition.le_one _
  have hb0 : 0 ≤ b' := mul_nonneg (by norm_num) (hmono _)
  have ha0 : 0 ≤ a' := mul_nonneg (by norm_num) (hmono _)
  set g := (1 - a) * (31 - 64 * τ) + a * (4 * (67 / 100 - τ)) with hg
  have hA : HasDerivAt arcFall
      (-b' * g + (1 - b) * (a' * (60 * τ - 708 / 25) - 64 * (1 - a) - 4 * a)) τ := by
    refine (((hd (14 / 25)).const_sub 1).fun_mul ((((hd (17 / 50)).const_sub 1).fun_mul
      (((hasDerivAt_id τ).const_mul (64 : ℝ)).const_sub 31)).fun_add ((hd (17 / 50)).fun_mul
      (((hasDerivAt_id τ).const_sub (67 / 100 : ℝ)).const_mul (4 : ℝ))))).congr_deriv ?_
    simp only [← ha, ← hb, ← ha', ← hb', hg, id]
    ring
  have hg0 : 0 ≤ g := by
    rcases le_or_gt τ (11 / 25) with h' | h'
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg a0 (by linarith))
    · have : a = 1 := smoothTransition.one_of_one_le (by linarith)
      simp only [hg, this]; linarith
  have hcross : a' * (60 * τ - 708 / 25) ≤ 0 := by
    rcases le_or_gt τ (11 / 25) with h' | h'
    · exact mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith)
    · have : deriv σ ((τ - 17 / 50) / (1 / 10)) = 0 := by
        rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))]
        · exact deriv_const _ _
        filter_upwards [eventually_gt_nhds (show 1 < (τ - 17 / 50) / (1 / 10) by linarith)]
          with y hy using smoothTransition.one_of_one_le hy.le
      rw [ha', this]; simp
  refine ⟨_, ?_, hA, fun hlt => ?_⟩
  · nlinarith [mul_nonneg hb0 hg0]
  · have hb2 : b < 1 := smoothTransition.lt_one_of_lt_one (by linarith)
    nlinarith [mul_nonneg hb0 hg0]

/-- In the middle the shadow of a positive arc has a velocity. -/
lemma exists_hasDerivAt_middle (n : Fin 6) {τ : ℝ} (h1 : 17 / 50 ≤ τ) (h2 : τ ≤ 33 / 50) :
    ∃ v, HasDerivAt (fun t => surfacePoint (arcVector n t)) v τ ∧ (v 0 ≠ 0 ∨ v 1 ≠ 0) := by
  have hF := blockGauge_arcVector_pos n τ
  obtain ⟨X', hX⟩ : ∃ X', HasDerivAt (arcVector n) X' τ :=
    ⟨_, ((contDiff_arcVector n).differentiable (by simp)).differentiableAt.hasDerivAt⟩
  refine ⟨_, hasDerivAt_surfacePoint hX hF, ?_⟩
  have hk : ∀ k, HasDerivAt (fun t => arcVector n t k) (X' k) τ := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt τ hX
  have hturn : ∀ᶠ t in 𝓝 τ, turnShare (2 - 4 * t) = 0 ∧ turnShare (4 * t - 2) = 0 := by
    filter_upwards [eventually_gt_nhds (show (13 / 40 : ℝ) < τ by linarith),
      eventually_lt_nhds (show τ < 27 / 40 by linarith)] with t a b
    exact ⟨turnShare_eq_zero (by linarith), turnShare_eq_zero (by linarith)⟩
  have hz : middleDir 0 0 = (1, 0) ∧ middleDir 1 0 = (1, 0) ∧ middleDir 2 0 = (1, 0) :=
    ⟨middleDir_zero (by decide), middleDir_zero (by decide), middleDir_zero (by decide)⟩
  set F := blockGauge (arcVector n τ) with hFdef
  set c := fderiv ℝ blockGauge (arcVector n τ) X' / (2 * F ^ 2) with hc
  have cross : arcVector n τ 0 * X' 1 - arcVector n τ 1 * X' 0 ≠ 0 →
      ((2 * F)⁻¹ • X' - c • arcVector n τ) 0 ≠ 0 ∨ ((2 * F)⁻¹ • X' - c • arcVector n τ) 1 ≠ 0 :=
    fun hne => by
      by_contra! e
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e
      refine hne (mul_left_cancel₀ (show (2 * F)⁻¹ ≠ 0 by positivity) ?_)
      rw [mul_zero]
      linear_combination arcVector n τ 0 * e.2 - arcVector n τ 1 * e.1
  obtain ⟨A, hA0, hA, hA'⟩ := exists_hasDerivAt_arcFall h2
  obtain ⟨B, hB0, hB, hB'⟩ := exists_hasDerivAt_arcFall (τ := 1 - τ) (by linarith)
  have hB2 : HasDerivAt (fun t => arcFall (1 - t)) (-B) τ :=
    (hB.comp τ ((hasDerivAt_id τ).const_sub 1)).congr_deriv (by simp)
  -- between neighbours the direction turns
  have side : ∀ a b : ℝ, (∀ᶠ t in 𝓝 τ, arcVector n t 0 = a * (arcFall (1 - t) + 1) ∧
      arcVector n t 1 = b * (arcFall t + 1)) → a * b ≠ 0 →
      arcVector n τ 0 * X' 1 - arcVector n τ 1 * X' 0 ≠ 0 := fun a b e hab => by
    have d0 := (hk 0).unique (((hB2.add_const 1).const_mul a).congr_of_eventuallyEq
      (e.mono fun t ht => ht.1))
    have d1 := (hk 1).unique (((hA.add_const 1).const_mul b).congr_of_eventuallyEq
      (e.mono fun t ht => ht.2))
    rw [d0, d1, e.self_of_nhds.1, e.self_of_nhds.2]
    have := arcFall_nonneg τ
    have := arcFall_nonneg (1 - τ)
    have : (arcFall (1 - τ) + 1) * A + (arcFall τ + 1) * B < 0 := by
      rcases h2.lt_or_eq with h | h
      · nlinarith [hA' h]
      · nlinarith [hB' (by linarith)]
    intro h0
    refine this.ne (mul_left_cancel₀ hab ?_)
    rw [mul_zero]
    linear_combination h0
  have side' : ∀ a b : ℝ, (∀ᶠ t in 𝓝 τ, arcVector n t 0 = a * (arcFall t + 1) ∧
      arcVector n t 1 = b * (arcFall (1 - t) + 1)) → a * b ≠ 0 →
      arcVector n τ 0 * X' 1 - arcVector n τ 1 * X' 0 ≠ 0 := fun a b e hab => by
    have d0 := (hk 0).unique (((hA.add_const 1).const_mul a).congr_of_eventuallyEq
      (e.mono fun t ht => ht.1))
    have d1 := (hk 1).unique (((hB2.add_const 1).const_mul b).congr_of_eventuallyEq
      (e.mono fun t ht => ht.2))
    rw [d0, d1, e.self_of_nhds.1, e.self_of_nhds.2]
    have := arcFall_nonneg τ
    have := arcFall_nonneg (1 - τ)
    have : (arcFall (1 - τ) + 1) * A + (arcFall τ + 1) * B < 0 := by
      rcases h2.lt_or_eq with h | h
      · nlinarith [hA' h]
      · nlinarith [hB' (by linarith)]
    intro h0
    refine this.ne (mul_left_cancel₀ hab ?_)
    rw [mul_zero]
    linear_combination -h0
  -- across the upright the coordinate along the axis grows
  have axial : ∀ a : Fin 3, a ≠ 2 → ∀ z : ℝ, z ≠ 0 →
      (∀ᶠ t in 𝓝 τ, arcVector n t =
        (64 * t - 32) • EuclideanSpace.single a 1 + z • EuclideanSpace.single 2 1) →
      ((2 * F)⁻¹ • X' - c • arcVector n τ) a ≠ 0 := fun a ha z hz0 e => by
    have dX := hX.unique ((((hasDerivAt_id τ).const_mul (64 : ℝ)).sub_const 32).smul_const
      (EuclideanSpace.single a (1 : ℝ)) |>.add_const (z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      |>.congr_of_eventuallyEq e)
    obtain ⟨k, hk0, hk2⟩ := exists_fderiv_blockGauge_up hF
    have he := e.self_of_nhds
    have hself := fderiv_blockGauge_self hF
    rw [← hFdef] at hself
    nth_rw 2 [he] at hself
    rw [map_add, map_smul, map_smul, hk2, smul_eq_mul, smul_eq_mul] at hself
    have hz2 : arcVector n τ 2 = z := by simp [he, Ne.symm ha]
    have ha' : arcVector n τ a = 64 * τ - 32 := by simp [he, ha]
    rw [hz2] at hself
    simp only [mul_one] at dX
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hc, dX, map_smul,
      PiLp.single_apply, if_pos, ha']
    have : 0 < k * z ^ 2 := by positivity
    field_simp
    intro h0
    rcases div_eq_zero_iff.1 h0 with h | h <;> nlinarith [pow_pos hF 2]
  fin_cases n
  · refine cross (side 1 (-1) ?_ (by norm_num))
    filter_upwards [hturn] with t ht
    simp [arcVector, sideCoord, ht, hz.1, hz.2.2]
  · refine .inr (axial 1 (by decide) (-1) (by norm_num) (.of_forall fun t => ?_))
    ext l; fin_cases l <;> simp [arcVector]
  · refine cross (side (-1) (-1) ?_ (by norm_num))
    filter_upwards [hturn] with t ht
    simp [arcVector, sideCoord, ht, hz.1, hz.2.2]
  · refine cross (side' (-1) 1 ?_ (by norm_num))
    filter_upwards [hturn] with t ht
    simp [arcVector, sideCoord, ht, hz.1, hz.2.1]
  · refine cross (side 1 1 ?_ (by norm_num))
    filter_upwards [hturn] with t ht
    simp [arcVector, sideCoord, ht, hz.1, hz.2.1]
  · refine .inl (axial 0 (by decide) 1 one_ne_zero ?_)
    filter_upwards [hturn] with t ht
    ext l; fin_cases l <;> simp [arcVector, ht, middleDir_three_zero]

/-- The shadows of the arcs are immersed. -/
theorem coreArc_shadow_ne_zero (positive : Bool) (n : Fin 6) (τ : ℝ) :
    deriv (coreArc positive n) τ 0 ≠ 0 ∨ deriv (coreArc positive n) τ 1 ≠ 0 := by
  have hd := ((contDiff_coreArc positive n).differentiable (by simp) τ).hasDerivAt
  have hk : ∀ k, HasDerivAt (fun t => coreArc positive n t k)
      (deriv (coreArc positive n) τ k) τ := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt τ hd
  have straight : ∀ (k : Fin 4) (f : ℝ → ℝ) (d : ℝ), HasDerivAt f d τ → d ≠ 0 →
      (∀ᶠ t in 𝓝 τ, (axisCoord k (coreArc positive n t)).1 = f t) →
      deriv (coreArc positive n) τ 0 ≠ 0 ∨ deriv (coreArc positive n) τ 1 ≠ 0 := by
    intro k f d hf hne e
    by_contra! h
    refine hne ((((hk 0).mul_const (axisDirection k).1).fun_add
      ((hk 1).mul_const (axisDirection k).2)).congr_of_eventuallyEq ?_
      |>.unique hf |>.symm.trans ?_)
    · exact e.mono fun t ht => ht.symm
    · simp [h.1, h.2]
  rcases lt_or_ge τ (17 / 50) with h | h
  · refine straight (blockArcEnds n).1.1 (fun t => 2 - 4 * t) (-4) ?_ (by norm_num) ?_
    · simpa using ((hasDerivAt_id τ).const_mul (4 : ℝ)).const_sub 2
    · filter_upwards [eventually_lt_nhds h] with t ht
      obtain ⟨p, -, e⟩ := coreArc_near_start positive n ht.le
      rw [e, axisCoord_axisPoint]
  rcases lt_or_ge (33 / 50 : ℝ) τ with h' | h'
  · refine straight (blockArcEnds n).2.1 (fun t => 4 * t - 2) 4 ?_ (by norm_num) ?_
    · simpa using ((hasDerivAt_id τ).const_mul (4 : ℝ)).sub_const 2
    · filter_upwards [eventually_gt_nhds h'] with t ht
      obtain ⟨p, -, e⟩ := coreArc_near_finish positive n ht.le
      rw [e, axisCoord_axisPoint]
  cases positive
  swap
  · obtain ⟨v, hv, hne⟩ := exists_hasDerivAt_middle n h h'
    rw [show deriv (coreArc true n) τ = v from hd.unique hv]
    exact hne
  set g : ℝ → ℝ := fun t => if mirrorReverse n then 1 - t else t with hg
  obtain ⟨d, hgd, hd0⟩ : ∃ d, HasDerivAt g d τ ∧ d ≠ 0 := by
    rw [hg]
    cases mirrorReverse n
    · exact ⟨1, hasDerivAt_id τ, one_ne_zero⟩
    · exact ⟨-1, (hasDerivAt_id τ).const_sub 1, by norm_num⟩
  obtain ⟨v, hv, hne⟩ := exists_hasDerivAt_middle (mirrorArc n) (τ := g τ)
    (by simp only [hg]; split_ifs <;> linarith) (by simp only [hg]; split_ifs <;> linarith)
  have hc := hv.scomp τ hgd
  have hcomp : ∀ k : Fin 3, HasDerivAt (fun t => surfacePoint (arcVector (mirrorArc n) (g t)) k)
      (d * v k) τ := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt τ hc).congr_deriv (by simp)
  have e0 : deriv (coreArc false n) τ 0 = -(d * v 0) :=
    (hk 0).unique ((hcomp 0).fun_neg.congr_of_eventuallyEq (.of_forall fun t => by
      simp [coreArc, mirrorPoint, hg]))
  have e1 : deriv (coreArc false n) τ 1 = d * v 1 :=
    (hk 1).unique ((hcomp 1).congr_of_eventuallyEq (.of_forall fun t => by
      simp [coreArc, mirrorPoint, hg]))
  rw [e0, e1]
  exact hne.imp (fun h => neg_ne_zero.2 (mul_ne_zero hd0 h)) (mul_ne_zero hd0)

/-! ### The sides of the surface -/

/-- But for the one on top, the arcs stay where the height does not grow upwards. -/
theorem fderiv_blockGauge_coreArc_nonpos (positive : Bool) {n : Fin 6} (hn : n ≠ 5) (τ : ℝ) :
    fderiv ℝ blockGauge (coreArc positive n τ) (EuclideanSpace.single 2 1) ≤ 0 := by
  obtain ⟨k, hk, e⟩ := exists_fderiv_blockGauge_up
    (x := coreArc positive n τ) (by rw [blockGauge_coreArc]; norm_num)
  rw [e]
  refine mul_nonpos_of_nonneg_of_nonpos hk.le ?_
  have key : ∀ m : Fin 6, m ≠ 5 → ∀ t, surfacePoint (arcVector m t) 2 ≤ 0 := fun m hm t => by
    have h := blockGauge_arcVector_pos m t
    simp only [surfacePoint, PiLp.smul_apply, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have z₁ := (sideCoord_props (show (0 : Fin 4) ≠ 3 by decide)
      (show (2 : Fin 4) ≠ 3 by decide) t).2.2.1
    have z₂ := (sideCoord_props (show (1 : Fin 4) ≠ 3 by decide)
      (show (0 : Fin 4) ≠ 3 by decide) t).2.2.1
    have z₃ := (sideCoord_props (show (0 : Fin 4) ≠ 3 by decide)
      (show (1 : Fin 4) ≠ 3 by decide) t).2.2.1
    fin_cases m <;> simp [arcVector] at hm ⊢ <;> assumption
  cases positive
  · have hm : ∀ m : Fin 6, m ≠ 5 → mirrorArc m ≠ 5 := by decide
    simpa [coreArc, mirrorPoint] using key _ (hm n hn) _
  · exact key n hn τ

/-- Where the height is stationary upwards on the arc on top, the cross product of the velocity
and the gradient of the height points up. -/
theorem coreArc_silhouette (positive : Bool) {τ : ℝ}
    (h : fderiv ℝ blockGauge (coreArc positive 5 τ) (EuclideanSpace.single 2 1) = 0) :
    0 < deriv (coreArc positive 5) τ 0 *
        fderiv ℝ blockGauge (coreArc positive 5 τ) (EuclideanSpace.single 1 1) -
      deriv (coreArc positive 5) τ 1 *
        fderiv ℝ blockGauge (coreArc positive 5 τ) (EuclideanSpace.single 0 1) := by
  set P := coreArc positive 5 τ with hP
  have hF : 0 < blockGauge P := by rw [blockGauge_coreArc]; norm_num
  have hz : P 2 = 0 := by
    obtain ⟨k, hk, e⟩ := exists_fderiv_blockGauge_up hF
    rw [e, mul_eq_zero] at h
    exact h.resolve_left hk.ne'
  -- the place in the plane across the leg
  have hside : 0 ≤ P 1 ∧ (17 / 50 ≤ τ → τ ≤ 33 / 50 → False) := by
    have key : ∀ t, 0 ≤ surfacePoint (arcVector 5 t) 1 ∧
        (17 / 50 ≤ t → t ≤ 33 / 50 → surfacePoint (arcVector 5 t) 2 ≠ 0) := fun t => by
      have hpos := blockGauge_arcVector_pos 5 t
      have hT : turnShare (2 - 4 * t) + turnShare (4 * t - 2) ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨a0, a1⟩ := turnShare_mem (2 - 4 * t)
        obtain ⟨b0, b1⟩ := turnShare_mem (4 * t - 2)
        rcases le_or_gt t (1 / 2) with h | h
        · rw [turnShare_eq_zero (s := 4 * t - 2) (by linarith), add_zero]; exact ⟨a0, a1⟩
        · rw [turnShare_eq_zero (s := 2 - 4 * t) (by linarith), zero_add]; exact ⟨b0, b1⟩
      simp only [surfacePoint, PiLp.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg (by positivity) ?_, fun a b => mul_ne_zero (by positivity) ?_⟩
      · simpa [arcVector] using (middleDir_signs 3 hT).1
      · simp [arcVector, turnShare_eq_zero (show 2 - 4 * t ≤ 71 / 100 by linarith),
          turnShare_eq_zero (show 4 * t - 2 ≤ 71 / 100 by linarith), middleDir_three_zero]
    cases positive
    · have := key (1 - τ)
      simp [hP, coreArc, mirrorArc, mirrorReverse, mirrorPoint] at hz ⊢
      exact ⟨this.1, fun a => lt_of_not_ge fun b => this.2 (by linarith) (by linarith) hz⟩
    · exact ⟨(key τ).1, fun a b => (key τ).2 a b hz⟩
  obtain ⟨hp1, hax, hd0⟩ : P 1 = 1 / 16 ∧ 99 * (1 / 16) ^ 2 < P 0 ^ 2 ∧
      deriv (coreArc positive 5) τ 0 = 4 := by
    have hk : HasDerivAt (fun t => coreArc positive 5 t 0) (deriv (coreArc positive 5) τ 0) τ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ
        ((contDiff_coreArc positive 5).differentiable (by simp) τ).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => 4 * t - 2) 4 τ := by
      simpa using ((hasDerivAt_id τ).const_mul (4 : ℝ)).sub_const 2
    have hround : ∀ u : ℝ, planeLength (u, P 2) = 1 / 16 → |u| = 1 / 16 := fun u e => by
      rwa [hz, planeLength, zero_pow two_ne_zero, add_zero, sqrt_sq_eq_abs] at e
    rcases lt_or_ge τ (17 / 50) with h' | h'
    · obtain ⟨p, hp, e⟩ := coreArc_near_start positive 5 h'.le
      rw [← hP] at e
      refine ⟨?_, ?_, hk.unique (hlin.congr_of_eventuallyEq ?_)⟩
      · have := hround p.1 (by simpa [e, axisPoint] using hp)
        rwa [abs_of_nonneg (by simpa [e, axisPoint, axisDirection, blockArcEnds] using hside.1),
          show p.1 = P 1 by simp [e, axisPoint, axisDirection, blockArcEnds]] at this
      · simp [e, axisPoint, axisDirection, blockArcEnds]; nlinarith
      · filter_upwards [eventually_lt_nhds h'] with t ht
        obtain ⟨q, -, e'⟩ := coreArc_near_start positive 5 ht.le
        simp [e', axisPoint, axisDirection, blockArcEnds]
    rcases le_or_gt τ (33 / 50) with h'' | h''
    · exact (hside.2 h' h'').elim
    obtain ⟨p, hp, e⟩ := coreArc_near_finish positive 5 h''.le
    rw [← hP] at e
    refine ⟨?_, ?_, hk.unique (hlin.congr_of_eventuallyEq ?_)⟩
    · have := hround (-p.1) (by simpa [e, axisPoint, planeLength] using hp)
      rwa [abs_of_nonneg (by simpa [e, axisPoint, axisDirection, blockArcEnds] using hside.1),
        show -p.1 = P 1 by simp [e, axisPoint, axisDirection, blockArcEnds]] at this
    · simp [e, axisPoint, axisDirection, blockArcEnds]; nlinarith
    · filter_upwards [eventually_gt_nhds h''] with t ht
      obtain ⟨q, -, e'⟩ := coreArc_near_finish positive 5 ht.le
      simp [e', axisPoint, axisDirection, blockArcEnds]
  have hD := ((contDiffAt_blockGauge hF).differentiableAt (by simp)).hasFDerivAt
  -- along the axis the height is constant on the cylinder
  have h0 : fderiv ℝ blockGauge P (EuclideanSpace.single 0 1) = 0 := by
    have hline : HasDerivAt (fun t : ℝ => P + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add P
    refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := blockGauge) (by simpa using hD) hline).unique
      ((hasDerivAt_const (0 : ℝ) (8 * (1 / 16) : ℝ)).congr_of_eventuallyEq ?_)
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, 99 * (1 / 16) ^ 2 < (P 0 + t) ^ 2 :=
      ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simpa using hax)
    filter_upwards [hnear] with t ht
    refine blockGauge_cylinder (.inl rfl) (by norm_num) ?_ (by simp; linarith)
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hp1, hz]
    ring
  have h1 : fderiv ℝ blockGauge P (EuclideanSpace.single 1 1) = 8 := by
    have hself := fderiv_blockGauge_self hF
    have hsum : P = P 0 • EuclideanSpace.single 0 1 + P 1 • EuclideanSpace.single 1 1 := by
      ext l; fin_cases l <;> simp [hz]
    rw [blockGauge_coreArc] at hself
    nth_rw 2 [hsum] at hself
    rw [map_add, map_smul, map_smul, h0, smul_zero, zero_add, hp1, smul_eq_mul] at hself
    linarith
  rw [h0, h1, hd0]
  norm_num

end Canon.ChainMail

end
