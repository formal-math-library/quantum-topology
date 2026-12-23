/-
Sides below a tube lie below its thinned tubes.
-/
import Canon.Lemmas.Knot.RadialShrink
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeSides

/-!
# Sides below a thinned tube

A side below the closed tube of a knot is one below the tube that is thinned and turned about the
core: between the two edges the level functions of the tubes rise together.

## Main results

* `RefinedNotions.IsTubeSide.of_turned`: the side of the thinned tube.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Canon Bridge HandleCalculus FloerAnalysis GaugeAnalysis.KnotExterior
  FurtherTheory.FloerNaturality FurtherProofs.ContactClass

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T T₁ : Knot.Tube K}

/-- A function that near a point is an increasing function of the distance to the core rises along
the ray. -/
private theorem differential_pos {u : X.carrier → ℝ} {F : ℝ → ℝ} {d : ℝ} {y : E3}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (tubeParam T y))
    (h : ∀ᶠ z in 𝓝 y, u (tubeParam T z) = F (radialSq z)) (hF : HasDerivAt F d (radialSq y))
    (hd : 0 < d) (hy : 0 < radialSq y) :
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u (tubeParam T y)
      (differential (𝓡 3) (𝓡 3) (tubeParam T) y (y - axisPoint (y 0))) := by
  let N : Canon.ClosedOrientedManifold 3 :=
    { carrier := X.carrier, orientation := X.orientation.toOther }
  have hl : ∀ l : Fin 3, HasFDerivAt (fun z : E3 => z l) (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y :=
    fun l => (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun z : E3 => radialSq z) _ y := ((hl 1).pow 2).add ((hl 2).pow 2)
  rw [differential_apply_image (M := N) (T := T) hu h, show fderiv ℝ (fun z => F (radialSq z)) y = _
    from (hF.comp_hasFDerivAt y h1).fderiv]
  have e : radialSq y = y 1 ^ 2 + y 2 ^ 2 := rfl
  rw [e] at hy
  have h2 := axisPoint_apply (y 0)
  simp [h2]
  nlinarith [mul_pos hd hy]

/-- **Thinned tubes.** A side below a tube lies below the tube thinned and turned. -/
theorem IsTubeSide.of_turned {γ s : ℝ} (hs : 1 ≤ s)
    (hT₁ : ∀ t w, T₁ 0 (t, w) = T 0 (t, Circle.exp γ * Knot.radialShrink s w))
    (hw : X.basepoint ∉ T.closedTube) {V : BasedSide X} (hV : IsTubeSide T V) :
    IsTubeSide T₁ V := by
  let N : Canon.ClosedOrientedManifold 3 :=
    { carrier := X.carrier, orientation := X.orientation.toOther }
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction T₁
  have hl := contMDiff_levelFn T
  have hl₁ := contMDiff_levelFn T₁
  have hlev : ∀ {T : Knot.Tube K} {z}, radialSq z < 2 →
      levelFn T (tubeParam T z) = radialSq z - 1 := fun {T z} hz => by
    refine (levelFn_apply T (tubeCoords z).1 (tubeCoords z).2).trans ?_
    rw [norm_sq_tubeCoords, profile_of_le (by linarith)]
  have hr0 : ∀ z : E3, 0 ≤ radialSq z := fun z => by unfold radialSq; positivity
  have hlev₁ : ∀ z, levelFn T (tubeParam T₁ z) = radialSq z / (1 + s * radialSq z) - 1 :=
      fun z => by
    have h1 : tubeParam T₁ z = T 0 ((tubeCoords z).1,
      Circle.exp γ * Knot.radialShrink s (tubeCoords z).2) := hT₁ _ _
    have h2 : radialSq z / (1 + s * radialSq z) ≤ 1 := by
      rw [div_le_one (by nlinarith [hr0 z])]
      nlinarith [hr0 z]
    rw [h1, levelFn_apply, norm_mul, Circle.norm_coe, one_mul, ← Complex.normSq_eq_norm_sq,
      Knot.normSq_radialShrink (by linarith), Complex.normSq_eq_norm_sq, norm_sq_tubeCoords,
      profile_of_le (by linarith)]
  -- the points of the thin tube
  have hpar : ∀ x, levelFn T₁ x < 1 → ∃ y, radialSq y < 2 ∧ tubeParam T₁ y = x := fun x hx => by
    obtain ⟨p, rfl⟩ := not_not.1 fun h => hx.ne (levelFn_of_notMem T₁ h)
    refine ⟨tubeCoords.symm p, not_le.1 fun h => ?_, by simp [tubeParam]⟩
    rw [levelFn_apply, show ‖p.2‖ ^ 2 = radialSq (tubeCoords.symm p) by
      rw [← norm_sq_tubeCoords, ContinuousLinearEquiv.apply_symm_apply], profile] at hx
    nlinarith [Real.smoothTransition.le_one (radialSq (tubeCoords.symm p) - 1 - 1)]
  obtain ⟨ε, hε, hεq⟩ := exists_forall_abs_le hl₁.continuous
    (isOpen_setOfPred_eventually_nhds (p := fun y => q y = levelFn T₁ y - 1)) hq0
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ 1 / 2 :=
    ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hthin : ∀ x, levelFn T₁ x < 1 → -1 ≤ levelFn T x ∧ levelFn T x < 0 := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hpar x hx
    have h1 : 0 < 1 + s * radialSq y := by nlinarith [hr0 y]
    rw [hlev₁, sub_neg, div_lt_one h1, neg_le_sub_iff_le_add, le_add_iff_nonneg_left]
    exact ⟨div_nonneg (hr0 y) h1.le, by nlinarith [hr0 y]⟩
  have hqband : ∀ x, 0 < levelFn T₁ x → levelFn T₁ x ≤ δ →
      q =ᶠ[𝓝 x] fun y => levelFn T₁ y - 1 := fun x h1 h2 =>
    hεq x (by rw [abs_of_pos h1]; exact h2.trans hδε)
  obtain ⟨J, hJ, hJq, hJl, hJm⟩ := exists_join hl₁ (f := fun x => -3 + q x)
    (g := fun x => levelFn T x - 1) (contMDiff_const.add hq) (hl.sub contMDiff_const)
    (α := δ / 2) (β := δ) (by linarith) fun x h1 h2 => by
      have h3 := (hthin x (by linarith)).1
      rw [(hqband x (by linarith) h2).eq_of_nhds]
      linarith
  -- between the edges the function rises along the rays
  have hray : ∀ x, 0 < levelFn T₁ x → levelFn T x ≤ 0 → ¬IsCriticalPoint (𝓡 3) J x :=
      fun x h1 h2 hc => by
    have hrad : Continuous fun y : E3 => radialSq y := by unfold radialSq; fun_prop
    have hdJ : ∀ {f c}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → J =ᶠ[𝓝 x] (fun y => c + f y) →
        ∀ v, differential (𝓡 3) 𝓘(ℝ, ℝ) f x v = 0 := fun hf h v => by
      rw [← (isCritical_congr_const_add hf h).1]
      exact DFunLike.congr_fun hc.2 v
    rcases lt_or_ge δ (levelFn T₁ x) with h3 | h3
    · obtain ⟨y, hy, rfl⟩ := exists_of_mem_closedTube T ((mem_closedTube_iff_levelFn x).2 h2)
      refine (differential_pos (hl.mdifferentiableAt (by simp)) (eventually_of_mem
        ((isOpen_lt hrad continuous_const).mem_nhds (by linarith : radialSq y < 2)) fun z hz =>
          hlev hz) ((hasDerivAt_id _).sub_const 1) one_pos
            ((hr0 y).lt_of_ne' fun h0 => h1.not_ge ?_)).ne' (hdJ (c := -1) hl ?_ _)
      · have h4 : (tubeCoords y).2 = 0 := by
          rwa [← norm_sq_tubeCoords, sq_eq_zero_iff, norm_eq_zero] at h0
        rw [tubeParam, show T 0 (tubeCoords y) = T₁ 0 ((tubeCoords y).1, 0) by
          rw [T₁.core, ← T.core, ← h4], levelFn_apply, profile_of_le] <;> norm_num
      · filter_upwards [hl₁.continuous.continuousAt.eventually_const_lt h3] with z hz
        rw [hJl z hz.le, neg_add_eq_sub]
    obtain ⟨y, hy, rfl⟩ := hpar x (by linarith)
    have h4 : 0 < radialSq y := by linarith [hlev (T := T₁) hy]
    have h5 := differential_pos (hl₁.mdifferentiableAt (by simp)) (eventually_of_mem
      ((isOpen_lt hrad continuous_const).mem_nhds hy) fun z hz => hlev hz)
        ((hasDerivAt_id _).sub_const 1) one_pos h4
    have h6 : HasDerivAt (fun r => r / (1 + s * r) - 1) (1 / (1 + s * radialSq y) ^ 2)
        (radialSq y) := by
      refine (((hasDerivAt_id _).div (((hasDerivAt_id _).const_mul s).const_add 1)
        (by simp only [id]; positivity)).sub_const 1).congr_deriv ?_
      simp only [id]
      ring
    have h7 := differential_pos (hl.mdifferentiableAt (by simp)) (.of_forall hlev₁) h6
      (by positivity) h4
    have h8 := (isCritical_congr_const_add (c := -1) hl₁ ((hqband _ h1 h3).trans
      (.of_forall fun y => (neg_add_eq_sub _ _).symm))).1
    rcases lt_or_ge (levelFn T₁ (tubeParam T₁ y)) (δ / 2) with h9 | h9
    · refine (h8 ▸ h5).ne' (hdJ (c := -3) hq ?_ _)
      filter_upwards [hl₁.continuous.continuousAt.eventually_lt_const h9] with z hz
      exact hJq z hz.le
    · refine ((hJm _ h9 h3).2.2 _ h5 ?_ ?_).ne' (DFunLike.congr_fun hc.2 _)
      · rw [(isCritical_congr_const_add (c := -3) hq (.of_forall fun y => rfl)).1, h8]
        exact h5
      · rw [(isCritical_congr_const_add (c := -1) hl (.of_forall fun y =>
          (neg_add_eq_sub _ _).symm)).1]
        exact h7
  have hJT : ∀ x, levelFn T x ≤ 0 → J x < 0 ∧ (IsCriticalPoint (𝓡 3) J x →
      IsNondegenerateCriticalPoint (𝓡 3) J x ∧ IsLowCritical J x) := fun x hx => by
    rcases lt_or_ge 0 (levelFn T₁ x) with h1 | h1
    · refine ⟨?_, fun hc => absurd hc (hray x h1 hx)⟩
      rcases lt_or_ge δ (levelFn T₁ x) with h2 | h2
      · rw [hJl x h2.le]
        linarith
      rcases lt_or_ge (levelFn T₁ x) (δ / 2) with h3 | h3
      · rw [hJq x h3.le, (hqband x h1 h2).eq_of_nhds]
        linarith
      · linarith [(hJm x h3 h2).2.1]
    · have h2 : J =ᶠ[𝓝 x] fun y => -3 + q y := by
        filter_upwards [hl₁.continuous.continuousAt.eventually_lt_const
          (h1.trans_lt (half_pos hδ))] with z hz
        exact hJq z hz.le
      obtain ⟨-, h3, h4, h5⟩ := isCritical_congr_const_add hq h2
      refine ⟨?_, fun hc => ⟨h4 ((hqT x h1).2 (h3.1 hc)).1, h5.2 ((hqT x h1).2 (h3.1 hc)).2⟩⟩
      rw [h2.eq_of_nhds]
      linarith [(hqT x h1).1]
  obtain ⟨f, Y, hf, hVf, hfT⟩ := hV.exists_isOrdered hw hJ (fun x hx => by
    filter_upwards [hl₁.continuous.continuousAt.eventually_const_lt (show δ < levelFn T₁ x from
      not_le.1 fun h => (hthin x (by linarith)).2.ne hx)] with z hz using hJl z hz.le) hJT
  have hc := fun x => isCritical_congr_const_add (c := -3) hf.morse.1 (x := x)
    (.of_forall fun y => rfl)
  have hs := hf.splitting
  have hT : ∀ x ∈ T₁.closedTube, x ∈ T.closedTube := fun x hx => (mem_closedTube_iff_levelFn x).2
    (hthin x (((mem_closedTube_iff_levelFn x).1 hx).trans_lt one_pos)).2.le
  refine ⟨fun x => -q x, fun x hx => (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans
    (neg_sub _ _), fun x => -3 + f x, ⟨contMDiff_const.add hf.morse.1, fun x hx =>
      (hc x).2.2.1 (hf.morse.2 x ((hc x).2.1.1 hx))⟩, fun x hx => ?_, ⟨Y, f,
      ⟨⟨hs.pseudoGradient.contMDiff_field, fun p hp => hs.pseudoGradient.eq_zero p
        ((hc p).2.1.1 hp), fun x hx => (hc x).1 ▸ hs.pseudoGradient.pos x (mt (hc x).2.1.2 hx)⟩,
        hs.cut, fun p hp => (hs.neg_iff p ((hc p).2.1.1 hp)).trans (hc p).2.2.2.symm⟩, hVf.symm⟩,
    fun x hx _ h => ?_⟩
  · filter_upwards [hfT x (hT x hx), hl₁.continuous.continuousAt.eventually_lt_const
      (((mem_closedTube_iff_levelFn x).1 hx).trans_lt (half_pos hδ))] with y h1 h2
    rw [h1, hJq y h2.le]
    ring
  · have h1 := closure_lt_subset_le hf.morse.1.continuous continuous_const (hVf ▸ h)
    have h2 := (hJT x ((mem_closedTube_iff_levelFn x).1 (hT x hx))).1
    rw [mem_ofPred_eq, (hfT x (hT x hx)).eq_of_nhds] at h1
    linarith

end RefinedNotions
