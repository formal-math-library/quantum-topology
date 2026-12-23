/-
Exponential decay at the ends of the strip without finitely many points of an edge.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.SectionEmbedding
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedShift

/-!
# The ends of the punctured strip

The strip `[0, 1] × ℝ` without the points `(0, c)`, `c` in a finite set `C`, has two ends at
infinity and one at each of these points, where the coordinate of the middle corner of the triangle,
moved up by `c`, is used.  One weight measures exponential decay at all these ends: the sum of the
weights of the triangles.

## Main definitions

* `Links5.puncturePoint`: the point with a given coordinate at a puncture.
* `Links5.stripWeight`: the weight.

## Main results

* `Links5.punctured_cases`: every point is late at one of the ends or in a compact set.
* `Links5.eventually_decay`: decay of a function and of its derivative at one end.
* `Links5.IsStripTarget.exists_le_exp`: functions that decay at all ends decay with the weight.
* `Links5.memLp_exp_stripWeight`: integrability.
-/

open Set Filter MeasureTheory FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured (moveTime puncturedStrip)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip timeWeight)
open FarFloer.ContactIndependence FarFloer.Signs
open scoped ContDiff Real Topology ENNReal NNReal

noncomputable section

namespace Links5

variable {C : Finset ℝ} {c : ℝ} {d : ℕ}

/-- The point with the coordinate `q` at the puncture `(0, c)`. -/
def puncturePoint (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  moveTime (-c) (cornerPoint q)

/-- Moved down, the point at the puncture is that of the middle corner of the triangle. -/
@[simp]
theorem moveTime_puncturePoint (c : ℝ) (q : ℝ × ℝ) :
    moveTime c (puncturePoint c q) = cornerPoint q := by
  simp [puncturePoint, moveTime]

/-- Translation as a sum. -/
theorem moveTime_eq_add (τ : ℝ) : moveTime τ = fun x => x + (0, -τ) := by
  funext x
  simp [moveTime, Prod.ext_iff, sub_eq_add_neg]

/-- Translation is smooth. -/
theorem contDiff_moveTime (τ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (moveTime τ) := by
  rw [moveTime_eq_add]
  exact contDiff_id.add contDiff_const

/-- Translation keeps the strip. -/
theorem moveTime_mem_strip {τ : ℝ} {x : ℝ × ℝ} : moveTime τ x ∈ strip ↔ x ∈ strip := by
  simp [strip, moveTime]

/-- The punctured strip in terms of triangles. -/
theorem mem_puncturedStrip_iff {x : ℝ × ℝ} :
    x ∈ puncturedStrip C ↔ x ∈ strip ∧ ∀ c ∈ C, moveTime c x ∈ triangleStrip := by
  refine and_congr_right fun hx => forall₂_congr fun c _ => ?_
  have h : moveTime c x ∈ puncturedStrip ({0} : Finset ℝ) ↔
      cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0 := by
    have h := Punctured.cornerSize_moveTime c c x
    rw [sub_self] at h
    simp [puncturedStrip, moveTime_mem_strip, hx, h]
  rw [← h, puncturedStrip_zero]
  exact Iff.rfl

/-- What holds near a puncture holds at the points with an early coordinate there. -/
theorem eventually_puncturePoint {P : ℝ × ℝ → Prop} (h : ∀ᶠ x in 𝓝 ((0 : ℝ), c), P x) :
    ∀ᶠ R : ℝ in atTop, ∀ q ∈ strip, q.2 ≤ -R → P (puncturePoint c q) := by
  obtain ⟨T, δ, K, -, -, hK, hδ, -, hd⟩ := endLimit_cornerPoint.exists_bounds_ge 0
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  have hlim : Tendsto (fun R : ℝ => K * Real.exp (-δ * R)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul K
  filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop T] with R hR hT q hq hqR
  have h1 := hd (endMap (-1) q) ⟨(endMap_mem_strip (-1) hq).1, by
    simp [endMap_apply]; linarith⟩
  rw [endMap_endMap, sub_zero] at h1
  refine hP ?_
  rw [dist_eq_norm, show puncturePoint c q - (0, c) = cornerPoint q by
    simp [puncturePoint, moveTime]]
  refine (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)).trans_lt hR
  simp [endMap_apply]
  nlinarith

/-- The points with an early coordinate at a puncture are on the punctured strip. -/
theorem eventually_puncturePoint_mem (C : Finset ℝ) (c : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∀ q ∈ strip, q.2 ≤ -s → puncturePoint c q ∈ puncturedStrip C := by
  classical
  have hne : ∀ᶠ x in 𝓝 ((0 : ℝ), c), ∀ c' ∈ C.erase c, moveTime c' x ≠ 0 :=
    (Finset.eventually_all _).2 fun c' hc' =>
      (contDiff_moveTime c' (n := 0)).continuous.continuousAt.eventually_ne fun h => by
        have := congrArg Prod.snd h
        simp only [moveTime, Prod.snd_zero] at this
        exact Finset.ne_of_mem_erase hc' (by linarith)
  filter_upwards [eventually_puncturePoint hne, eventually_gt_atTop 0] with s hs hs0 q hq hqs
  have hcq : cornerPoint q ∈ triangleStrip := (cornerPoint_mem hq (by linarith)).1
  have hst : puncturePoint c q ∈ strip := moveTime_mem_strip.2 hcq.1
  refine mem_puncturedStrip_iff.2 ⟨hst, fun c' hc' => ?_⟩
  by_cases h : c' = c
  · rwa [h, moveTime_puncturePoint]
  · exact ⟨moveTime_mem_strip.2 hst, hs q hq hqs c' (Finset.mem_erase.2 ⟨h, hc'⟩)⟩

/-- Smooth maps of the punctured strip are smooth in the coordinate at a puncture. -/
theorem eventually_contDiffOn_puncture {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (puncturedStrip C)) (c : ℝ) :
    ∀ᶠ s : ℝ in atTop, ContDiffOn ℝ ∞ (f ∘ puncturePoint c) (Orientation.endRegion (-1) s) := by
  filter_upwards [eventually_puncturePoint_mem C c, eventually_gt_atTop 0] with s hs hs0
  have h : ∀ q ∈ Orientation.endRegion (-1) s, q ∈ strip ∧ q.2 < -s := fun q hq =>
    ⟨hq.1, by have := hq.2; simp at this; linarith⟩
  exact hf.comp ((contDiff_moveTime (-c)).comp_contDiffOn (contDiffOn_cornerPoint.mono
    fun q hq => (h q hq).2.trans (by linarith))) fun q hq => hs q (h q hq).1 (h q hq).2.le

/-- The point at the puncture tends to it. -/
theorem endLimit_puncturePoint (c : ℝ) : EndLimit (puncturePoint c) (fun _ => ((0 : ℝ), c)) (-1) :=
  (endLimit_cornerPoint.comp_contDiff (contDiff_moveTime (-c))).congr_limit fun _ _ => by
    simp [moveTime]

/-- Every point of the punctured strip is late at an end of the strip, early at a puncture or in a
compact subset. -/
theorem punctured_cases (C : Finset ℝ) (R : ℝ) : ∃ K : Set (ℝ × ℝ), IsCompact K ∧
    K ⊆ puncturedStrip C ∧ ∀ x ∈ puncturedStrip C, x ∈ K ∨ R ≤ |x.2| ∨
      ∃ c ∈ C, ∃ q ∈ strip, q.2 < 0 ∧ q.2 ≤ -R ∧ puncturePoint c q = x := by
  choose K hK hKs hcases using fun c : ℝ => triangle_cases (R + |c|)
  refine ⟨(Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∩ ⋂ c ∈ C, moveTime c ⁻¹' K c, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_biInter fun c _ =>
      (hK c).isClosed.preimage (contDiff_moveTime c (n := 0)).continuous)
  · exact mem_puncturedStrip_iff.2 ⟨⟨hx.1.1, mem_univ _⟩,
      fun c hc => hKs c (mem_iInter₂.1 hx.2 c hc)⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    refine h1 ⟨⟨hx.1.1, abs_le.1 h2.le⟩, mem_iInter₂.2 fun c hc => ?_⟩
    rcases hcases c _ ((mem_puncturedStrip_iff.1 hx).2 c hc) with h | h | ⟨q, hq, hq0, hqR, hqx⟩
    · exact h
    · have h4 : |x.2 - c| ≤ |x.2| + |c| := abs_sub _ _
      have h5 : R + |c| ≤ |x.2 - c| := h
      linarith
    · exact absurd (by rw [puncturePoint, hqx]; simp [moveTime])
        (h3 c hc q hq hq0 (by linarith [abs_nonneg c]))

section Decay

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {σ : ℤˣ}

/-- **Decay at one end**, with one number for the time, the size and the rate. -/
theorem eventually_norm_le (h : EndLimit f (fun _ => 0) σ) :
    ∀ᶠ s : ℝ in atTop, ∀ x ∈ strip, s ≤ ((σ : ℤ) : ℝ) * x.2 →
      ‖f x‖ ≤ s * Real.exp (-(|x.2| / s)) := by
  obtain ⟨T, δ, K, -, -, hK, hδ, -, hd⟩ := h.exists_bounds_ge 0
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop K, eventually_ge_atTop (1 / δ),
    eventually_gt_atTop 0] with s hT hKs hδs hs x hx hxs
  have h1 := hd (endMap σ x) ⟨(endMap_mem_strip σ hx).1, by
    rw [endMap_apply]; exact hT.trans hxs⟩
  have h2 : (endMap σ x).2 = |x.2| := by
    rw [endMap_apply, ← abs_of_nonneg (hs.le.trans hxs)]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [endMap_endMap, sub_zero, h2] at h1
  refine h1.trans (mul_le_mul hKs (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) hs.le)
  have h3 : 1 ≤ δ * s := by rwa [div_le_iff₀' hδ] at hδs
  rw [neg_mul, neg_le_neg_iff, div_le_iff₀ hs]
  nlinarith [abs_nonneg x.2]

/-- Decay of a function and of its derivative at one end. -/
theorem eventually_decay (h : EndLimit f (fun _ => 0) σ) :
    ∀ᶠ s : ℝ in atTop, ∀ x ∈ strip, s ≤ ((σ : ℤ) : ℝ) * x.2 →
      ‖f x‖ ≤ s * Real.exp (-(|x.2| / s)) ∧
        ‖fderivWithin ℝ f strip x‖ ≤ s * Real.exp (-(|x.2| / s)) := by
  have hder : ∀ v : ℝ × ℝ, EndLimit (fun x => fderivWithin ℝ f strip x v) (fun _ => 0) σ :=
    fun v => (h.fderivWithin_apply v).congr_limit fun s _ => by simp
  have hhalf : Tendsto (fun s : ℝ => s / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  filter_upwards [eventually_norm_le h, hhalf.eventually (eventually_norm_le (hder (1, 0))),
    hhalf.eventually (eventually_norm_le (hder (0, 1))), eventually_gt_atTop 0]
    with s h₀ h₁ h₂ hs x hx hxs
  refine ⟨h₀ x hx hxs, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
  have hle : s / 2 * Real.exp (-(|x.2| / (s / 2))) ≤ s / 2 * Real.exp (-(|x.2| / s)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have b₁ := (h₁ x hx (by linarith)).trans hle
  have b₂ := (h₂ x hx (by linarith)).trans hle
  calc ‖fderivWithin ℝ f strip x v‖
      = ‖v.1 • fderivWithin ℝ f strip x (1, 0) + v.2 • fderivWithin ℝ f strip x (0, 1)‖ := by
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
    _ ≤ ‖v‖ * (s / 2 * Real.exp (-(|x.2| / s))) + ‖v‖ * (s / 2 * Real.exp (-(|x.2| / s))) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
        · exact mul_le_mul (norm_fst_le v) b₁ (norm_nonneg _) (norm_nonneg _)
        · exact mul_le_mul (norm_snd_le v) b₂ (norm_nonneg _) (norm_nonneg _)
    _ = s * Real.exp (-(|x.2| / s)) * ‖v‖ := by ring

end Decay

/-! ### The weight -/

/-- A weight of the order of the time at each end: the sum of the weights of the triangles. -/
def stripWeight (C : Finset ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ c ∈ C, endWeight (moveTime c x)

/-- The weight of a triangle is not negative. -/
theorem endWeight_nonneg (x : ℝ × ℝ) : 0 ≤ endWeight x :=
  (abs_nonneg _).trans (le_endWeight x).1

/-- The weight is at least that of each triangle. -/
theorem endWeight_le_stripWeight (hc : c ∈ C) (x : ℝ × ℝ) :
    endWeight (moveTime c x) ≤ stripWeight C x :=
  Finset.single_le_sum (f := fun c => endWeight (moveTime c x)) (fun _ _ => endWeight_nonneg _) hc

/-- The weight is not negative. -/
theorem stripWeight_nonneg (C : Finset ℝ) (x : ℝ × ℝ) : 0 ≤ stripWeight C x :=
  Finset.sum_nonneg fun _ _ => endWeight_nonneg _

/-- The weight is smooth off the punctures. -/
theorem contDiffAt_stripWeight {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    ContDiffAt ℝ ∞ (stripWeight C) x :=
  ContDiffAt.sum fun c hc => (contDiffAt_endWeight ((mem_puncturedStrip_iff.1 hx).2 c hc)).comp x
    (contDiff_moveTime c).contDiffAt

/-- **Growth.**  At each end the weight is at most an affine function of the time. -/
theorem exists_stripWeight_le (C : Finset ℝ) : ∃ a > 0, ∃ B, ∀ᶠ s : ℝ in atTop,
    (∀ x : ℝ × ℝ, s ≤ |x.2| → stripWeight C x ≤ a * |x.2| + B) ∧
      ∀ c ∈ C, ∀ q ∈ strip, q.2 ≤ -s → stripWeight C (puncturePoint c q) ≤ a * |q.2| + B := by
  classical
  -- the other triangles at a puncture
  have hother : ∀ c, ∃ B, 0 ≤ B ∧ ∀ᶠ s : ℝ in atTop, ∀ q ∈ strip, q.2 ≤ -s →
      ∑ c' ∈ C.erase c, endWeight (moveTime c' (puncturePoint c q)) ≤ B := fun c => by
    have hcont : ContinuousAt (stripWeight (C.erase c)) ((0 : ℝ), c) := by
      refine (contDiffAt_stripWeight (mem_puncturedStrip_iff.2 ⟨by simp [strip], fun c' hc' =>
        ⟨moveTime_mem_strip.2 (by simp [strip]), fun h => ?_⟩⟩)).continuousAt
      have := congrArg Prod.snd (mem_singleton_iff.1 h)
      simp only [moveTime, Prod.snd_zero] at this
      exact Finset.ne_of_mem_erase hc' (by linarith)
    exact ⟨stripWeight (C.erase c) ((0 : ℝ), c) + 1,
      add_nonneg (stripWeight_nonneg _ _) zero_le_one,
      eventually_puncturePoint ((hcont.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le)⟩
  choose B hB0 hB using hother
  refine ⟨2 * C.card + 1, by positivity, ∑ c ∈ C, (2 * |c| + 4) + ∑ c ∈ C, B c + 4, ?_⟩
  have hsmall : ∀ᶠ s : ℝ in atTop, ∀ q ∈ strip, q.2 ≤ -s → ‖cornerPoint q‖ < 1 := by
    have h := eventually_puncturePoint (c := 0) (P := fun x => ‖x‖ < 1)
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simp))
    simpa [puncturePoint, moveTime] using h
  filter_upwards [eventually_ge_atTop (1 + ∑ c ∈ C, |c|), hsmall,
    (Finset.eventually_all C).2 fun c _ => hB c] with s hs hsm hBs
  have hC0 : 0 ≤ ∑ c ∈ C, |c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4 : 0 ≤ ∑ c ∈ C, (2 * |c| + 4) := Finset.sum_nonneg fun _ _ => by positivity
  have hBC : 0 ≤ ∑ c ∈ C, B c := Finset.sum_nonneg fun c _ => hB0 c
  refine ⟨fun x hx => ?_, fun c hc q hq hqs => ?_⟩
  · have hle : stripWeight C x ≤ ∑ c ∈ C, (2 * |x.2| + (2 * |c| + 4)) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hcs := Finset.single_le_sum (f := fun c : ℝ => |c|) (fun _ _ => abs_nonneg _) hc
      have h1 : 1 ≤ |(moveTime c x).2| := by
        have : |x.2| - |c| ≤ |x.2 - c| := abs_sub_abs_le_abs_sub _ _
        show 1 ≤ |x.2 - c|
        linarith
      have h2 : |(moveTime c x).2| ≤ |x.2| + |c| := abs_sub _ _
      linarith [endWeight_le_of_time h1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle
    nlinarith [abs_nonneg x.2]
  · have h1 : endWeight (cornerPoint q) ≤ |q.2| + 4 := by
      have hq1 : q.2 ≤ -1 := by linarith
      have h2 := (abs_cornerHeight_cornerPoint hq1).2
      have h3 := (norm_snd_le (cornerPoint q)).trans (hsm q hq hqs).le
      rw [Real.norm_eq_abs] at h3
      rw [endWeight, abs_of_nonpos (by linarith : q.2 ≤ 0)]
      linarith [Transverse.timeWeight_le (cornerPoint q).2,
        Transverse.timeWeight_le (cornerHeight (cornerPoint q))]
    have h5 : stripWeight C (puncturePoint c q) = endWeight (cornerPoint q) +
        ∑ c' ∈ C.erase c, endWeight (moveTime c' (puncturePoint c q)) := by
      rw [stripWeight, ← Finset.add_sum_erase C _ hc, moveTime_puncturePoint]
    have h6 := hBs c hc q hq hqs
    have h7 := Finset.single_le_sum (f := B) (fun c _ => hB0 c) hc
    rw [h5]
    nlinarith [abs_nonneg q.2, Nat.cast_nonneg (α := ℝ) C.card]

/-- **The good right-hand sides:** zero off the punctured strip, smooth on it, and decaying
exponentially with all derivatives at all ends, at a puncture in its own coordinate. -/
structure IsStripTarget (C : Finset ℝ) (f : ℝ × ℝ → Fin d → ℂ) : Prop where
  zero : ∀ x ∉ puncturedStrip C, f x = 0
  contDiffOn : ContDiffOn ℝ ∞ f (puncturedStrip C)
  endLimit : ∀ σ : ℤˣ, EndLimit f (fun _ => 0) σ
  endLimit_puncture : ∀ c ∈ C, EndLimit (f ∘ puncturePoint c) (fun _ => 0) (-1)

/-- **Decay.**  A good right-hand side is bounded by an exponential of the weight. -/
theorem IsStripTarget.exists_le_exp {f : ℝ × ℝ → Fin d → ℂ} (hf : IsStripTarget C f) :
    ∃ k > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖f x‖ ≤ K * Real.exp (-k * stripWeight C x) := by
  obtain ⟨a, ha, B, hB⟩ := exists_stripWeight_le C
  obtain ⟨s, ⟨hW₁, hW₂⟩, h₁, h₂, h₃, hs⟩ := (hB.and ((eventually_norm_le (hf.endLimit 1)).and
    ((eventually_norm_le (hf.endLimit (-1))).and (((Finset.eventually_all C).2 fun c hc =>
      eventually_norm_le (hf.endLimit_puncture c hc)).and (eventually_gt_atTop 0))))).exists
  obtain ⟨S, hS, hSs, hcases⟩ := punctured_cases C s
  set k := 1 / (a * s) with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn
    (f := fun x => Real.exp (k * stripWeight C x) • f x) fun x hx =>
      (Real.continuous_exp.continuousAt.comp
        ((contDiffAt_stripWeight (hSs hx)).continuousAt.const_mul k)).continuousWithinAt.smul
          ((hf.contDiffOn.continuousOn.mono hSs) x hx)
  have hend : ∀ {x : ℝ × ℝ} {t : ℝ}, stripWeight C x ≤ a * t + B →
      ‖f x‖ ≤ s * Real.exp (-(t / s)) →
        ‖f x‖ ≤ max |D| (s * Real.exp (k * B)) * Real.exp (-k * stripWeight C x) := by
    intro x t hW hle
    refine (hle.trans ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hs.le
    have h1 : k * (a * t + B) = t / s + k * B := by rw [hk]; field_simp
    nlinarith
  refine ⟨k, hk0, max |D| (s * Real.exp (k * B)), le_max_of_le_left (abs_nonneg D), fun x => ?_⟩
  by_cases hx : x ∈ puncturedStrip C
  swap
  · rw [hf.zero x hx, norm_zero]
    positivity
  rcases hcases x hx with hm | ht | ⟨c, hc, q, hq, hq0, hqs, rfl⟩
  · have := hD x hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
    exact this.trans ((le_abs_self D).trans (le_max_left _ _))
  · refine hend (hW₁ x ht) ?_
    rcases le_abs.1 ht with h | h
    · exact h₁ x hx.1 (by simpa using h)
    · exact h₂ x hx.1 (by simpa using h)
  · exact hend (hW₂ c hc q hq hqs) (h₃ c hc q hq (by simp; linarith))

/-- The weight is measurable. -/
theorem measurable_stripWeight (C : Finset ℝ) : Measurable (stripWeight C) := by
  have h := contDiff_halfPlanePoint.continuous
  have hW : Measurable endWeight := by
    unfold endWeight cornerHeight timeWeight
    fun_prop
  exact Finset.measurable_sum _ fun c _ =>
    hW.comp (contDiff_moveTime c (n := 0)).continuous.measurable

/-- **Integrability.**  Exponentially small functions of the weight are in every `L^p`. -/
theorem memLp_exp_stripWeight (hC : IsSpaced C) (h0 : (0 : ℝ) ∈ C) {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ⊤) {k : ℝ} (hk : 0 < k) (K : ℝ) :
    MemLp (fun x => K * Real.exp (-k * stripWeight C x)) p (puncturedMeasure C) := by
  set g : ℝ × ℝ → ℝ := fun x => K * Real.exp (-k * stripWeight C x)
  have hU : ∀ c, MeasurableSet (punctureRegion c) := fun c => (measurableSet_regions c).2
  have hgm : Measurable g :=
    ((Real.measurable_exp.comp ((measurable_stripWeight C).const_mul (-k))).const_mul K)
  have hexp := TR.memLp_exp_decay (p := p) hp hp' |K| hk
  have hmono : ∀ {x : ℝ × ℝ} {t : ℝ}, |t| ≤ stripWeight C x →
      ‖g x‖ ≤ ‖|K| * Real.exp (-k * |t|)‖ := fun h => by
    simp only [g, norm_mul, Real.norm_eq_abs, abs_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg K)
  have hin : ∀ c ∈ C, MemLp g p ((puncturedMeasure C).restrict (punctureRegion c)) := by
    intro c hc
    obtain ⟨M, hM⟩ := exists_density_le_mul_corner hC
    have hmap := map_cornerMap_le (C := C) (c := c) (M := M) fun x hx =>
      hM c hc x hx.2 fun h => by
        have := im_cornerExp_pos (c := c) (mem_interior_strip_iff.1 hx.1)
        rw [cornerSize, Complex.normSq_eq_zero, sub_eq_zero] at h
        simp [h] at this
    have hm : AEMeasurable (holoMap (cornerMap c))
        ((puncturedMeasure C).restrict (punctureRegion c)) :=
      ContinuousOn.aemeasurable (fun x hx => (hasFDerivAt_holoMap (hasDerivAt_cornerMap
        (mem_interior_strip_iff.1 hx.1))).continuousAt.continuousWithinAt) (hU c)
    refine MemLp.mono ((hexp.of_measure_le_smul ENNReal.coe_ne_top hmap).comp_of_map hm)
      hgm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have he : (holoMap (cornerMap c) x).2 = cornerHeight (moveTime c x) := by
      simp [holoMap, Complex.equivRealProdCLM_apply, im_cornerMap, cornerHeight, ← cornerExp_zero,
        Punctured.symm_moveTime, cornerExp]
    exact (hmono ((le_endWeight _).2.trans (endWeight_le_stripWeight hc x))).trans_eq
      (by simp [Function.comp_apply, he])
  set A : Set (ℝ × ℝ) := interior strip \ ⋃ c ∈ C, punctureRegion c
  have hA : MeasurableSet A :=
    isOpen_interior.measurableSet.diff (Finset.measurableSet_biUnion _ fun c _ => hU c)
  have hout : MemLp g p ((puncturedMeasure C).restrict A) := by
    obtain ⟨M, hM, hMx⟩ := exists_density_le C (δ := 1 / 4) (by norm_num)
    have hle : (puncturedMeasure C).restrict A ≤
        (ENNReal.ofNNReal ⟨M, hM.le⟩) • volume.restrict strip := by
      have h := map_id_punctured_le (C := C) (M := ⟨M, hM.le⟩) hA fun x hx => hMx x fun c hc => by
        have : 1 / 12 ≤ cornerSize c (Complex.equivRealProdCLM.symm x) :=
          not_lt.1 fun h => hx.2 (mem_iUnion₂.2 ⟨c, hc, hx.1, h⟩)
        norm_num
        linarith
      rwa [Measure.map_id] at h
    refine (hexp.of_measure_le_smul ENNReal.coe_ne_top hle).mono hgm.aestronglyMeasurable
      (Eventually.of_forall fun x => hmono ((le_endWeight x).1.trans ?_))
    simpa [moveTime] using endWeight_le_stripWeight h0 x
  refine ((((memLp_indicator_iff_restrict hA).2 hout).norm).add (memLp_finsetSum C fun c hc =>
    ((memLp_indicator_iff_restrict (hU c)).2 (hin c hc)).norm)).mono hgm.aestronglyMeasurable ?_
  filter_upwards [Punctured.ae_mem_interior C] with x hx
  refine le_trans ?_ (Real.le_norm_self _)
  rw [Pi.add_apply]
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (not_not.1 fun h' => h ⟨hx, h'⟩)
    refine le_trans ?_ ((Finset.single_le_sum (f := fun c => ‖(punctureRegion c).indicator g x‖)
      (fun _ _ => norm_nonneg _) hc).trans (le_add_of_nonneg_left (norm_nonneg _)))
    rw [indicator_of_mem hxc]

end Links5

end
