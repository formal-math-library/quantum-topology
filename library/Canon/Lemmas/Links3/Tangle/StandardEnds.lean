/-
Framed tangles with standard ends: changes of parameter of given speed at the ends, and straight
framed strands.
-/
import Canon.Lemmas.Tangle.FramedStacking
import Canon.Lemmas.Tangle.FramedStraighten

/-!
# Standard ends of framed tangles

Every framed tangle can be moved, with fixed end points, so that near its end points its arcs run
vertically at unit speed and its framing is `(0, -1, 0)`.

## Main definitions and results

* `Published3.StandardEnds.exists_isIncrDiffeo_slope`: a change of the parameter of the unit
  interval with a given slope near both ends.
* `Published3.StandardEnds.IsStraightNearEnds`: the arcs run vertically at unit speed, with the
  framing `(0, -1, 0)`, near the end points.
* `Published3.StandardEnds.exists_fixedEndIsotopic`: every framed tangle can be brought into this
  form.
* `Published3.StandardEnds.graph`, `Published3.StandardEnds.segment`: framed strands that rise at
  constant speed, and straight ones.
-/

namespace Published3.StandardEnds

open Set Filter Topology TangleB
open scoped ContDiff

/-- A property holds near both ends of the unit interval exactly when it holds on two pieces of one
length at its ends. -/
theorem eventually_ends_iff {P : ℝ → Prop} :
    (∀ e ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝[Icc 0 1] e, P t) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, P t := by
  constructor
  · intro h
    obtain ⟨a, ha, h0⟩ := Metric.mem_nhdsWithin_iff.1 (h 0 (Or.inl rfl))
    obtain ⟨b, hb, h1⟩ := Metric.mem_nhdsWithin_iff.1 (h 1 (Or.inr rfl))
    obtain ⟨ε, hε, hεa, hεb, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ ε < b ∧ ε ≤ 1 :=
      ⟨min (min a b / 2) 1, lt_min (half_pos (lt_min ha hb)) one_pos,
        (min_le_left _ _).trans_lt ((half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)),
        (min_le_left _ _).trans_lt ((half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)),
        min_le_right _ _⟩
    refine ⟨ε, hε, fun t ht => ?_⟩
    rcases ht with ht | ht
    · refine h0 ⟨?_, ht.1, ht.2.trans hε1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hεa
    · refine h1 ⟨?_, by linarith [ht.1], ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
  · rintro ⟨ε, hε, h⟩ e (rfl | rfl)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)]
        with t ht ht'
      exact h t (Or.inl ⟨ht.1, le_of_lt ht'⟩)
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show 1 - ε < 1 by linarith))] with t ht ht'
      exact h t (Or.inr ⟨le_of_lt ht', ht.2⟩)

/-- A change of the parameter of the unit interval whose slope near both ends is a given number
`κ ≤ 1`. -/
theorem exists_isIncrDiffeo_slope_of_le {κ : ℝ} (hκ : 0 < κ) (h1 : κ ≤ 1) :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ ∀ t, |t| ≤ 1 / 3 → φ t = κ * t ∧ φ (1 + t) = 1 + κ * t := by
  have hd0 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => κ * t) κ t := fun t => by
    simpa using (hasDerivAt_id t).const_mul κ
  have hd1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 + κ * (t - 1)) κ t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const 1).const_mul κ).const_add 1
  obtain ⟨φ, hφ, hφd, hφ0, hφ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (f₀ := fun t : ℝ => κ * t) (f₁ := fun t : ℝ => 1 + κ * (t - 1))
    (show (1 / 3 : ℝ) < 2 / 3 by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (by fun_prop) (by fun_prop)
    (fun t _ => by rw [(hd0 t).deriv]; exact hκ) (fun t _ => by rw [(hd1 t).deriv]; exact hκ)
    (fun t _ => by linarith)
  have hsurj : Function.Surjective φ := by
    intro y
    by_cases c0 : y / κ ≤ 1 / 3
    · exact ⟨y / κ, (hφ0 _ c0).trans (by field_simp)⟩
    by_cases c1 : 2 / 3 ≤ (y - 1) / κ + 1
    · exact ⟨(y - 1) / κ + 1, (hφ1 _ c1).trans (by field_simp; ring)⟩
    have hy0 : φ (1 / 3) ≤ y := by
      rw [hφ0 _ le_rfl]
      have := (lt_div_iff₀ hκ).1 (not_le.1 c0)
      linarith
    have hy1 : y ≤ φ (2 / 3) := by
      rw [hφ1 _ le_rfl]
      have h2 : (y - 1) / κ < -(1 / 3) := by linarith [not_le.1 c1]
      have := (div_lt_iff₀ hκ).1 h2
      linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num)
      hφ.continuous.continuousOn ⟨hy0, hy1⟩
    exact ⟨t, ht⟩
  refine ⟨φ, ⟨hφ, hφd, hsurj⟩, fun t ht => ⟨hφ0 t (abs_le.1 ht).2, ?_⟩⟩
  rw [hφ1 (1 + t) (by linarith [(abs_le.1 ht).1])]
  ring

/-- A change of the parameter of the unit interval with a given slope near both ends. -/
theorem exists_isIncrDiffeo_slope {κ : ℝ} (hκ : 0 < κ) :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| ≤ δ → φ t = κ * t ∧ φ (1 + t) = 1 + κ * t := by
  have key : ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| ≤ δ → φ t = κ * t ∧ φ (1 + t) = 1 + κ * t := by
    rcases le_total κ 1 with h1 | h1
    · obtain ⟨φ, hφ, h⟩ := exists_isIncrDiffeo_slope_of_le hκ h1
      exact ⟨φ, hφ, 1 / 3, by norm_num, h⟩
    · obtain ⟨φ, hφ, h⟩ := exists_isIncrDiffeo_slope_of_le (inv_pos.2 hκ) (inv_le_one_of_one_le₀ h1)
      refine ⟨Function.invFun φ, hφ.invFun, 1 / 3 / κ, by positivity, fun t ht => ?_⟩
      have h2 : |κ * t| ≤ 1 / 3 := by
        rw [abs_mul, abs_of_pos hκ, mul_comm]
        exact (le_div_iff₀ hκ).1 ht
      obtain ⟨h3, h4⟩ := h (κ * t) h2
      rw [inv_mul_cancel_left₀ hκ.ne'] at h3 h4
      exact ⟨by rw [← hφ.invFun_apply (κ * t), h3], by rw [← hφ.invFun_apply (1 + κ * t), h4]⟩
  obtain ⟨φ, hφ, δ, hδ, h⟩ := key
  have h0 := h 0 (by rw [abs_zero]; exact hδ.le)
  rw [mul_zero, add_zero] at h0
  exact ⟨φ, hφ, h0.1, h0.2, δ, hδ, h⟩

/-- Near the end points of the framed tangle the arcs run vertically, up or down, at unit speed, and
the framing is the constant vector `(0, -1, 0)`. -/
def IsStraightNearEnds {a c : ℕ} (T : FramedTangleB a c) : Prop :=
  ∀ i, ∀ e ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝[Icc 0 1] e,
    (deriv (T.arc i) t = (0, 0, 1) ∨ deriv (T.arc i) t = (0, 0, -1)) ∧ T.arcFrame i t = (0, -1, 0)

/-- **Straight ends.**  Every framed tangle can be moved, with fixed end points,
into a framed tangle whose arcs run vertically at unit speed, and whose framing is `(0, -1, 0)`,
near the end points. -/
theorem exists_fixedEndIsotopic {a c : ℕ} (T : FramedTangleB a c) :
    ∃ S : FramedTangleB a c, T.FixedEndIsotopic S ∧ IsStraightNearEnds S := by
  obtain ⟨R, hTR, hs, hv, hb⟩ := T.exists_fixedEndIsotopic_straight
  -- the speed of the arcs at their end points
  have hdv : ∀ i, ((deriv (R.arc i) 0).1 = 0 ∧ (deriv (R.arc i) 0).2.1 = 0) ∧
      (deriv (R.arc i) 1).1 = 0 ∧ (deriv (R.arc i) 1).2.1 = 0 := fun i => by
    obtain ⟨ε, hε, h⟩ := hv i
    exact ⟨h 0 (Or.inl ⟨le_rfl, hε.le⟩), h 1 (Or.inr ⟨by linarith, le_rfl⟩)⟩
  have hnorm : ∀ v : ℝ × ℝ × ℝ, v.1 = 0 → v.2.1 = 0 → ‖v‖ = |v.2.2| := fun v h1 h2 => by
    rw [Prod.norm_def, Prod.norm_def, h1, h2]
    simp
  have hpos : ∀ i, 0 < ‖deriv (R.arc i) 0‖ := fun i =>
    norm_pos_iff.2 (R.arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩)
  choose φ hφ hφ0 hφ1 δ hδ hφδ using fun i => exists_isIncrDiffeo_slope (inv_pos.2 (hpos i))
  have harc : ∀ i, ContDiff ℝ ∞ fun t => R.arc i (φ i t) := fun i =>
    (R.arc_contDiff i).comp (hφ i).contDiff
  have hR : R.toTangleB.IsReparamOf R.width R.height (fun i t => R.arc i (φ i t)) R.circle :=
    ⟨Equiv.refl _, Equiv.refl _, φ, fun _ t => t, rfl, rfl,
      fun i => ⟨hφ i, hφ0 i, hφ1 i, fun t _ => rfl⟩,
      fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨X, hX, hXarc⟩ : ∃ X : TangleB a c, R.toTangleB.IsReparam X ∧
      ∀ i t, X.arc i t = R.arc i (φ i t) :=
    ⟨mkOfReparam R.width R.height (fun i t => R.arc i (φ i t)) R.circle harc ⟨R.toTangleB, hR⟩,
      isReparam_mkOfReparam harc ⟨R.toTangleB, hR⟩ hR, fun _ _ => rfl⟩
  obtain ⟨S, rfl, hRS⟩ := R.exists_isReparam_toTangle_eq hX
  obtain ⟨ρ, hρ, hc⟩ := hb.exists_pos_forall_mem_framing
  have hSb : S.HasBlackboardEnds :=
    FramedTangleB.hasBlackboardEnds_of_forall_mem_framing hρ fun q hq hz => by
      rw [← hRS.framing_eq] at hq
      rw [← hRS.toTangleB.height_eq] at hz
      exact hc q hq hz
  refine ⟨S, hTR.trans hRS.fixedEndIsotopic, fun i => eventually_ends_iff.2 ?_⟩
  obtain ⟨⟨ε, hε, hstr⟩, hn⟩ := hs i
  obtain ⟨ε', hε', hfr⟩ := hSb i
  set v : ℝ := ‖deriv (R.arc i) 0‖ with hvdef
  have hv0 : 0 < v := hpos i
  -- a vertical vector of length `v` becomes a unit vector after division by `v`
  have hunit : ∀ w : ℝ × ℝ × ℝ, w.1 = 0 → w.2.1 = 0 → ‖w‖ = v →
      v⁻¹ • w = (0, 0, 1) ∨ v⁻¹ • w = (0, 0, -1) := by
    intro w h1 h2 h3
    rw [hnorm w h1 h2] at h3
    rcases abs_eq hv0.le |>.1 h3 with h4 | h4
    · exact Or.inl (Prod.ext (by simp [h1]) (Prod.ext (by simp [h2])
        (by simp [h4, inv_mul_cancel₀ hv0.ne'])))
    · exact Or.inr (Prod.ext (by simp [h1]) (Prod.ext (by simp [h2])
        (by simp [h4, inv_mul_cancel₀ hv0.ne'])))
  have hderiv : ∀ (p w : ℝ × ℝ × ℝ) (e t : ℝ),
      (S.arc i =ᶠ[𝓝 t] fun s => p + (v⁻¹ * (s - e)) • w) → deriv (S.arc i) t = v⁻¹ • w := by
    intro p w e t h
    have h1 : HasDerivAt (fun s : ℝ => v⁻¹ * (s - e)) v⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const e).const_mul v⁻¹
    exact (((h1.smul_const w).const_add p).congr_of_eventuallyEq h).deriv
  obtain ⟨η, hη, hηδ, hηε, hηε'⟩ : ∃ η : ℝ, 0 < η ∧ η < δ i ∧ v⁻¹ * η < ε ∧ η ≤ ε' := by
    refine ⟨min (min (δ i) (v * ε) / 2) ε', ?_, ?_, ?_, min_le_right _ _⟩
    · exact lt_min (half_pos (lt_min (hδ i) (mul_pos hv0 hε))) hε'
    · have h1 := lt_min (hδ i) (mul_pos hv0 hε)
      exact (min_le_left _ _).trans_lt ((half_lt_self h1).trans_le (min_le_left _ _))
    · have h1 := lt_min (hδ i) (mul_pos hv0 hε)
      rw [inv_mul_lt_iff₀ hv0]
      exact (min_le_left _ _).trans_lt ((half_lt_self h1).trans_le (min_le_right _ _))
  have hsmall : ∀ s : ℝ, |s| < η → |v⁻¹ * s| < ε := fun s hs' => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hv0)]
    exact (mul_le_mul_of_nonneg_left hs'.le (inv_pos.2 hv0).le).trans_lt hηε
  refine ⟨η / 2, half_pos hη, fun t ht => ⟨?_, hfr t ?_⟩⟩
  · rcases ht with ht | ht
    · rw [hderiv (R.arc i 0) (deriv (R.arc i) 0) 0 t]
      · exact hunit _ (hdv i).1.1 (hdv i).1.2 rfl
      · filter_upwards [Ioo_mem_nhds (show -η < t by linarith [ht.1])
          (show t < η by linarith [ht.2])] with s hs'
        have h1 : |s| < η := abs_lt.2 hs'
        rw [hXarc, (hφδ i s (h1.trans hηδ).le).1, (hstr _ (hsmall s h1)).1, sub_zero]
    · rw [hderiv (R.arc i 1) (deriv (R.arc i) 1) 1 t]
      · exact hunit _ (hdv i).2.1 (hdv i).2.2 hn.symm
      · filter_upwards [Ioo_mem_nhds (show 1 - η < t by linarith [ht.1])
          (show t < 1 + η by linarith [ht.2])] with s hs'
        have h1 : |s - 1| < η := abs_lt.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        have h2 := (hφδ i (s - 1) (h1.trans hηδ).le).2
        rw [add_sub_cancel] at h2
        rw [hXarc, h2, (hstr _ (hsmall _ h1)).2]
  · rcases ht with ht | ht
    · exact Or.inl ⟨ht.1, by linarith [ht.2]⟩
    · exact Or.inr ⟨by linarith [ht.1], ht.2⟩

/-! ### Straight framed strands -/

/-- The velocity of a strand that rises at constant speed. -/
theorem deriv_graph {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h t : ℝ) :
    deriv (fun t : ℝ => ((1 / 2 + g t, 0, h * t) : ℝ × ℝ × ℝ)) t = (deriv g t, 0, h) := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + g t) (deriv g t) t :=
    (hg.differentiable (by simp) t).hasDerivAt.const_add (1 / 2)
  have h2 : HasDerivAt (fun t : ℝ => h * t) h t := by
    simpa using (hasDerivAt_id t).const_mul h
  exact (h1.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h2)).deriv

/-- The velocity of a straight strand. -/
theorem deriv_line (d h t : ℝ) :
    deriv (fun t : ℝ => ((1 / 2 + d * t, 0, h * t) : ℝ × ℝ × ℝ)) t = (d, 0, h) := by
  rw [deriv_graph (g := fun t => d * t) (by fun_prop)]
  simp

/-- The framed strand `(1/2 + g t, 0, h t)` in a box of width `2` and height `h`; its framing vector
at the parameter `t` is `(f t, -1, 0)`. -/
noncomputable def graph (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t ∧ g t ≤ 1) (h : ℝ) (hh : 0 < h) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (f0 : f 0 = 0) (f1 : f 1 = 0) : FramedTangleB 1 0 where
  width := 2
  height := h
  width_pos := two_pos
  height_pos := hh
  arc := fun _ t => (1 / 2 + g t, 0, h * t)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => by fun_prop
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ h0 => by
    rw [deriv_graph hg] at h0
    exact hh.ne' (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0)
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun _ _ t _ t' _ h' => ⟨Subsingleton.elim _ _,
    mul_left_cancel₀ hh.ne' (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h')⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun _ t ht => by
    obtain ⟨h1, h2⟩ := hg1 t (Ioo_subset_Icc_self ht)
    refine ⟨?_, ?_, ?_, ?_, mul_pos hh ht.1, ?_⟩ <;> dsimp only
    · linarith
    · linarith
    · norm_num
    · norm_num
    · exact mul_lt_of_lt_one_right hh ht.2
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun _ => by
    obtain ⟨h1, h2⟩ := hg1 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨?_, ?_, rfl, Or.inl (mul_zero h)⟩ <;> dsimp only <;> linarith
  arc_one_mem := fun _ => by
    obtain ⟨h1, h2⟩ := hg1 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨?_, ?_, rfl, Or.inr (mul_one h)⟩ <;> dsimp only <;> linarith
  arcFrame := fun _ t => (f t, -1, 0)
  circleFrame := fun j => j.elim0
  arcFrame_not_tangent := fun _ t _ k h0 => by
    rw [deriv_graph hg] at h0
    have h1 : (-1 : ℝ) = k * 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
    linarith
  arcFrame_zero := fun _ => by rw [f0]
  arcFrame_one := fun _ => by rw [f1]
  arcFrame_contDiff := fun _ => hf.prodMk contDiff_const
  circleFrame_not_tangent := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  circleFrame_contDiff := fun j => j.elim0

/-- The function `t² (1 - t)²` has values between `0` and `1` on the unit interval. -/
theorem sq_mem_Icc : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (t * (1 - t)) ^ 2 ∧ (t * (1 - t)) ^ 2 ≤ 1 :=
  fun _ ht => ⟨sq_nonneg _, pow_le_one₀ (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
    (mul_le_one₀ ht.2 (sub_nonneg.2 ht.2) (sub_le_self 1 ht.1))⟩

/-- The derivative of `t² (1 - t)²`. -/
theorem deriv_sq (t : ℝ) :
    deriv (fun t : ℝ => (t * (1 - t)) ^ 2) t = 2 * (t * (1 - t)) * (1 - 2 * t) := by
  have h := ((hasDerivAt_id t).fun_mul ((hasDerivAt_id t).const_sub 1)).fun_pow 2
  rw [show (fun t : ℝ => (t * (1 - t)) ^ 2) = fun t => (id t * (1 - id t)) ^ 2 from rfl, h.deriv]
  simp only [id]
  ring

/-- The straight framed strand from the point `(1/2, 0, 0)` to the point `(1/2 + d, 0, h)`, run at
constant velocity, in a box of width `2` and height `h`; its framing vector at the parameter `t` is
`(f t, -1, 0)`. -/
noncomputable def segment (d h : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (hh : 0 < h) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (f0 : f 0 = 0) (f1 : f 1 = 0) : FramedTangleB 1 0 :=
  graph (fun t => d * t) (by fun_prop) (fun _ ht => ⟨mul_nonneg hd.1 ht.1,
    mul_le_one₀ hd.2 ht.1 ht.2⟩) h hh f hf f0 f1

end Published3.StandardEnds
