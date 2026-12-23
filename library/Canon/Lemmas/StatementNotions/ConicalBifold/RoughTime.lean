/-
A bifold on the line times a manifold in which time is not differentiable.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.StatementNotions.ConicalBifold.Move
import Canon.Lemmas.StatementNotions.ConicalBifold.RoughFunction

/-!
# Bifolds without time

The product of a bifold with the line may be carried by a homeomorphism that shifts time between
the times `0` and `1` by a function of the place.  If this function is smooth off the singular set
and has a corner at a singular point, the new charts are again a bifold atlas of the same pair, but
none of them makes time differentiable at that point.

## Main definition

* `StatementNotions.ConicalBifold.shift`: time shifted by a function of the place.

## Main result

* `StatementNotions.ConicalBifold.exists_rough`: a bifold atlas that is the product before the time
  `0` and after the time `1` and has a singular point where time is not differentiable.
-/

noncomputable section

namespace StatementNotions.ConicalBifold

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open GaugeAnalysis GaugeAnalysis.WebProductCylinder

/-- A small smooth function of time that is not zero at `1 / 2` and vanishes outside `(0, 1)`. -/
theorem exists_small_bump : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ LipschitzWith (1 / 2) χ ∧
    (∀ t, t ≤ 0 ∨ 1 ≤ t → χ t = 0) ∧ χ (1 / 2) ≠ 0 := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := f.contDiff.lipschitzWith_of_hasCompactSupport f.hasCompactSupport one_ne_zero
  have hC0 : (0 : ℝ) < 2 * (C + 1) := by positivity
  refine ⟨fun t => f t / (2 * (C + 1)), f.contDiff.div_const _, ?_, fun t ht => ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have h := hC.dist_le_mul s t
    rw [Real.dist_eq] at h ⊢
    rw [← sub_div, abs_div, abs_of_pos hC0, div_le_iff₀ hC0]
    have h0 : 0 ≤ dist s t := dist_nonneg
    push_cast
    nlinarith
  · beta_reduce
    rw [f.zero_of_le_dist, zero_div]
    rw [Real.dist_eq]
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]
      change (1 / 2 : ℝ) ≤ _
      linarith
    · rw [abs_of_pos (by linarith)]
      change (1 / 2 : ℝ) ≤ _
      linarith
  · have h1 : f (1 / 2) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    beta_reduce
    rw [h1]
    positivity

section Shift

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {χ : ℝ → ℝ}

/-- A shift at most halves distances in time. -/
theorem dist_le_two_mul (hχ : LipschitzWith (1 / 2) χ) {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (s t : ℝ) :
    |s - t| ≤ 2 * |(s + c * χ s) - (t + c * χ t)| := by
  have h1 := hχ.dist_le_mul s t
  rw [Real.dist_eq, Real.dist_eq] at h1
  have h2 : |c * (χ s - χ t)| ≤ |χ s - χ t| := by
    rw [abs_mul, abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  have h3 : |s - t| ≤ |(s + c * χ s) - (t + c * χ t)| + |c * (χ s - χ t)| := by
    have := abs_sub ((s + c * χ s) - (t + c * χ t)) (c * (χ s - χ t))
    rwa [show (s + c * χ s) - (t + c * χ t) - c * (χ s - χ t) = s - t by ring] at this
  push_cast at h1
  linarith

/-- Time shifted by a small function of time, as far as a function of the place says. -/
def shift (hh : Continuous h) (h01 : ∀ p, 0 ≤ h p ∧ h p ≤ 1) (hχ : LipschitzWith (1 / 2) χ)
    (h0 : χ 0 = 0) : ℝ × M ≃ₜ ℝ × M :=
  let f : ℝ × M → ℝ × M := fun q => (q.1 + h q.2 * χ q.1, q.2)
  have hχc : Continuous χ := hχ.continuous
  have hinj : Function.Injective f := fun q q' e => by
    have e2 : q.2 = q'.2 := (Prod.ext_iff.1 e).2
    have e1 : q.1 + h q.2 * χ q.1 = q'.1 + h q'.2 * χ q'.1 := (Prod.ext_iff.1 e).1
    have := dist_le_two_mul hχ (h01 q.2) q.1 q'.1
    rw [e1, e2, sub_self, abs_zero, mul_zero] at this
    exact Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 this)) e2
  have hsurj : Function.Surjective f := fun q => by
    have hle : ∀ t, |h q.2 * χ t| ≤ |t| / 2 := fun t => by
      have h1 := hχ.dist_le_mul t 0
      rw [Real.dist_eq, Real.dist_eq, h0, sub_zero, sub_zero] at h1
      rw [abs_mul, abs_of_nonneg (h01 q.2).1]
      push_cast at h1
      linarith [mul_le_of_le_one_left (abs_nonneg (χ t)) (h01 q.2).2]
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (f := fun t => t + h q.2 * χ t) (c := q.1)
      (by fun_prop) ⟨-(2 * |q.1|), by
        have := (abs_le.1 (hle (-(2 * |q.1|)))).2
        rw [abs_neg, abs_mul, abs_abs, abs_two] at this
        linarith [neg_abs_le q.1]⟩ ⟨2 * |q.1|, by
        have := (abs_le.1 (hle (2 * |q.1|))).1
        rw [abs_mul, abs_abs, abs_two] at this
        linarith [le_abs_self q.1]⟩
    exact ⟨(t, q.2), Prod.ext ht rfl⟩
  { Equiv.ofBijective f ⟨hinj, hsurj⟩ with
    continuous_toFun := by
      change Continuous f
      fun_prop
    continuous_invFun := by
      set e := Equiv.ofBijective f ⟨hinj, hsurj⟩ with he
      change Continuous e.symm
      have h2 : ∀ q, (e.symm q).2 = q.2 := fun q => (Prod.ext_iff.1 (e.apply_symm_apply q)).2
      have h1 : ∀ q, (e.symm q).1 + h q.2 * χ (e.symm q).1 = q.1 := fun q =>
        h2 q ▸ (Prod.ext_iff.1 (e.apply_symm_apply q)).1
      have hfst : Continuous fun q => (e.symm q).1 := continuous_iff_continuousAt.2 fun q₀ => by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun q => ?_)
          (?_ : Tendsto (fun q : ℝ × M => 2 * |q.1 - ((e.symm q₀).1 + h q.2 * χ (e.symm q₀).1)|)
            (𝓝 q₀) (𝓝 0)))
        · have := dist_le_two_mul hχ (h01 q.2) (e.symm q).1 (e.symm q₀).1
          rwa [h1 q] at this
        · have hc : Continuous fun q : ℝ × M =>
              2 * |q.1 - ((e.symm q₀).1 + h q.2 * χ (e.symm q₀).1)| := by fun_prop
          have := hc.tendsto q₀
          rwa [h1 q₀, sub_self, abs_zero, mul_zero] at this
      exact (hfst.prodMk continuous_snd).congr fun q => Prod.ext rfl (h2 q).symm }

end Shift

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- A linear function of time and place that changes along time, next to a bijection of the
places. -/
theorem bijective_prod_comp {L : Coord 3 →L[ℝ] E} (hL : Function.Bijective L)
    {f : Coord 4 →L[ℝ] ℝ} (h0 : f (joinTime 1 0) ≠ 0) :
    Function.Bijective (f.prod (L.comp spaceProj)) := by
  have hsplit : ∀ v : Coord 4, v = v 0 • joinTime 1 0 + joinTime 0 (spaceProj v) := fun v =>
    coord_ext fun k => by cases k using Fin.cases <;> simp [joinTime, spaceProj_apply]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : f v = 0 := congrArg Prod.fst hv
    have h2 : spaceProj v = 0 := hL.1 ((congrArg Prod.snd hv).trans (map_zero L).symm)
    have h3 : joinTime 0 (0 : Coord 3) = 0 := coord_ext fun k => by
      cases k using Fin.cases <;> simp [joinTime]
    rw [hsplit v, h2, h3, add_zero] at h1 ⊢
    rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_left h0] at h1
    rw [h1, zero_smul]
  · rintro ⟨s, b⟩
    obtain ⟨x, rfl⟩ := hL.2 b
    refine ⟨((s - f (joinTime 0 x)) / f (joinTime 1 0)) • joinTime 1 0 + joinTime 0 x,
      Prod.ext ?_ ?_⟩
    · change f _ = s
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h0, sub_add_cancel]
    · change L (spaceProj _) = L x
      rw [map_add, map_smul, spaceProj_joinTime, spaceProj_joinTime, smul_zero, zero_add]

/-- The derivative of a function of time and place next to a chart of the place is bijective at the
free points if the function changes along time. -/
theorem bijective_mfderiv_time {A : BifoldAtlas 3 I M S} {i : A.Index} {z : Coord 4}
    (hz : spaceProj z ∈ A.domain i) (hf : IsFree (A.axes i) (spaceProj z)) {a : Coord 4 → ℝ}
    (ha : DifferentiableAt ℝ a z) (h0 : fderiv ℝ a z (joinTime 1 0) ≠ 0) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I)
      (fun y => (a y, A.chart i (spaceProj y))) z) := by
  let L : Coord 3 →L[ℝ] E := mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) (spaceProj z)
  have hL : Function.Bijective L := A.bijective_mfderiv i _ hz hf
  have hA : MDifferentiableAt 𝓘(ℝ, Coord 3) I (A.chart i) (spaceProj z) :=
    (A.contMDiffAt_chart i _ hz hf).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 3) spaceProj z :=
    spaceProj.contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have e : (mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I) (fun y => (a y, A.chart i (spaceProj y))) z :
      Coord 4 →L[ℝ] ℝ × E) = (fderiv ℝ a z).prod (L.comp spaceProj) := by
    change mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I)
      (fun y => (a y, (A.chart i ∘ spaceProj) y)) z = _
    rw [ha.mdifferentiableAt.mfderiv_prod (hA.comp z hp), mfderiv_comp z hA hp, mfderiv_eq_fderiv,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  exact e ▸ bijective_prod_comp hL h0

/-- A shift by a function of the place is a local diffeomorphism at the free points of the product
charts if the function is smooth there. -/
theorem shift_chart {A : BifoldAtlas 3 I M S} {h : M → ℝ} {χ : ℝ → ℝ}
    (h01 : ∀ p, 0 ≤ h p ∧ h p ≤ 1) (hχ : LipschitzWith (1 / 2) χ) (hχs : ContDiff ℝ ∞ χ)
    (hh : ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x → ContDiffAt ℝ ∞ (h ∘ A.chart i) x)
    {i : A.Index} {z : Coord 4} (hz : spaceProj z ∈ A.domain i)
    (hf : IsFree (A.axes i) (spaceProj z)) :
    ContMDiffAt 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I) ∞
        (fun y => (y 0 + h (A.chart i (spaceProj y)) * χ (y 0), A.chart i (spaceProj y))) z ∧
      Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I)
        (fun y => (y 0 + h (A.chart i (spaceProj y)) * χ (y 0), A.chart i (spaceProj y))) z) := by
  let a : Coord 4 → ℝ := fun y => y 0 + h (A.chart i (spaceProj y)) * χ (y 0)
  have hτ : ContDiff ℝ ∞ fun y : Coord 4 => y 0 := by fun_prop
  have ha : ContDiffAt ℝ ∞ a z := hτ.contDiffAt.add
    (((hh i _ hz hf).comp z spaceProj.contDiff.contDiffAt).mul (hχs.comp hτ).contDiffAt)
  have had : DifferentiableAt ℝ a z := ha.differentiableAt (by simp)
  refine ⟨ha.contMDiffAt.prodMk ((A.contMDiffAt_chart i _ hz hf).comp z
    (spaceProj.contDiff.contMDiff z)), bijective_mfderiv_time hz hf had ?_⟩
  set c : ℝ := h (A.chart i (spaceProj z)) with hc
  have hγ : HasDerivAt (fun t : ℝ => z + t • joinTime 1 0) (joinTime 1 (0 : Coord 3)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (joinTime 1 (0 : Coord 3))).const_add z
  have h1 : HasDerivAt (fun t : ℝ => a (z + t • joinTime 1 0)) (fderiv ℝ a z (joinTime 1 0)) 0 :=
    had.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have e : (fun t : ℝ => a (z + t • joinTime 1 0)) = fun t => (z 0 + t) + c * χ (z 0 + t) := by
    funext t
    simp [a, hc]
  have h2 : HasDerivAt (fun t : ℝ => z 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z 0)
  have h3 : HasDerivAt (fun t : ℝ => (z 0 + t) + c * χ (z 0 + t)) (1 + c * deriv χ (z 0)) 0 := by
    have h4 : HasDerivAt χ (deriv χ (z 0)) (z 0 + 0) := by
      rw [add_zero]
      exact (hχs.differentiable (by simp) _).hasDerivAt
    have h5 := h2.add ((h4.comp 0 h2).const_mul c)
    rwa [mul_one] at h5
  rw [h1.unique (e ▸ h3)]
  have h5 : |deriv χ (z 0)| ≤ 1 / 2 := by
    simpa using norm_deriv_le_of_lipschitz hχ (x₀ := z 0)
  have h6 := abs_le.1 h5
  have h7 := h01 (A.chart i (spaceProj z))
  nlinarith

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- **A bifold without time.**  Over every three-dimensional bifold with a metric and a singular
point there is a four-dimensional one on its product with the line, a product before the time `0`
and after the time `1` and as oriented and with as convex charts as the bifold, with a singular
point at which no chart makes time differentiable. -/
theorem exists_rough {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) (hS : S.Nonempty) :
    ∃ (B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) (univ ×ˢ S)) (m : BifoldMetric B),
      (A.IsOriented → B.IsOriented) ∧
      ((∀ i, Convex ℝ (A.domain i)) → ∀ i, Convex ℝ (B.domain i)) ∧
      (∀ b : Bool, ∃ j : A.Index → B.Index, ∀ i, B.axes (j i) = (A.axes i).map (Fin.succEmb 3) ∧
        B.domain (j i) = {z | z 0 ∈ window (some b) ∧ spaceProj z ∈ A.domain i} ∧
        ∀ t ∈ window (some b), ∀ x ∈ A.domain i, B.chart (j i) (joinTime t x) = (t, A.chart i x) ∧
          m.gram (j i) (joinTime t x) = blockOne (g.gram i x)) ∧
      ∃ q ∈ univ ×ˢ S, ∀ i, ∀ z ∈ B.domain i, B.chart i z = q →
        ¬ DifferentiableAt ℝ (fun y => (B.chart i y).1) z := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨h, hc, h01, hh, hcorner⟩ := exists_corner A hp
  obtain ⟨χ, hχs, hχ, hχ0, hχ1⟩ := exists_small_bump
  let Θ : ℝ × M ≃ₜ ℝ × M := shift hc h01 hχ (hχ0 0 (Or.inl le_rfl))
  have hΘ : ∀ q, Θ q = (q.1 + h q.2 * χ q.1, q.2) := fun _ => rfl
  refine ⟨move (atlas A) Θ (fun _ => Iff.rfl) fun i z hz hf =>
    shift_chart h01 hχ hχs hh hz.2 (isFree_map.1 hf), moveMetric (metric g), fun hA i j U ψ hl =>
    isOriented hA i j U ψ (isLift_of_move hl), fun hA => convex_domain A hA, fun b =>
    ⟨fun i => (some b, i), fun i => ⟨rfl, rfl, fun t ht x _ => ⟨?_, ?_⟩⟩⟩,
    Θ (1 / 2, p), ⟨trivial, hp⟩, fun i z hz e hd => ?_⟩
  · have h0 : χ t = 0 := by
      rcases b with _ | _
      exacts [hχ0 t (Or.inl (le_of_lt ht)), hχ0 t (Or.inr (le_of_lt ht))]
    change Θ (chartMap A i (joinTime t x)) = _
    rw [hΘ, chartMap, joinTime_time, h0, mul_zero, add_zero, spaceProj_joinTime]
  · exact congrArg (fun y => blockOne (g.gram i y)) (spaceProj_joinTime t x)
  · have e' : chartMap A i.2 z = (1 / 2, p) := Θ.injective e
    have e0 : z 0 = 1 / 2 := congrArg Prod.fst e'
    refine hcorner i.2 (spaceProj z) hz.2 (congrArg Prod.snd e') ?_
    have hj : DifferentiableAt ℝ (fun y : Coord 3 => joinTime (1 / 2) y) (spaceProj z) :=
      (contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have hz' : joinTime (1 / 2) (spaceProj z) = z := e0 ▸ joinTime_spaceProj z
    have hd' : DifferentiableAt ℝ (fun y => 1 / 2 + h (A.chart i.2 y) * χ (1 / 2))
        (spaceProj z) :=
      ((hz'.symm ▸ hd : DifferentiableAt ℝ _ (joinTime (1 / 2) (spaceProj z))).comp
        (spaceProj z) hj).congr_of_eventuallyEq (Eventually.of_forall fun y => by
          change _ = 1 / 2 + h (A.chart i.2 (spaceProj (joinTime (1 / 2) y))) * χ (1 / 2)
          rw [spaceProj_joinTime])
    refine ((hd'.sub_const (1 / 2)).mul_const (χ (1 / 2))⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    change h (A.chart i.2 y) = (1 / 2 + h (A.chart i.2 y) * χ (1 / 2) - 1 / 2) * (χ (1 / 2))⁻¹
    rw [add_sub_cancel_left, mul_inv_cancel_right₀ hχ1]

end Product

end StatementNotions.ConicalBifold

end
