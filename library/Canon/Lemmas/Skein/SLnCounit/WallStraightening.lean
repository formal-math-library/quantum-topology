/-
An isotopy of the box at the wall which straightens the legs of a vertex next to the wall.
-/
import Canon.Lemmas.Analysis.CompactFamilyBijective
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Analysis.NormalInterpolation
import Canon.Lemmas.Skein.SLnCounit.InteriorScales

/-!
# Straight legs next to the wall

The legs of a vertex next to the wall follow the profile of a fan.  An isotopy supported in a box,
which only moves points along the wall and keeps vertical vectors in the plane of the legs,
scales this profile so that the legs are straight near the vertex, of a given slope, and
unchanged far from it.

## Main definitions

* `Skein.SLnCounit.legFactor`: the scale at each distance from the wall.

## Main results

* `Skein.SLnCounit.exists_legStraightening`: the isotopy.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-- The part of the distances from the wall where the legs are scaled. -/
def legWindow (x : ℝ) : ℝ :=
  smoothStep (1 / 2) (3 / 4) x * (1 - smoothStep (3 / 2) 2 x)

/-- The scale of the legs at the distance `x` from the wall, for the slope `k`. -/
def legFactor (k x : ℝ) : ℝ :=
  1 - legWindow x * (1 - k / fanQuot (x - 1))

/-- The window is between zero and one. -/
theorem legWindow_mem (x : ℝ) : legWindow x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _)),
    mul_le_one₀ (smoothStep_le_one _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (sub_le_self _ (smoothStep_nonneg _ _ _))⟩

/-- Outside `[1/2, 2]` the window is zero. -/
theorem legWindow_eq_zero {x : ℝ} (h : x ≤ 1 / 2 ∨ 2 ≤ x) : legWindow x = 0 := by
  rcases h with h | h
  · rw [legWindow, smoothStep_of_le (show (1 : ℝ) / 2 < 3 / 4 by norm_num) h, zero_mul]
  · rw [legWindow, smoothStep_of_ge (show (3 : ℝ) / 2 < 2 by norm_num) h, sub_self, mul_zero]

/-- The scale is smooth. -/
theorem contDiff_legFactor (k : ℝ) : ContDiff ℝ ∞ (legFactor k) :=
  contDiff_const.sub (((contDiff_smoothStep _ _).mul (contDiff_const.sub
    (contDiff_smoothStep _ _))).mul (contDiff_const.sub (contDiff_const.div
      (contDiff_fanQuot.comp (contDiff_id.sub contDiff_const)) fun _ => (fanQuot_pos _).ne')))

/-- The scale is positive and at most one. -/
theorem legFactor_mem {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1) (x : ℝ) :
    legFactor k x ∈ Ioc (0 : ℝ) 1 := by
  rcases le_or_gt x 2 with hx | hx
  · have hq := one_le_fanQuot (show x - 1 ≤ 1 by linarith)
    have h0 : 0 < k / fanQuot (x - 1) := div_pos hk (fanQuot_pos _)
    have h1 : k / fanQuot (x - 1) ≤ 1 := (div_le_one (fanQuot_pos _)).2 (hk'.trans hq)
    obtain ⟨w0, w1⟩ := legWindow_mem x
    constructor
    · rw [legFactor]
      nlinarith
    · rw [legFactor]
      nlinarith
  · simp [legFactor, legWindow_eq_zero (Or.inr hx.le)]

/-- Far from the vertex the scale is one. -/
theorem legFactor_eq_one (k : ℝ) {x : ℝ} (h : x ≤ 1 / 2 ∨ 2 ≤ x) : legFactor k x = 1 := by
  simp [legFactor, legWindow_eq_zero h]

/-- Near the vertex the scaled profile is linear. -/
theorem legFactor_mul_fan (k : ℝ) {x : ℝ} (hx : x ∈ Icc (3 / 4 : ℝ) (3 / 2)) :
    legFactor k x * WebPicture.fan (x - 1) = k * (x - 1) := by
  rw [legFactor, legWindow, smoothStep_of_ge (show (1 : ℝ) / 2 < 3 / 4 by norm_num) hx.1,
    smoothStep_of_le (show (3 : ℝ) / 2 < 2 by norm_num) hx.2, ← mul_fanQuot]
  have := (fanQuot_pos (x - 1)).ne'
  field_simp
  ring

/-- The function that is one for `|t| ≤ a` and zero for `b ≤ |t|`. -/
def evenCutoff (a b t : ℝ) : ℝ :=
  1 - (smoothStep a b t + smoothStep a b (-t))

/-- Near zero the cutoff is one. -/
theorem evenCutoff_of_abs_le {a b t : ℝ} (hab : a < b) (ht : |t| ≤ a) :
    evenCutoff a b t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  simp [evenCutoff, smoothStep_of_le hab h2, smoothStep_of_le hab (show -t ≤ a by linarith)]

/-- Far from zero the cutoff vanishes. -/
theorem evenCutoff_of_le_abs {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ |t|) :
    evenCutoff a b t = 0 := by
  rcases le_abs.1 ht with h | h
  · simp [evenCutoff, smoothStep_of_ge hab h, smoothStep_of_le hab (show -t ≤ a by linarith)]
  · simp [evenCutoff, smoothStep_of_ge hab h, smoothStep_of_le hab (show t ≤ a by linarith)]

/-- The cutoff is between zero and one. -/
theorem evenCutoff_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (t : ℝ) :
    evenCutoff a b t ∈ Icc (0 : ℝ) 1 := by
  have h0 := smoothStep_nonneg a b t
  have h0' := smoothStep_nonneg a b (-t)
  have h1 := smoothStep_le_one a b t
  have h1' := smoothStep_le_one a b (-t)
  refine ⟨?_, by rw [evenCutoff]; linarith⟩
  rcases le_total 0 t with h | h
  · rw [evenCutoff, smoothStep_of_le hab (show -t ≤ a by linarith)]
    linarith
  · rw [evenCutoff, smoothStep_of_le hab (show t ≤ a by linarith)]
    linarith

/-- The cutoff increases up to zero and decreases from there. -/
theorem mul_deriv_evenCutoff_nonpos {a b : ℝ} (ha : 0 < a) (hab : a < b) (t : ℝ) :
    t * deriv (evenCutoff a b) t ≤ 0 := by
  have hd : ∀ x, HasDerivAt (smoothStep a b) (deriv (smoothStep a b) x) x := fun x =>
    ((contDiff_smoothStep a b).differentiable (by simp) x).hasDerivAt
  have h : HasDerivAt (evenCutoff a b)
      (0 - (deriv (smoothStep a b) t + deriv (smoothStep a b) (-t) * -1)) t :=
    (hasDerivAt_const t 1).sub ((hd t).add ((hd (-t)).comp t (hasDerivAt_id t).neg))
  rw [h.deriv]
  rcases le_or_gt 0 t with ht | ht
  · rw [deriv_smoothStep_of_lt hab (show -t < a by linarith)]
    nlinarith [deriv_smoothStep_nonneg hab t]
  · rw [deriv_smoothStep_of_lt hab (show t < a by linarith)]
    nlinarith [deriv_smoothStep_nonneg hab (-t)]

/-- **Straightening the legs.**  An isotopy supported in the box of half height `ρ`, away from
the wall, which on the plane of the legs scales the second coordinate by `legFactor` and keeps
vertical vectors. -/
theorem exists_legStraightening {k ρ : ℝ} (hk : 0 < k) (hk' : k ≤ 1) (hρ : 0 < ρ) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2) × ℝ))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      CompactFamily.IsIsotopy C φ ∧
      (∀ s z, φ s z ≠ z → (1 / 2 ≤ z.1 0 ∧ z.1 0 ≤ 2) ∧ |z.1 1| ≤ 6 / 5 ∧ |z.2| ≤ ρ) ∧
      ∀ z : EuclideanSpace ℝ (Fin 2) × ℝ, |z.1 1| < 1 → z.2 = 0 →
        φ 1 z = (!₂[z.1 0, legFactor k (z.1 0) * z.1 1], 0) ∧
        ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ, fderiv ℝ (φ 1) z v =
          (!₂[v.1 0, deriv (legFactor k) (z.1 0) * z.1 1 * v.1 0 +
            legFactor k (z.1 0) * v.1 1], v.2) := by
  set p0 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ _ _)
  set p1 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ _ _)
  set p2 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  set e : EuclideanSpace ℝ (Fin 2) × ℝ := (EuclideanSpace.single 1 1, 0)
  have hρ2 : ρ / 2 < ρ := by linarith
  set g : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun s z =>
    s * ((legFactor k (p0 z) - 1) * evenCutoff (ρ / 2) ρ (p2 z)) *
      (p1 z * evenCutoff 1 (6 / 5) (p1 z))
  set Φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s z =>
    z + g s z • e
  have hcut : ∀ a b : ℝ, ContDiff ℝ ∞ (evenCutoff a b) := fun a b =>
    contDiff_const.sub ((contDiff_smoothStep a b).add ((contDiff_smoothStep a b).comp contDiff_neg))
  have hg : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) => g q.1 q.2 :=
    (contDiff_fst.mul ((((contDiff_legFactor k).comp (p0.contDiff.comp contDiff_snd)).sub
      contDiff_const).mul ((hcut _ _).comp (p2.contDiff.comp contDiff_snd)))).mul
      ((p1.contDiff.comp contDiff_snd).mul ((hcut _ _).comp (p1.contDiff.comp contDiff_snd)))
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) => Φ q.1 q.2 :=
    contDiff_snd.add (hg.smul contDiff_const)
  have hmoved : ∀ s z, Φ s z ≠ z →
      (1 / 2 ≤ z.1 0 ∧ z.1 0 ≤ 2) ∧ |z.1 1| ≤ 6 / 5 ∧ |z.2| ≤ ρ := by
    intro s z hne
    by_contra hn
    refine hne ?_
    have : g s z = 0 := by
      simp only [not_and_or, not_le] at hn
      rcases hn with (h | h) | h | h
      · simp [g, p0, legFactor_eq_one k (x := z.1 0) (Or.inl h.le)]
      · simp [g, p0, legFactor_eq_one k (x := z.1 0) (Or.inr h.le)]
      · simp [g, p1, evenCutoff_of_le_abs zero_le_one
          (show (1 : ℝ) < 6 / 5 by norm_num) h.le]
      · simp [g, p2, evenCutoff_of_le_abs (a := ρ / 2) (by linarith) hρ2 h.le]
    simp [Φ, this]
  set C : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {x | ∀ i, |x i| ≤ 2} ×ˢ Icc (-ρ) ρ
  have hC : IsCompact C := by
    refine (Metric.isCompact_of_isClosed_isBounded ?_ ?_).prod isCompact_Icc
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.abs
          continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 4)).subset
        fun x hx => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left (by norm_num)]
      simp only [Real.norm_eq_abs]
      nlinarith [hx 0, hx 1, abs_nonneg (x 0), abs_nonneg (x 1)]
  have hfix : ∀ s z, z ∉ C → Φ s z = z := fun s z hz => by
    by_contra hne
    obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := hmoved s z hne
    refine hz ⟨fun i => ?_, abs_le.1 h2⟩
    fin_cases i
    · exact abs_le.2 ⟨by show (-2 : ℝ) ≤ z.1 0; linarith, h0'⟩
    · exact h1.trans (by norm_num)
  have hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 < (fderiv ℝ (Φ s) z).det := by
    intro s hs z
    have hgs : ContDiff ℝ ∞ (g s) := hg.comp (contDiff_const.prodMk contDiff_id)
    have hd : HasFDerivAt (Φ s) (ContinuousLinearMap.id ℝ _ + (fderiv ℝ (g s) z).smulRight e) z :=
      (hasFDerivAt_id z).add ((hgs.differentiable (by simp) z).hasFDerivAt.smul_const e)
    rw [hd.fderiv, ContinuousLinearMap.det,
      show ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) +
          (fderiv ℝ (g s) z).smulRight e : _ →L[ℝ] _) : _ →ₗ[ℝ] _) =
        LinearMap.id + ((fderiv ℝ (g s) z : _ →ₗ[ℝ] ℝ)).smulRight e from rfl,
      LinearMap.det_id_add_smulRight]
    set m := s * ((legFactor k (p0 z) - 1) * evenCutoff (ρ / 2) ρ (p2 z)) with hm
    set χ := evenCutoff 1 (6 / 5) with hχ
    have hline : HasDerivAt (fun t : ℝ => g s (z + t • e))
        (m * (1 * χ (p1 z) + p1 z * deriv χ (p1 z))) 0 := by
      have hl : HasDerivAt (fun t : ℝ => p1 z + t) 1 0 := (hasDerivAt_id 0).const_add _
      have hχd : HasDerivAt (fun t : ℝ => χ (p1 z + t)) (deriv χ (p1 z) * 1) 0 :=
        (((hcut _ _).differentiable (by simp) _).hasDerivAt).comp_of_eq 0 hl (by simp)
      refine (((hl.mul hχd).const_mul m).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)).congr_deriv (by simp [χ])
      simp [g, m, χ, p0, p1, p2, e]
    have hlin : HasDerivAt (fun t : ℝ => g s (z + t • e)) (fderiv ℝ (g s) z e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
      exact (hgs.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    show 0 < 1 + fderiv ℝ (g s) z e
    rw [hlin.unique hline]
    obtain ⟨l0, l1⟩ := legFactor_mem hk hk' (p0 z)
    obtain ⟨c0, c1⟩ := evenCutoff_mem (a := ρ / 2) (by linarith) hρ2 (p2 z)
    obtain ⟨u0, u1⟩ := evenCutoff_mem zero_le_one (show (1 : ℝ) < 6 / 5 by norm_num) (p1 z)
    have hdu := mul_deriv_evenCutoff_nonpos one_pos (show (1 : ℝ) < 6 / 5 by norm_num) (p1 z)
    rw [← hχ] at u0 u1 hdu
    have hsc : 0 ≤ s * evenCutoff (ρ / 2) ρ (p2 z) ∧ s * evenCutoff (ρ / 2) ρ (p2 z) ≤ 1 :=
      ⟨mul_nonneg hs.1 c0, mul_le_one₀ hs.2 c0 c1⟩
    have hm0 : m ≤ 0 ∧ -1 < m := by
      rw [hm]
      constructor <;> nlinarith
    nlinarith [mul_nonneg (neg_nonneg.2 hm0.1) (neg_nonneg.2 hdu)]
  obtain ⟨hiso, hend⟩ := CompactFamily.exists_isIsotopy hΦ (fun z => by simp [Φ, g]) hC hfix
    fun s hs => ⟨CompactFamily.bijective hΦ hC hfix (fun z => by simp [Φ, g])
      (fun u hu z => (hdet u hu z).ne') hs, hdet s hs⟩
  refine ⟨C, _, hiso, fun s z hne => ?_, fun z hz hz2 => ?_⟩
  · exact hmoved _ z hne
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun w =>
    w + ((legFactor k (p0 w) - 1) * p1 w) • e with hG
  have hnear : (fun w => Φ (Real.smoothTransition 1) w) =ᶠ[𝓝 z] G := by
    filter_upwards [p1.continuous.abs.continuousAt.eventually_lt_const (show |p1 z| < 1 from hz),
      p2.continuous.abs.continuousAt.eventually_lt_const
        (show |p2 z| < ρ / 2 by simp [p2, hz2]; linarith)] with w hw1 hw2
    simp [Φ, G, g, evenCutoff_of_abs_le (show (1 : ℝ) < 6 / 5 by norm_num) hw1.le,
      evenCutoff_of_abs_le hρ2 hw2.le]
  refine ⟨?_, fun v => ?_⟩
  · show Φ (Real.smoothTransition 1) z = _
    rw [hnear.eq_of_nhds]
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp [G, e, hz2])
    fin_cases i
    · simp [G, e]
    · simp [G, e, p0, p1]
      ring
  · have hd : HasFDerivAt G (ContinuousLinearMap.id ℝ _ +
        ((legFactor k (p0 z) - 1) • p1 +
          p1 z • (deriv (legFactor k) (p0 z) • p0)).smulRight e) z :=
      (hasFDerivAt_id z).add ((((((contDiff_legFactor k).differentiable (by simp)
        (p0 z)).hasDerivAt.comp_hasFDerivAt z p0.hasFDerivAt).sub_const 1).mul
          p1.hasFDerivAt).smul_const e)
    rw [hnear.fderiv_eq, hd.fderiv]
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp [e])
    fin_cases i
    · simp [e]
    · simp [e, p0, p1]
      ring

end Skein.SLnCounit

end
