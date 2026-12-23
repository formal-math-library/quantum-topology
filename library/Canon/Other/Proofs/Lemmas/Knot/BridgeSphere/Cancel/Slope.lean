import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Cancel.Lobe
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A function without critical points on a lobe

In the linearising coordinate of a lobe the direction towards the saddle, weighted by a function
which is constant on the boundary, has no critical points on the closed lobe. Joined to the first
coordinate near the saddle it gives a function which has none there either and whose differential
on the boundary is never a non-positive multiple of that of the original function.

## Main statements

* `Canon.BridgeSphere.IsSaddleLobe.exists_slope`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Metric Real

namespace Canon.BridgeSphere

/-- The Euclidean length in the plane. -/
private abbrev len (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

/-- The cosine of the angle of a vector with the first axis. -/
private abbrev cosAngle (v : ℝ × ℝ) : ℝ := v.1 / len v

/-- A smooth cutoff, `1` for `t² ≤ 1/4` and `0` for `t² ≥ 1/2`. -/
private abbrev cut (t : ℝ) : ℝ := smoothTransition (2 - 4 * t ^ 2)

lemma len_pos {v : ℝ × ℝ} (h : v ≠ 0) : 0 < len v := by
  refine Real.sqrt_pos.2 ?_
  by_contra! hle
  have h1 : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact h (Prod.ext_iff.2 ⟨by simpa using h1, by simpa using h2⟩)

lemma cosAngle_le_one (v : ℝ × ℝ) : cosAngle v ≤ 1 := by
  rcases (Real.sqrt_nonneg (v.1 ^ 2 + v.2 ^ 2)).eq_or_lt with e | e
  · simp [cosAngle, len, ← e]
  · rw [cosAngle, div_le_one e]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg v.2])

/-- The derivative of the cosine of the angle. -/
lemma hasFDerivAt_cosAngle {z : ℝ × ℝ → ℝ × ℝ} {z' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {x : ℝ × ℝ}
    (hz : HasFDerivAt z z' x) (h0 : z x ≠ 0) :
    ∃ u' : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => cosAngle (z y)) u' x ∧
      ∀ v, u' v = (z x).2 * ((z x).2 * (z' v).1 - (z x).1 * (z' v).2) / len (z x) ^ 3 := by
  have hN := len_pos h0
  have hsq : len (z x) ^ 2 = (z x).1 ^ 2 + (z x).2 ^ 2 := Real.sq_sqrt (by positivity)
  have hl : HasFDerivAt (fun y => len (z y))
      ((1 / (2 * len (z x))) • ((2 * (z x).1) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp z' +
        (2 * (z x).2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp z')) x := by
    refine HasFDerivAt.sqrt ?_ fun e => hN.ne' (by simp [len, e])
    simpa using (hz.fst.pow 2).fun_add (hz.snd.pow 2)
  refine ⟨_, hz.fst.mul ((hasDerivAt_inv hN.ne').comp_hasFDerivAt x hl), fun v => ?_⟩
  simp
  field_simp
  linear_combination (z' v).1 * hsq

lemma cut_eq_one {t : ℝ} (ht : t ^ 2 ≤ 1 / 4) : cut t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma cut_eq_zero {t : ℝ} (ht : 1 / 2 ≤ t ^ 2) : cut t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma contDiff_cut : ContDiff ℝ ∞ cut := smoothTransition.contDiff.comp (by fun_prop)

/-- The cutoff rises on the negative half line. -/
lemma deriv_cut_nonneg {t : ℝ} (ht : t ≤ 0) : 0 ≤ deriv cut t := by
  have h1 : HasDerivAt cut (deriv smoothTransition (2 - 4 * t ^ 2) * (-(4 * (2 * t)))) t := by
    refine (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      (((hasDerivAt_pow 2 t).const_mul (4 : ℝ)).const_sub 2)).congr_deriv ?_
    simp
  rw [h1.deriv]
  exact mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith)

variable {P : ℝ × ℝ → ℝ} {Om Dl A : Set (ℝ × ℝ)} {m : ℝ × ℝ} {r ρ : ℝ}
  {X z : ℝ × ℝ → ℝ × ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}

namespace IsLobeCoordinate

variable (hz : IsLobeCoordinate Dl m r X Φ ρ A z)
include hz

lemma hasFDerivAt (hx : x ∈ A) : HasFDerivAt z (fderiv ℝ z x) x :=
  ((hz.smooth.contDiffAt (hz.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

lemma ne_zero (hx : x ∈ A) (hm : x ≠ m) : z x ≠ 0 := fun e => hm ((hz.eq_zero_iff x hx).1 e)

lemma surjective_fderiv (hx : x ∈ A) (w : ℝ × ℝ) : ∃ v, fderiv ℝ z x v = w :=
  LinearMap.injective_iff_surjective.1
    (show Function.Injective (fderiv ℝ z x : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) from hz.injective_fderiv x hx) w

lemma cosAngle_flow (hx : x ∈ A) (t : ℝ) : cosAngle (z (Φ t x)) = cosAngle (z x) := by
  simp only [cosAngle, (hz.equivariant x hx t).2, len, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le,
    mul_div_mul_left _ _ (exp_pos _).ne']

/-- Near the saddle the cosine of the angle is a function `w` of `a * b` which has its strict
maximum at `0` and is strictly monotone on either side. -/
lemma exists_slice (h : IsSaddleLobe P Om Dl m r) (hF : IsLobeFlow P Dl m r X Φ ρ) :
    ∃ η > 0, ∃ w : ℝ → ℝ,
      (∀ I, |I| < η → 0 < w I ∧ w I ≤ 1 ∧ ∃ w', HasDerivAt w w' I ∧ (I ≠ 0 → I * w' < 0)) ∧
      ∀ x : ℝ × ℝ, -(r / 4) < x.1 → x.1 < 0 → |x.2| ≤ r / 2 → |x.1 * x.2| < η →
        x ∈ A ∧ cosAngle (z x) = w (x.1 * x.2) := by
  have hr := h.chart.pos
  set w₀ : ℝ := r / 4
  have hw₀ : 0 < w₀ := by positivity
  set y : ℝ → ℝ × ℝ := fun I => (-w₀, -I / w₀)
  have hy0 : y 0 = (-w₀, 0) := by simp [y]
  have hyD : y 0 ∈ Dl := hy0 ▸ h.axis_mem hw₀ (by simp only [w₀]; linarith)
  have hyA : y 0 ∈ A := hz.subset ⟨subset_closure hyD, h.ne_zero_of_mem hyD⟩
  have hyz : z (y 0) = (1, 0) := hy0 ▸ hz.axis
  set q : ℝ × ℝ := (0, -1 / w₀)
  have hyd : ∀ I, HasDerivAt y q I := fun I =>
    (hasDerivAt_const I (-w₀)).prodMk (((hasDerivAt_id I).neg.div_const w₀).congr_deriv (by simp))
  set d := (fderiv ℝ z (y 0) q).2
  have hd0 : d ≠ 0 := by
    intro e
    have hXy : X (y 0) = (-w₀, 0) := by
      rw [hy0, hF.field_saddle]
      · simp
      · simp [Prod.norm_def, abs_of_pos hw₀]; simp only [w₀]; constructor <;> linarith
    have h1 := hz.fderiv_field _ hyA
    rw [hXy, hyz] at h1
    set a := (fderiv ℝ z (y 0) q).1
    have h3 : fderiv ℝ z (y 0) (q - (-a) • ((-w₀, 0) : ℝ × ℝ)) = 0 := by
      rw [map_sub, map_smul, h1]
      refine Prod.ext (by simp [a]) ?_
      show d - -a • -(0 : ℝ) = 0
      simp [e]
    have h4 := congrArg Prod.snd (hz.injective_fderiv _ hyA (h3.trans (map_zero _).symm))
    simp [q, hw₀.ne'] at h4
  set Br : ℝ → ℝ := fun I =>
    (z (y I)).2 * (fderiv ℝ z (y I) q).1 - (z (y I)).1 * (fderiv ℝ z (y I) q).2
  have hzyc : ContinuousAt (fun I => z (y I)) 0 :=
    (hz.hasFDerivAt hyA).continuousAt.comp' (hyd 0).continuousAt
  have hBrc : ContinuousAt Br 0 := by
    have := ((hz.smooth.continuousOn_fderiv_of_isOpen hz.isOpen (by simp)).continuousAt
      (hz.isOpen.mem_nhds hyA)).comp' (f := y) (hyd 0).continuousAt
    have hfz : ContinuousAt (fun I => fderiv ℝ z (y I) q) 0 := this.clm_apply continuousAt_const
    exact (hzyc.snd.mul hfz.fst).sub (hzyc.fst.mul hfz.snd)
  have e1 : ∀ᶠ I in 𝓝 (0 : ℝ), y I ∈ A :=
    (hyd 0).continuousAt.preimage_mem_nhds (hz.isOpen.mem_nhds hyA)
  have e2 : ∀ᶠ I in 𝓝 (0 : ℝ), 0 < (z (y I)).1 :=
    hzyc.fst.eventually_const_lt (by simp [hyz])
  have e3 : ∀ᶠ I in 𝓝 (0 : ℝ), Br I * d < 0 := by
    refine (hBrc.mul continuousAt_const).eventually_lt_const ?_
    show ((z (y 0)).2 * (fderiv ℝ z (y 0) q).1 - (z (y 0)).1 * d) * d < 0
    rw [hyz]
    linarith [mul_self_pos.2 hd0]
  have e4 : ∀ᶠ I in 𝓝 (0 : ℝ), I ≠ 0 → 0 < (z (y I)).2 / I * d := by
    have hd : HasDerivAt (fun I => (z (y I)).2) d 0 :=
      ((hz.hasFDerivAt hyA).comp_hasDerivAt (0 : ℝ) (hyd 0)).snd
    have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mul_const d
    simp only [zero_add, hyz, sub_zero, smul_eq_mul] at ht
    have := ht.eventually_const_lt (mul_self_pos.2 hd0)
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with I hI hI0
    rw [div_eq_inv_mul]; exact hI hI0
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.1 ((e1.and e2).and (e3.and e4))
  refine ⟨η, hη, fun I => cosAngle (z (y I)), fun I hI => ?_, fun x h1 h2 h3 h4 => ?_⟩
  · obtain ⟨⟨hA, h1⟩, h3, h4⟩ := hall (y := I) (by rwa [dist_zero_right, Real.norm_eq_abs])
    have hne : z (y I) ≠ 0 := fun e => by rw [e] at h1; simp at h1
    obtain ⟨u', hu', hu'v⟩ := hasFDerivAt_cosAngle (hz.hasFDerivAt hA) hne
    refine ⟨div_pos h1 (len_pos hne), cosAngle_le_one _, u' q, hu'.comp_hasDerivAt I (hyd I),
      fun hI0 => ?_⟩
    rw [hu'v]
    have hm : ((z (y I)).2 / I * d) * (Br I * d) < 0 := mul_neg_of_pos_of_neg (h4 hI0) h3
    have hk : 0 < I ^ 2 / (d ^ 2 * len (z (y I)) ^ 3) := by
      have := len_pos hne; positivity
    calc I * ((z (y I)).2 * Br I / len (z (y I)) ^ 3)
        = ((z (y I)).2 / I * d * (Br I * d)) * (I ^ 2 / (d ^ 2 * len (z (y I)) ^ 3)) := by
          field_simp
      _ < 0 := mul_neg_of_neg_of_pos hm hk
  set τ := Real.log (w₀ / -x.1)
  have hτ : 0 ≤ τ := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hexp : exp τ = w₀ / -x.1 := Real.exp_log (div_pos hw₀ (by linarith))
  have hΦ : Φ τ x = y (x.1 * x.2) := by
    have hne := h2.ne
    have hwne := hw₀.ne'
    have e1 : x.1 * exp τ = -w₀ := by rw [hexp]; field_simp
    have e2 : x.2 * exp (-τ) = -(x.1 * x.2) / w₀ := by rw [exp_neg, hexp]; field_simp
    rw [hF.saddle x τ hτ ?_ h3, e1, e2]
    rw [e1, abs_neg, abs_of_pos hw₀]; simp only [w₀]; linarith
  have hyA' := (hall (y := x.1 * x.2) (by rwa [dist_zero_right, Real.norm_eq_abs])).1.1
  have hback : Φ (-τ) (y (x.1 * x.2)) = x := by rw [← hΦ, ← hF.add, neg_add_cancel, hF.zero]
  refine ⟨hback ▸ (hz.equivariant _ hyA' (-τ)).1, ?_⟩
  show cosAngle (z x) = cosAngle (z (y (x.1 * x.2)))
  rw [← hz.cosAngle_flow hyA' (-τ), hback]

/-- A boundary point of the lobe off the saddle is not in the direction of the saddle. -/
lemma snd_ne_zero (h : IsSaddleLobe P Om Dl m r) (hF : IsLobeFlow P Dl m r X Φ ρ)
    (hx : x ∈ closure Dl) (hPx : P x = P 0) (h0 : x ≠ 0) (hpos : 0 < (z x).1) : (z x).2 ≠ 0 := by
  intro hz2
  have hr := h.chart.pos
  have hxA : x ∈ A := hz.subset ⟨hx, h0⟩
  set p₀ : ℝ × ℝ := (-(r / 4), 0)
  have hpD : p₀ ∈ Dl := h.axis_mem (by linarith) (by linarith)
  have hpA : p₀ ∈ A := hz.subset ⟨subset_closure hpD, h.ne_zero_of_mem hpD⟩
  set t := -Real.log (z x).1
  have hxy : Φ t p₀ = x := by
    refine hz.injOn (hz.equivariant _ hpA t).1 hxA ?_
    rw [(hz.equivariant _ hpA t).2, hz.axis]
    exact Prod.ext (by simp [t, Real.exp_log hpos]) (by simp [hz2])
  have hxD : x ∈ Dl := by
    rcases le_or_gt 0 t with ht | ht
    · exact hxy ▸ hF.mem_lobe_of_nonneg h hpD ht
    · have hle : exp t ≤ 1 := exp_le_one_iff.2 ht.le
      have hwle : r / 4 * exp t ≤ r / 4 := mul_le_of_le_one_right (by linarith) hle
      set p : ℝ × ℝ := (-(r / 4 * exp t), 0)
      have hp : Φ (-t) p = p₀ := by
        have e : -(r / 4 * exp t) * exp (-t) = -(r / 4) := by
          rw [neg_mul, mul_assoc, ← exp_add]; simp
        rw [hF.saddle p (-t) (by linarith) ?_ (by simp [p]; linarith)]
        · exact Prod.ext e (by simp [p, p₀])
        · show |-(r / 4 * exp t) * exp (-t)| ≤ r / 2
          rw [e, abs_neg, abs_of_pos (by linarith)]; linarith
      rw [← hxy, ← hp, ← hF.add, add_neg_cancel, hF.zero]
      exact h.axis_mem (by positivity) (by linarith)
  exact (h.lobe_subset hxD).2.ne hPx.symm

/-- The direction towards the saddle, weighted by a function constant on the boundary. -/
lemma exists_radial (h : IsSaddleLobe P Om Dl m r) (hF : IsLobeFlow P Dl m r X Φ ρ) :
    ∃ (G₁ : ℝ × ℝ → ℝ) (δ D : ℝ), 0 < δ ∧ P 0 < P m - δ ∧ P m < D ∧ ContDiffOn ℝ ∞ G₁ A ∧
      (∀ x ∈ closure Dl, P m - δ ≤ P x → x ∈ ball m ρ) ∧
      (∀ v, P v ≤ P m - δ → G₁ v = (D - P v) * cosAngle (z v)) ∧
      (∀ x ∈ closure Dl, x ≠ 0 → fderiv ℝ G₁ x ≠ 0) ∧
      ∀ x ∈ closure Dl, P x = P 0 → x ≠ 0 → ∀ l : ℝ, 0 ≤ l →
        fderiv ℝ G₁ x ≠ -l • fderiv ℝ P x := by
  have hP := h.chart.smooth
  have h0K : (0 : ℝ × ℝ) ∈ closure Dl \ ball m ρ :=
    ⟨h.mem_closure, fun e => h.ne_zero_of_mem (hF.ball_subset (ball_subset_closedBall e)) rfl⟩
  obtain ⟨M₀, hM₀, hM₀max⟩ := (h.compact.diff isOpen_ball).exists_isMaxOn ⟨0, h0K⟩
    hP.continuous.continuousOn
  have hM₀lt : P M₀ < P m := by
    refine (h.le_top hM₀.1).lt_of_ne fun e => hM₀.2 ?_
    have hD := h.mem_of_lt hM₀.1 (e ▸ h.top_lt)
    have hmax : IsMaxOn P (closure Dl) M₀ := fun v hv => (h.le_top hv).trans_eq e.symm
    rcases (h.critical M₀ (h.closure_subset hM₀.1)).1
      (hmax.isLocalMax (mem_of_superset (h.isOpen_lobe.mem_nhds hD) subset_closure)).fderiv_eq_zero
      with e' | e'
    · exact absurd e' (h.ne_zero_of_mem hD)
    · rw [e']; exact mem_ball_self hF.pos
  set δ := (P m - P M₀) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hball : ∀ x ∈ closure Dl, P m - δ ≤ P x → x ∈ ball m ρ := fun x hx hle => by
    by_contra hb
    have : P x ≤ P M₀ := hM₀max ⟨hx, hb⟩
    simp only [δ] at hle; linarith
  have hcδ : P 0 < P m - δ := by
    have : P 0 ≤ P M₀ := hM₀max h0K
    simp only [δ]; linarith
  set κ : ℝ → ℝ := fun p => smoothTransition ((P m - δ / 2 - p) / (δ / 2))
  have hκ1 : ∀ p, p ≤ P m - δ → κ p = 1 := fun p hp =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hκ0 : ∀ p, P m - δ / 2 ≤ p → κ p = 0 := fun p hp =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hκs : ContDiff ℝ ∞ κ :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hκd : ∀ p, HasDerivAt κ (deriv κ p) p := fun p =>
    (hκs.differentiable (by simp) p).hasDerivAt
  have hκneg : ∀ p, deriv κ p ≤ 0 := fun p =>
    Antitone.deriv_nonpos (fun a b hab => smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by linarith)))
  have hκflat : ∀ p, p < P m - δ → deriv κ p = 0 := fun p hp => by
    have e : κ =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_lt_nhds hp] with q hq using hκ1 q hq.le
    rw [e.deriv_eq, deriv_const]
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall m ρ).exists_bound_of_continuousOn
    (f := fun x => len (z x))
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.comp_continuousOn
      (hz.smooth.continuousOn.mono hz.ball_subset))
  set C := max C₀ 1
  have hC : 0 < C := lt_max_of_lt_right one_pos
  set D := P m + C
  set G₁ : ℝ × ℝ → ℝ := fun x =>
    (1 - κ (P x)) * (z x).1 + κ (P x) * ((D - P x) * cosAngle (z x))
  have hnear : G₁ =ᶠ[𝓝 m] fun v => (z v).1 := by
    filter_upwards [hP.continuous.continuousAt.eventually_const_lt
      (show P m - δ / 2 < P m by linarith)] with v hv
    simp [G₁, hκ0 _ hv.le]
  have hd : ∀ x ∈ A, x ≠ m → ∀ v, fderiv ℝ G₁ x v =
      deriv κ (P x) * fderiv ℝ P x v * ((D - P x) * cosAngle (z x) - (z x).1) +
      (1 - κ (P x)) * (fderiv ℝ z x v).1 + κ (P x) * (-(fderiv ℝ P x v) * cosAngle (z x) +
        (D - P x) * ((z x).2 * ((z x).2 * (fderiv ℝ z x v).1 - (z x).1 * (fderiv ℝ z x v).2) /
          len (z x) ^ 3)) := by
    intro x hx hm v
    obtain ⟨u', hu', hu'v⟩ := hasFDerivAt_cosAngle (hz.hasFDerivAt hx) (hz.ne_zero hx hm)
    have hP' := (hP.differentiable (by simp) x).hasFDerivAt
    have hk := (hκd (P x)).comp_hasFDerivAt x hP'
    have hG := ((hk.const_sub 1).mul (hz.hasFDerivAt hx).fst).fun_add
      (hk.mul ((hP'.const_sub D).mul hu'))
    rw [HasFDerivAt.fderiv (f := G₁) hG]
    simp [hu'v]
    ring
  have hdX : ∀ x ∈ A, x ≠ m → fderiv ℝ G₁ x (X x) = cosAngle (z x) *
      (deriv κ (P x) * fderiv ℝ P x (X x) * (D - P x - len (z x)) - (1 - κ (P x)) * len (z x) -
        κ (P x) * fderiv ℝ P x (X x)) := by
    intro x hx hm
    rw [hd x hx hm, hz.fderiv_field x hx]
    have hN := len_pos (hz.ne_zero hx hm)
    have e : (z x).1 = cosAngle (z x) * len (z x) := by simp only [cosAngle]; field_simp
    simp only [Prod.fst_neg, Prod.snd_neg]
    rw [show (z x).2 * ((z x).2 * -(z x).1 - (z x).1 * -(z x).2) / len (z x) ^ 3 = 0 by ring]
    linear_combination (-deriv κ (P x) * fderiv ℝ P x (X x) - (1 - κ (P x))) * e
  refine ⟨G₁, δ, D, hδ, hcδ, by simp only [D]; linarith, fun x hx => ?_, hball,
    fun v hv => by simp [G₁, hκ1 _ hv], fun x hx h0 e => ?_, fun x hx hPx h0 l hl e => ?_⟩
  · have hzs := hz.smooth.contDiffAt (hz.isOpen.mem_nhds hx)
    rcases eq_or_ne x m with rfl | hm
    · exact (hzs.fst.congr_of_eventuallyEq hnear).contDiffWithinAt
    · have hN := len_pos (hz.ne_zero hx hm)
      have hu : ContDiffAt ℝ ∞ (fun v => cosAngle (z v)) x :=
        hzs.fst.div (((hzs.fst.pow 2).add (hzs.snd.pow 2)).sqrt
          fun e => hN.ne' (by simp [len, e])) hN.ne'
      exact (((contDiffAt_const.sub (hκs.comp hP).contDiffAt).mul hzs.fst).add
        ((hκs.comp hP).contDiffAt.mul ((contDiffAt_const.sub hP.contDiffAt).mul hu))).contDiffWithinAt
  · have hxA : x ∈ A := hz.subset ⟨hx, h0⟩
    obtain ⟨v, hv⟩ := hz.surjective_fderiv hxA (1, 0)
    rcases eq_or_ne x m with rfl | hm
    · rw [hnear.fderiv_eq, (hz.hasFDerivAt hxA).fst.fderiv] at e
      simpa [hv] using DFunLike.congr_fun e v
    have hN := len_pos (hz.ne_zero hxA hm)
    have hDP : C ≤ D - P x := by simp only [D]; linarith [h.le_top hx]
    have hk0 : 0 ≤ κ (P x) := smoothTransition.nonneg _
    have hk1 : κ (P x) ≤ 1 := smoothTransition.le_one _
    rcases eq_or_ne (cosAngle (z x)) 0 with hu0 | hu0
    · have hz1 : (z x).1 = 0 := (div_eq_zero_iff.1 hu0).resolve_right hN.ne'
      have hz2 : (z x).2 ≠ 0 := fun e' => hz.ne_zero hxA hm (Prod.ext hz1 e')
      have hq : 0 < (D - P x) * ((z x).2 * (z x).2 / len (z x) ^ 3) :=
        mul_pos (by linarith) (div_pos (mul_self_pos.2 hz2) (pow_pos hN 3))
      have := DFunLike.congr_fun e v
      rw [hd x hxA hm, hv, hu0, hz1] at this
      simp at this
      rcases hk0.eq_or_lt with e' | e'
      · rw [← e'] at this; simp at this
      · nlinarith [mul_pos e' hq]
    · have := DFunLike.congr_fun e (X x)
      rw [hdX x hxA hm] at this
      simp only [zero_apply, mul_eq_zero] at this
      have hdPX := hF.rises x hx h0 hm
      refine absurd (this.resolve_left hu0) (ne_of_lt ?_)
      have h1 : deriv κ (P x) * fderiv ℝ P x (X x) * (D - P x - len (z x)) ≤ 0 := by
        rcases lt_or_ge (P x) (P m - δ) with hlt | hge
        · simp [hκflat _ hlt]
        · refine mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (hκneg _) hdPX.le) ?_
          have := hC₀ x (ball_subset_closedBall (hball x hx hge))
          rw [Real.norm_eq_abs, abs_of_pos hN] at this
          linarith [le_max_left C₀ 1]
      rcases hk0.eq_or_lt with e' | e'
      · rw [← e']; linarith
      · have h2 : 0 < κ (P x) * fderiv ℝ P x (X x) := mul_pos e' hdPX
        have h3 : 0 ≤ (1 - κ (P x)) * len (z x) := mul_nonneg (by linarith) hN.le
        linarith
  · have hxm : x ≠ m := fun e' => h.top_lt.ne (e' ▸ hPx.symm)
    have hxA : x ∈ A := hz.subset ⟨hx, h0⟩
    have hPlt : P x < P m - δ := by linarith
    have hdPX := hF.rises x hx h0 hxm
    have hN := len_pos (hz.ne_zero hxA hxm)
    have h1 := DFunLike.congr_fun e (X x)
    rw [hdX x hxA hxm, hκ1 _ hPlt.le, hκflat _ hPlt, smul_apply, smul_eq_mul] at h1
    have hul : cosAngle (z x) = l := mul_right_cancel₀ hdPX.ne' (by linarith)
    obtain ⟨v, hv⟩ := hz.surjective_fderiv hxA (1, 0)
    have h2 := DFunLike.congr_fun e v
    rw [hd x hxA hxm, hv, hκ1 _ hPlt.le, hκflat _ hPlt, smul_apply, smul_eq_mul, hul] at h2
    have hDP : 0 < D - P x := by simp only [D]; linarith
    have hz2 : (z x).2 = 0 := by
      by_contra hne
      have := mul_pos hDP (div_pos (mul_self_pos.2 hne) (pow_pos hN 3))
      simp at h2
      linarith
    refine hz.snd_ne_zero h hF hx hPx h0 ?_ hz2
    refine lt_of_le_of_ne ?_ fun e' => hz.ne_zero hxA hxm (Prod.ext e'.symm hz2)
    have : 0 ≤ (z x).1 / len (z x) := hl.trans_eq hul.symm
    rwa [le_div_iff₀ hN, zero_mul] at this

end IsLobeCoordinate

/-- The signs of the differential of the first coordinate spread over a lobe near the saddle. -/
lemma IsSaddleChart.slope_signs (h : IsSaddleChart P r) (hxr : ‖x‖ ≤ r) (hx1 : x.1 < 0)
    {g : (ℝ × ℝ) →L[ℝ] ℝ} {b B Q wv w' : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hB : b ≤ B) (hQ : 0 < Q)
    (hwv : 0 < wv) (hw' : x.1 * x.2 ≠ 0 → x.1 * x.2 * w' < 0)
    (hg : ∀ v : ℝ × ℝ, g v = (1 - b) * (-fderiv ℝ P x v * wv + Q * (w' * (x.2 * v.1 + x.1 * v.2))) +
      B * v.1) :
    g (x.1, -x.2) < 0 ∧ (P x = P 0 →
      x.2 * g (fderiv ℝ P x (0, 1), -fderiv ℝ P x (1, 0)) < 0) := by
  have hdPX : 0 < fderiv ℝ P x (x.1, -x.2) :=
    h.rises hxr fun e => by rw [e] at hx1; simp at hx1
  refine ⟨?_, fun hPx => ?_⟩
  · rw [hg]
    simp only
    rw [show x.2 * x.1 + x.1 * -x.2 = 0 by ring]
    rcases hb1.eq_or_lt with e | e
    · rw [e] at hB ⊢
      have : B * x.1 < 0 := mul_neg_of_pos_of_neg (by linarith) hx1
      simpa using this
    · have h1 : 0 < (1 - b) * (fderiv ℝ P x (x.1, -x.2) * wv) :=
        mul_pos (by linarith) (mul_pos hdPX hwv)
      have h2 : B * x.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hx1.le
      linarith
  · have hbd : |x.1| < 8 * |x.2| := by
      by_contra! hle
      have h1 := h.add_sq_le hxr hle
      rw [hPx] at h1
      nlinarith
    have hd2 := h.snd_mul_partial_neg hxr hbd
    have hI0 : x.1 * x.2 ≠ 0 := mul_ne_zero hx1.ne fun e => by
      rw [e] at hbd; simp at hbd; linarith [abs_nonneg x.1]
    rw [hg]
    simp only
    have hT : fderiv ℝ P x (fderiv ℝ P x (0, 1), -fderiv ℝ P x (1, 0)) = 0 := by
      rw [fderiv_apply_eq_partials]; simp; ring
    rw [hT]
    have hX' : fderiv ℝ P x (x.1, -x.2) =
        x.1 * fderiv ℝ P x (1, 0) - x.2 * fderiv ℝ P x (0, 1) := by
      rw [fderiv_apply_eq_partials]; simp; ring
    rw [hX'] at hdPX
    have hbw : 0 < x.2 * w' := by
      have := hw' hI0
      rw [mul_assoc] at this
      exact pos_of_mul_neg_right this hx1.le
    rcases hb1.eq_or_lt with e | e
    · have : B * (x.2 * fderiv ℝ P x (0, 1)) < 0 := mul_neg_of_pos_of_neg (by linarith) hd2
      rw [e]; linarith
    · have h1 : (1 - b) * (Q * ((x.2 * w') *
          (x.2 * fderiv ℝ P x (0, 1) - x.1 * fderiv ℝ P x (1, 0)))) < 0 :=
        mul_neg_of_pos_of_neg (by linarith)
          (mul_neg_of_pos_of_neg hQ (mul_neg_of_pos_of_neg hbw (by linarith)))
      have h2 : B * (x.2 * fderiv ℝ P x (0, 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hd2.le
      linarith

namespace IsSaddleLobe

/-- A function on a neighbourhood of a closed lobe that is the first coordinate near the saddle,
has no critical point on the closed lobe and on its boundary no differential which is a
non-positive multiple of that of `P`. -/
theorem exists_slope (h : IsSaddleLobe P Om Dl m r) :
    ∃ (U : Set (ℝ × ℝ)) (G : ℝ × ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ r₀ < r ∧ IsOpen U ∧
      closure Dl ⊆ U ∧ closedBall 0 r₀ ⊆ U ∧ ContDiffOn ℝ ∞ G U ∧
      (∀ x ∈ closedBall (0 : ℝ × ℝ) r₀, G =ᶠ[𝓝 x] Prod.fst) ∧
      (∀ x ∈ closure Dl, fderiv ℝ G x ≠ 0) ∧
      ∀ x ∈ closure Dl, P x = P 0 → x ≠ 0 → ∀ l : ℝ, 0 ≤ l →
        fderiv ℝ G x ≠ -l • fderiv ℝ P x := by
  obtain ⟨X, Φ, ρ, hF⟩ := h.exists_isLobeFlow
  obtain ⟨A, z, hz⟩ := hF.exists_isLobeCoordinate h
  obtain ⟨η, hη, w, hw, hlocal⟩ := hz.exists_slice h hF
  obtain ⟨G₁, δ, D, hδ, hcδ, hDm, hG₁s, hball, hG₁eq, hG₁ne, hG₁anti⟩ := hz.exists_radial h hF
  have hP := h.chart.smooth
  have hr := h.chart.pos
  set C₂ := D - P 0 + r
  obtain ⟨r₄, hr₄, hr₄a, hr₄η⟩ : ∃ r₄ > 0, r₄ ≤ r / 32 ∧ 4 * r₄ ^ 2 < η := by
    refine ⟨min (r / 32) (√η / 4), by positivity, min_le_left _ _, ?_⟩
    have := pow_le_pow_left₀ (by positivity) (min_le_right (r / 32) (√η / 4)) 2
    rw [div_pow, Real.sq_sqrt hη.le] at this
    linarith
  set χ : ℝ × ℝ → ℝ := fun x => cut (x.1 / r₄) * cut (x.2 / (4 * r₄))
  set G : ℝ × ℝ → ℝ := fun x => (1 - χ x) * (G₁ x - C₂) + χ x * x.1
  have hχ : ContDiff ℝ ∞ χ :=
    (contDiff_cut.comp (contDiff_fst.div_const _)).mul (contDiff_cut.comp (contDiff_snd.div_const _))
  set W : Set (ℝ × ℝ) := ball 0 (r₄ / 2)
  have hWG : ∀ x ∈ W, G =ᶠ[𝓝 x] Prod.fst := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with v hv
    rw [mem_ball, dist_zero_right] at hv
    have h1 : |v.1| < r₄ / 2 := (norm_fst_le v).trans_lt hv
    have h2 : |v.2| < r₄ / 2 := (norm_snd_le v).trans_lt hv
    have hv1 : χ v = 1 := by
      simp only [χ]
      rw [cut_eq_one, cut_eq_one, one_mul] <;>
        rw [div_pow, div_le_iff₀ (by positivity), ← sq_abs] <;>
        nlinarith [abs_nonneg v.1, abs_nonneg v.2]
    simp [G, hv1]
  -- off the box the function is `G₁ - C₂`
  have hoff : ∀ x : ℝ × ℝ, 3 / 4 * r₄ ≤ |x.1| ∨ 3 * r₄ ≤ |x.2| →
      G =ᶠ[𝓝 x] fun v => G₁ v - C₂ := by
    intro x hx
    have : ∀ᶠ v in 𝓝 x, 18 / 25 * r₄ < |v.1| ∨ 72 / 25 * r₄ < |v.2| := by
      rcases hx with hx | hx
      · exact (continuous_fst.abs.continuousAt.eventually_const_lt
          (show 18 / 25 * r₄ < |x.1| by linarith)).mono fun _ => Or.inl
      · exact (continuous_snd.abs.continuousAt.eventually_const_lt
          (show 72 / 25 * r₄ < |x.2| by linarith)).mono fun _ => Or.inr
    filter_upwards [this] with v hv
    have hχ0 : χ v = 0 := by
      simp only [χ]
      rcases hv with hv | hv
      · rw [cut_eq_zero (t := v.1 / r₄) ?_, zero_mul]
        rw [div_pow, le_div_iff₀ (by positivity), ← sq_abs v.1]
        nlinarith
      · rw [cut_eq_zero (t := v.2 / (4 * r₄)) ?_, mul_zero]
        rw [div_pow, le_div_iff₀ (by positivity), ← sq_abs v.2]
        nlinarith
    simp [G, hχ0]
  have hbox : ∀ x ∈ closure Dl, x ≠ 0 → |x.1| < 3 / 4 * r₄ → |x.2| < 3 * r₄ →
      fderiv ℝ G x (x.1, -x.2) < 0 ∧ (P x = P 0 →
        x.2 * fderiv ℝ G x (fderiv ℝ P x (0, 1), -fderiv ℝ P x (1, 0)) < 0) := by
    intro x hx h0 hx1 hx2
    have hxn : ‖x‖ < r / 4 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt (by linarith) (by linarith)
    obtain ⟨hneg, hcone⟩ := h.fst_neg hx (by linarith) h0
    have hxP : P x < P m - δ := by
      by_contra! hlt
      have h5 := hF.field_top x (ball_subset_closedBall (hball x hx hlt))
      rw [hF.field_saddle x (by linarith)] at h5
      have h6 := congrArg Prod.fst h5
      have h7 := congrArg Prod.snd h5
      simp at h6 h7
      have e : m = (2 * x.1, 0) := Prod.ext (by simp; linarith) (by simp; linarith)
      have h1 := h.lt_norm_top
      rw [e, Prod.norm_def] at h1
      simp [abs_of_neg hneg] at h1
      rcases h1 with h1 | h1 <;> linarith [(abs_lt.1 hx1).1]
    have hI : |x.1 * x.2| < η := by
      rw [abs_mul]
      nlinarith [abs_nonneg x.1, abs_nonneg x.2]
    have hw₀' : -(r / 4) < x.1 := by linarith [(abs_lt.1 hx1).1]
    obtain ⟨hwpos, hwle, w', hw', hwsgn⟩ := hw _ hI
    have hb1 : |x.2 / (4 * r₄)| < 1 / 2 := by
      rw [abs_div, abs_of_pos (show 0 < 4 * r₄ by positivity), div_lt_iff₀ (by positivity)]
      linarith
    -- the local form
    set β : ℝ → ℝ := fun a => cut (a / r₄)
    set Gl : ℝ × ℝ → ℝ := fun v =>
      (1 - β v.1) * ((D - P v) * w (v.1 * v.2) - C₂) + β v.1 * v.1
    have hev : G =ᶠ[𝓝 x] Gl := by
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt hw₀',
        continuous_fst.continuousAt.eventually_lt_const hneg,
        continuous_snd.abs.continuousAt.eventually_lt_const (show |x.2| < r / 2 by linarith),
        (continuous_fst.mul continuous_snd).abs.continuousAt.eventually_lt_const hI,
        hP.continuous.continuousAt.eventually_lt_const hxP,
        ((continuous_snd.div_const (4 * r₄)).abs.continuousAt).eventually_lt_const hb1]
        with v a1 a2 a3 a4 a5 a6
      obtain ⟨-, huv⟩ := hlocal v a1 a2 a3.le a4
      have hc : cut (v.2 / (4 * r₄)) = 1 :=
        cut_eq_one (by rw [← sq_abs]; nlinarith [abs_nonneg (v.2 / (4 * r₄))])
      simp only [G, Gl, χ, β, hG₁eq v a5.le, huv, hc, mul_one]
    have hβd : HasDerivAt β (deriv cut (x.1 / r₄) / r₄) x.1 := by
      have h1 := (contDiff_cut.differentiable (by simp) (x.1 / r₄)).hasDerivAt.comp x.1
        ((hasDerivAt_id x.1).div_const r₄)
      exact h1.congr_deriv (by ring)
    have hf : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
      hasFDerivAt_fst
    have hs : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      hasFDerivAt_snd
    have hGl := (((hβd.comp_hasFDerivAt x hf).const_sub 1).mul
      (((((hP.differentiable (by simp) x).hasFDerivAt.const_sub D).mul
        (hw'.comp_hasFDerivAt x (hf.mul hs)))).sub_const C₂)).fun_add
      ((hβd.comp_hasFDerivAt x hf).mul hf)
    have hDP : 0 < D - P x := by linarith
    have hGpos : 0 < x.1 + C₂ - (D - P x) * w (x.1 * x.2) := by
      have := mul_le_of_le_one_right hDP.le hwle
      have := (abs_lt.1 hx1).1
      have := h.le_of_mem_closure hx
      simp only [C₂]; linarith
    refine h.chart.slope_signs (b := β x.1)
      (B := β x.1 + deriv cut (x.1 / r₄) / r₄ * (x.1 + C₂ - (D - P x) * w (x.1 * x.2)))
      (by linarith) hneg (smoothTransition.nonneg _) (smoothTransition.le_one _)
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg
        (deriv_cut_nonneg (div_nonpos_of_nonpos_of_nonneg hneg.le hr₄.le)) hr₄.le) hGpos.le))
      hDP hwpos hwsgn fun v => ?_
    rw [hev.fderiv_eq, HasFDerivAt.fderiv (f := Gl) hGl]
    simp
    ring
  refine ⟨A ∪ W, G, r₄ / 4, by positivity, by linarith, hz.isOpen.union isOpen_ball,
    fun x hx => ?_, (closedBall_subset_ball (by linarith)).trans subset_union_right, ?_,
    fun x hx => hWG x (closedBall_subset_ball (by linarith) hx), fun x hx e => ?_,
    fun x hx hPx h0 l hl e => ?_⟩
  · rcases eq_or_ne x 0 with rfl | h0
    · exact Or.inr (mem_ball_self (by positivity))
    · exact Or.inl (hz.subset ⟨hx, h0⟩)
  · intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hW : x ∈ W
    · exact contDiffAt_fst.congr_of_eventuallyEq (hWG x hW)
    · exact ((contDiffAt_const.sub hχ.contDiffAt).mul
        ((hG₁s.contDiffAt (hz.isOpen.mem_nhds (hx.resolve_right hW))).sub contDiffAt_const)).add
        (hχ.contDiffAt.mul contDiffAt_fst)
  · rcases eq_or_ne x 0 with rfl | h0
    · have := (hWG 0 (mem_ball_self (by positivity))).fderiv_eq (𝕜 := ℝ)
      rw [e, fderiv_fst] at this
      simpa using DFunLike.congr_fun this (1, 0)
    by_cases hbx : |x.1| < 3 / 4 * r₄ ∧ |x.2| < 3 * r₄
    · have := (hbox x hx h0 hbx.1 hbx.2).1
      rw [e] at this
      simp at this
    rw [(hoff x (by simpa only [not_and_or, not_lt] using hbx)).fderiv_eq, fderiv_sub_const] at e
    exact hG₁ne x hx h0 e
  · by_cases hbx : |x.1| < 3 / 4 * r₄ ∧ |x.2| < 3 * r₄
    · have := (hbox x hx h0 hbx.1 hbx.2).2 hPx
      rw [e, smul_apply, fderiv_apply_eq_partials] at this
      simp at this
      linarith
    rw [(hoff x (by simpa only [not_and_or, not_lt] using hbx)).fderiv_eq, fderiv_sub_const] at e
    exact hG₁anti x hx hPx h0 l hl e

end IsSaddleLobe

end Canon.BridgeSphere
