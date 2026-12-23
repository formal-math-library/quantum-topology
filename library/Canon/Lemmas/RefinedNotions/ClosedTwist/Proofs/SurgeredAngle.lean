/-
Surgery on a curve in a fibre of a fibration over the circle, framed by the fibre.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SurfaceBand
import Canon.Lemmas.Knot.RadialShrink
import Canon.Lemmas.Knot.TubeProduct
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.FibreType
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.TwistedBook
import Canon.Lemmas.Surface.ClosedType

/-!
# Surgery on a curve in a fibre

Let a submersion to the circle have the height of a saddle in a tube of a curve that lies in a fibre
and does not separate it.  Surgery on the curve framed by the fibre gives a manifold with a map to
the circle in the same class off the curve.  One of its fibres is the old one cut along the curve,
with two discs put in, so it has genus one less.

## Main results

* `RefinedNotions.ClosedTwist.exists_angle`: the map.
* `RefinedNotions.ClosedTwist.isOfType_surgered`: its fibre.
* `RefinedNotions.ClosedTwist.exists_surgeredAngle`: both, for the surgery in two steps.
-/

open Set Function Topology Metric FloerAnalysis HeegaardFloer Knot Knot.Tube
open FurtherProofs.ContactClass (backTurn skipTube isOfType_fibre_of_mul_exp)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- The radius of the composite of the two radial maps. -/
def capRadius (w : ℂ) : ℝ := 2 * ‖w‖ / √(1 + 5 * ‖w‖ ^ 2)

/-- The real part of the composite of the two radial maps. -/
theorem re_radialShrink (w : ℂ) :
    (radialShrink 1 (2 * radialShrink 1 w)).re = 2 * w.re / √(1 + 5 * ‖w‖ ^ 2) := by
  have hn := Complex.normSq_nonneg w
  have h1 : 0 < 1 + Complex.normSq w := by linarith
  have e : 1 + 1 * Complex.normSq (2 * radialShrink 1 w) =
      (1 + 5 * ‖w‖ ^ 2) / (1 + Complex.normSq w) := by
    rw [Complex.normSq_mul, normSq_radialShrink zero_le_one, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_ofNat, one_mul]
    field_simp
    ring
  rw [radialShrink, e, Real.sqrt_div (by positivity), radialShrink, one_mul]
  have h2 : √(1 + Complex.normSq w) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have h3 : √(1 + 5 * ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  field_simp

/-- A positive smooth function of the plane that is the radius away from the centre. -/
theorem exists_capProfile : ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧ (∀ w, 0 < G w) ∧ (∀ w, G w ≤ 2) ∧
    ∀ w, 1 ≤ ‖w‖ → G w = capRadius w := by
  let η : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hn : ∀ w : ℂ, 0 < ‖w‖ ^ 2 + η w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [η.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
      positivity
    · have := norm_pos_iff.2 hw
      have := η.nonneg' w
      positivity
  have hd : ∀ w : ℂ, 0 < 1 + 5 * ‖w‖ ^ 2 := fun w => by positivity
  have hs : ContDiff ℝ ∞ fun w : ℂ => ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  refine ⟨fun w => 2 * √(‖w‖ ^ 2 + η w) / √(1 + 5 * ‖w‖ ^ 2), ?_, fun w => ?_, fun w => ?_,
    fun w hw => ?_⟩
  · exact (contDiff_const.mul ((hs.add η.contDiff).sqrt fun w => (hn w).ne')).div
      ((contDiff_const.add (contDiff_const.mul hs)).sqrt fun w => (hd w).ne')
      fun w => (Real.sqrt_pos.2 (hd w)).ne'
  · have := Real.sqrt_pos.2 (hn w)
    have := Real.sqrt_pos.2 (hd w)
    positivity
  · rw [div_le_iff₀ (Real.sqrt_pos.2 (hd w))]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    have := η.le_one (x := w)
    nlinarith [sq_nonneg ‖w‖]
  · have h0 : η w = 0 := η.zero_of_le_dist (by rwa [dist_zero_right])
    simp only [h0, add_zero, Real.sqrt_sq (norm_nonneg w), capRadius]

/-- Small angles are determined by the point on the circle. -/
theorem eq_zero_of_exp_eq_one {x : ℝ} (hx : |x| ≤ 2) (h : Complex.exp (x * Complex.I) = 1) :
    x = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h1 : x = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hn : n = 0 := by
    have h2 := abs_le.1 hx
    have hπ := Real.pi_gt_three
    have : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := ⟨by nlinarith, by nlinarith⟩
    have h3 : -1 < n := by exact_mod_cast this.1
    have h4 : n < 1 := by exact_mod_cast this.2
    omega
  rw [h1, hn, Int.cast_zero, zero_mul]

/-- Heights of the saddle are small. -/
theorem abs_mul_cos_le {a : ℝ} (ha : 0 ≤ a) (h2 : a ≤ 2) (t : ℝ) : |a * Real.cos t| ≤ 2 := by
  rw [abs_mul, abs_of_nonneg ha]
  nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]

/-- **A function on a tube** that vanishes far out, as a function on the manifold. -/
theorem exists_extension {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {L : Link (𝓡 3) M 1} (T : Tube L) {G : ℝ × ℂ → ℝ}
    (hG : ∀ t w, G (t + 2 * Real.pi, w) = G (t, w)) (hc : Continuous G)
    (h0 : ∀ p, 1 ≤ ‖p.2‖ → G p = 0) :
    ∃ κ : M → ℝ, Continuous κ ∧ (∀ p, κ (T 0 p) = G p) ∧ ∀ y ∉ T.closedTube, κ y = 0 := by
  classical
  let κ : M → ℝ := fun y => if y ∈ T.closedTube then T.dualDescend G y else 0
  have hT : ∀ p, κ (T 0 p) = G p := fun p => by
    by_cases h : T 0 p ∈ T.closedTube
    · exact (if_pos h).trans (T.dualDescend_apply hG p)
    · refine (if_neg h).trans (h0 p ?_).symm
      by_contra hp
      exact h (T.mem_closedTube_iff_one.2 ⟨p, (not_le.1 hp).le, rfl⟩)
  have h0 : ∀ y ∉ T.closedTube, κ y = 0 := fun y hy => if_neg hy
  refine ⟨κ, continuous_iff_continuousAt.2 fun y => ?_, hT, h0⟩
  by_cases hy : y ∈ T.closedTube
  · obtain ⟨p, -, rfl⟩ := T.mem_closedTube_iff_one.1 hy
    have h := T.isLocalDiffeomorphAt_self 0 p
    refine ContinuousAt.congr (f := G ∘ h.localInverse)
      (hc.continuousAt.comp h.localInverse_contMDiffAt.continuousAt) ?_
    filter_upwards [h.localInverse_eventuallyEq_right] with y hy
    rw [comp_apply, ← hT]
    exact congrArg κ hy
  · refine ContinuousAt.congr continuousAt_const (f := fun _ => 0) ?_
    filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact (h0 z hz).symm

section Surgery

variable {Y R : BasedThreeManifold} {C : Link (𝓡 3) Y.carrier 1} {P : Tube C} (D : DualTube Y R P)
  {f : Y.carrier → ℂ}

/-- A turned smooth map is smooth. -/
theorem contMDiff_mul_left (c : ℂ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => c * f x :=
  ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z => c * z).contMDiff).comp hf

/-- A turned submersion is one. -/
theorem mfderiv_mul_left_ne_zero {c : ℂ} (hc : c ≠ 0) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f)
    {x : Y.carrier} (h : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => c * f x) x ≠ 0 := fun h0 => h <| by
  have e : f = (fun z => c⁻¹ * z) ∘ fun x => c * f x := funext fun x =>
    (inv_mul_cancel_left₀ hc _).symm
  have hm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z => c⁻¹ * z :=
    (contDiff_const.mul contDiff_id).contMDiff
  have h2 := mfderiv_comp x (hm.mdifferentiableAt (by simp))
    ((contMDiff_mul_left c hf).mdifferentiableAt (by simp))
  rw [← e, h0] at h2
  exact h2.trans (ContinuousLinearMap.comp_zero _)

variable (hP : ∀ t w, f (P 0 (t, w)) = Complex.I *
    Complex.exp (Complex.I * (radialShrink 1 (2 * radialShrink 1 w)).re))

include hP in
/-- The angle of the base in the tube of the new core. -/
theorem apply_toBase_tube (p : ℝ × ℂ) : f (D.toBase (D.tube 0 p)) =
    Complex.I * Complex.exp (↑(capRadius p.2 * Real.cos p.1) * Complex.I) := by
  obtain ⟨t, w⟩ := p
  by_cases hw : w = 0
  · subst hw
    obtain ⟨s, hs⟩ := (D.toBase_mem_core_iff _).2
      (D.tube.apply_mem_range_core_iff (p := (t, 0)).2 rfl)
    rw [← hs, ← P.core 0 s, hP, re_radialShrink]
    simp [capRadius]
  · obtain ⟨z, rfl⟩ : ∃ z, Complex.exp z = w := ⟨_, Complex.exp_log hw⟩
    have h := D.toBase_dualPolarMap (t, z)
    rw [dualTurn_apply, dualPolarMap, dualPolarMap] at h
    rw [h, hP, re_radialShrink, capRadius, Complex.norm_exp, Complex.norm_exp, Complex.exp_re]
    congr 2
    rw [mul_comm, Real.cos_neg]
    congr 2
    ring

include hP in
/-- **The angle on the surgered manifold**, near the new core with the height of a saddle. -/
theorem exists_angle (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f)
    (hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x ≠ 0) : ∃ (G : ℂ → ℝ) (κ : R.carrier → ℝ),
    (∀ w, 0 < G w) ∧ (∀ w, G w ≤ 2) ∧ Continuous κ ∧ (∀ y ∉ D.tube.openTube, κ y = 0) ∧
    ∃ θ : R.carrier → ℂ, (∀ y, θ y = -Complex.I * f (D.toBase y) * Complex.exp (κ y * Complex.I)) ∧
      (∀ p, θ (D.tube 0 p) = Complex.exp (↑(G p.2 * Real.cos p.1) * Complex.I)) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ ∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0 := by
  obtain ⟨G, hG, hG0, hG2, hGe⟩ := exists_capProfile
  have hr : Continuous capRadius := (continuous_const.mul continuous_norm).div
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
    fun w => (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨κ, hκ, hκT, hκ0⟩ := exists_extension D.tube
    (G := fun p => (G p.2 - capRadius p.2) * Real.cos p.1) (fun t w => by simp)
    (((hG.continuous.comp continuous_snd).sub (hr.comp continuous_snd)).mul
      (Real.continuous_cos.comp continuous_fst)) fun p hp => by simp [hGe _ hp]
  have hθ : ∀ p, -Complex.I * f (D.toBase (D.tube 0 p)) * Complex.exp (κ (D.tube 0 p) * Complex.I) =
      Complex.exp (↑(G p.2 * Real.cos p.1) * Complex.I) := fun p => by
    rw [apply_toBase_tube D hP, hκT, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hoff : ∀ y ∉ range (D.tube 0), y ∉ range (D.knot 0) ∧
      (fun y => -Complex.I * f (D.toBase y) * Complex.exp (κ y * Complex.I)) =ᶠ[𝓝 y]
        fun y => -Complex.I * f (D.toBase y) := fun y hy => by
    refine ⟨fun ⟨t, ht⟩ => hy ⟨(t, 0), (D.tube.core 0 t).trans ht⟩, ?_⟩
    have hy' : y ∉ D.tube.closedTube := fun h => by
      obtain ⟨p, -, hp⟩ := D.tube.mem_closedTube_iff_one.1 h
      exact hy ⟨p, hp⟩
    filter_upwards [D.tube.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hy'] with z hz
    simp [hκ0 z hz]
  have hm := contMDiff_mul_left (-Complex.I) hf
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
      fun y => -Complex.I * f (D.toBase y) * Complex.exp (κ y * Complex.I) := fun y => by
    by_cases hy : y ∈ range (D.tube 0)
    · obtain ⟨p, rfl⟩ := hy
      refine Manifold.contMDiffAt_of_comp_eventuallyEq
        (f' := fun q : ℝ × ℂ => Complex.exp (↑(G q.2 * Real.cos q.1) * Complex.I)) (by simp)
        (D.tube.contMDiff_self 0 _) (D.tube.mfderiv_self_bijective 0 _) ?_
        (Filter.Eventually.of_forall hθ)
      exact (((Complex.ofRealCLM.contDiff.comp ((hG.comp contDiff_snd).mul
        (Real.contDiff_cos.comp contDiff_fst))).mul contDiff_const).cexp).contMDiff.contMDiffAt
    · obtain ⟨hk, he⟩ := hoff y hy
      exact ((hm _).comp y (D.contMDiffAt_toBase y hk)).congr_of_eventuallyEq he
  refine ⟨G, κ, hG0, hG2, hκ, fun y hy => ?_, _, fun _ => rfl, hθ, hsm, fun y hy h0 => ?_⟩
  · by_cases h : y ∈ range (D.tube 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := h
      have hw : 1 ≤ ‖w‖ := by rwa [D.tube.apply_mem_openTube_iff, not_lt] at hy
      rw [hκT, hGe w hw, sub_self, zero_mul]
    · refine hκ0 y fun hy' => h ?_
      obtain ⟨p, -, hp⟩ := D.tube.mem_closedTube_iff_one.1 hy'
      exact ⟨p, hp⟩
  by_cases hy' : y ∈ range (D.tube 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hy'
    have hc : Real.cos t = 0 := by
      exact (mul_eq_zero.1 (eq_zero_of_exp_eq_one (abs_mul_cos_le (hG0 w).le (hG2 w) t)
        ((hθ (t, w)).symm.trans hy))).resolve_left (hG0 w).ne'
    have hs : Real.sin t ≠ 0 := fun h => by
      have := Real.sin_sq_add_cos_sq t
      simp [h, hc] at this
    have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => D.tube 0 (s, w) :=
      (D.tube.contMDiff_self 0).comp (contDiff_id.prodMk contDiff_const).contMDiff
    have h := mfderiv_comp_apply t ((hsm _).mdifferentiableAt (by simp))
      ((hcurve t).mdifferentiableAt (by simp)) (1 : ℝ)
    have he : (fun y => -Complex.I * f (D.toBase y) * Complex.exp (κ y * Complex.I)) ∘
        (fun s : ℝ => D.tube 0 (s, w)) =
          fun s : ℝ => Complex.exp (↑(G w * Real.cos s) * Complex.I) := funext fun s => hθ (s, w)
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (↑(G w * Real.cos s) * Complex.I))
        (Complex.exp (↑(G w * Real.cos t) * Complex.I) * (↑(G w * -Real.sin t) * Complex.I)) t :=
      ((((Real.hasDerivAt_cos t).const_mul (G w)).ofReal_comp).mul_const Complex.I).cexp
    rw [he, mfderiv_eq_fderiv, h0] at h
    refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ?_ Complex.I_ne_zero)
      (hd.deriv.symm.trans h)
    exact Complex.ofReal_ne_zero.2 (mul_ne_zero (hG0 w).ne' (neg_ne_zero.2 hs))
  · obtain ⟨hk, he⟩ := hoff y hy'
    have hl := D.isLocalDiffeomorphAt_toBase hk
    have h2 := (mfderiv_comp y (hm.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))).symm.trans (he.mfderiv_eq.symm.trans h0)
    refine mfderiv_mul_left_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hf (hreg (D.toBase y)) ?_
    ext v
    obtain ⟨u, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact congrArg (fun A => A u) h2

include hP in
/-- The fibre in the tube. -/
theorem apply_eq_I_iff (t : ℝ) (w : ℂ) : f (P 0 (t, w)) = Complex.I ↔ w.re = 0 := by
  have hs : 0 < √(1 + 5 * ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [hP, re_radialShrink, mul_eq_left₀ Complex.I_ne_zero, mul_comm Complex.I]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h0 := eq_zero_of_exp_eq_one (x := 2 * w.re / √(1 + 5 * ‖w‖ ^ 2)) ?_ h
  · rw [div_eq_zero_iff] at h0
    exact (mul_eq_zero.1 (h0.resolve_right hs.ne')).resolve_left two_ne_zero
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans ?_) zero_le_two
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])

include hP in
/-- **The band** in the fibre about the curve. -/
theorem exists_band : ∃ β : Circle × ℝ → ↥{x | f x = Complex.I}, IsOpenEmbedding β ∧
    ∀ t s, (β (Circle.exp t, s) : Y.carrier) = P 0 (t, s * Complex.I) := by
  let e := AddCircle.homeomorphCircle'
  let b : Circle × ℝ → Y.carrier := fun p => P.circleMap 0 (e.symm p.1, p.2 * Complex.I)
  have hb : ∀ t s, b (Circle.exp t, s) = P 0 (t, s * Complex.I) := fun t s => by
    show P.circleMap 0 (e.symm (e t), _) = _
    rw [e.symm_apply_apply, P.circleMap_coe]
  have hbS : ∀ p, b p ∈ {x | f x = Complex.I} := by
    rintro ⟨u, s⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [hb]
    exact (apply_eq_I_iff hP _ _).2 (by simp)
  have hi : IsEmbedding fun s : ℝ => (s * Complex.I : ℂ) :=
    LeftInverse.isEmbedding (f := Complex.im) (fun s => by simp) Complex.continuous_im
      (by fun_prop)
  refine ⟨fun p => ⟨b p, hbS p⟩, ⟨(IsEmbedding.comp (P.isOpenEmbedding_circleMap 0).isEmbedding
    (e.symm.isEmbedding.prodMap hi)).codRestrict _ hbS, ?_⟩, hb⟩
  have hr : range (fun p => (⟨b p, hbS p⟩ : ↥{x | f x = Complex.I})) =
      Subtype.val ⁻¹' range (P 0) := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨u, s⟩, h⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact ⟨_, (hb t s).symm.trans (congrArg Subtype.val h)⟩
    · rintro ⟨⟨t, w⟩, rfl⟩
      have hw := (apply_eq_I_iff hP t w).1 hx
      refine ⟨(Circle.exp t, w.im), Subtype.ext ((hb _ _).trans ?_)⟩
      congr 2
      apply Complex.ext <;> simp [hw]
  rw [hr]
  exact (P.isOpenMap 0).isOpen_range.preimage continuous_subtype_val

/-- Points of the base in the open solid torus. -/
theorem toBase_mem_openTube_iff (y : R.carrier) :
    D.toBase y ∈ P.openTube ↔ y ∈ D.tube.openTube := by
  have h : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      {L : Link (𝓡 3) M 1} (T : Tube L) (z : M),
      z ∈ T.openTube ↔ ∃ r < 1, ∃ p, ‖p.2‖ = r ∧ T 0 p = z := fun T z => by
    constructor
    · intro h
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, mem_ball_zero_iff.1 hp.2, p, rfl, by rw [Subsingleton.elim i 0]⟩
    · rintro ⟨r, hr, ⟨t, w⟩, rfl, rfl⟩
      exact T.apply_mem_openTube_iff.2 hr
  rw [h, h]
  exact exists_congr fun r => and_congr_right fun _ => (D.exists_norm_eq_iff y r).symm

include hP in
/-- **The fibre of the surgered manifold.**  The fibre is cut along the curve, and two discs are put
in: the genus drops by one. -/
theorem isOfType_surgered {g : ℕ} (hS : Surface.IsOfType ↥{x | f x = Complex.I} (g + 1) 0 0)
    (hC : IsConnected ({x | f x = Complex.I} \ range (C 0))) {θ : R.carrier → ℂ} {G : ℂ → ℝ}
    (hG0 : ∀ w, 0 < G w) (hG2 : ∀ w, G w ≤ 2)
    (hθ : ∀ p, θ (D.tube 0 p) = Complex.exp (↑(G p.2 * Real.cos p.1) * Complex.I))
    (hoff : ∀ y ∉ D.tube.openTube, θ y = 1 ↔ f (D.toBase y) = Complex.I) :
    Surface.IsOfType ↥{y | θ y = 1} g 0 0 := by
  set S := {x | f x = Complex.I}
  obtain ⟨β, hβ, hβP⟩ : ∃ β : Circle × ℝ → ↥S, IsOpenEmbedding β ∧
    ∀ t s, (β (Circle.exp t, s) : Y.carrier) = P 0 (t, s * Complex.I) := exists_band hP
  have hpoint : ∀ x : S, (x : Y.carrier) ∈ range (P 0) → ∃ t s, β (Circle.exp t, s) = x ∧
      P 0 (t, s * Complex.I) = x := by
    rintro ⟨x, hx⟩ ⟨⟨t, w⟩, rfl⟩
    have hw := (apply_eq_I_iff hP t w).1 hx
    have e : P 0 (t, w.im * Complex.I) = P 0 (t, w) := by
      congr 2
      apply Complex.ext <;> simp [hw]
    exact ⟨t, w.im, Subtype.ext ((hβP _ _).trans e), e⟩
  have hT : ∀ x : S, x ∈ β '' (univ ×ˢ Ioo (-1 : ℝ) 1) ↔ (x : Y.carrier) ∈ P.openTube := by
    intro x
    constructor
    · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      rw [hβP, P.apply_mem_openTube_iff]
      simpa [abs_lt] using hs
    · intro h
      obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 h
      obtain rfl := Subsingleton.elim i 0
      obtain ⟨t, s, hx, hx'⟩ := hpoint x ⟨p, hpx⟩
      refine ⟨_, ⟨mem_univ _, ?_⟩, hx⟩
      rw [← hx', P.apply_mem_openTube_iff] at h
      simpa [abs_lt] using h
  have hcore : IsConnected (range fun u : Circle => β (u, 0))ᶜ := by
    have himg : (Subtype.val : S → Y.carrier) '' (range fun u : Circle => β (u, 0))ᶜ =
        S \ range (C 0) := by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, ← range_comp]
      congr 1
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨t, rfl⟩ := Circle.exp_surjective u
        exact ⟨t, by simp [hβP, P.core]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨Circle.exp t, by simp [hβP, P.core]⟩
    refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hC.isPreconnected)⟩
    obtain ⟨y, hy, -⟩ := himg.ge hC.nonempty.some_mem
    exact ⟨y, hy⟩
  obtain ⟨k, hk, hQ⟩ := FloerTheory.BorderedUniqueness.isOfType_compl_band hS hβ hcore
  obtain rfl : k = g := by omega
  -- the fibre off the open solid torus
  set Q₀ := (β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ with hQ₀
  have := hQ.compactSpace
  let j : ↥Q₀ → R.carrier := fun x => D.toBase.symm x
  have hj : ∀ x, j x ∉ D.tube.openTube := fun x h => x.2 ((hT _).2 (by
    rw [← toBase_mem_openTube_iff, D.toBase.apply_symm_apply] at h
    exact h))
  have hjk : ∀ x, j x ∉ range (D.knot 0) := fun x ⟨t, ht⟩ => hj x (by
    rw [← ht, ← D.tube.core 0 t, D.tube.apply_mem_openTube_iff, norm_zero]
    exact one_pos)
  have hjc : Continuous j := continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := D.toBase.symm) (f := fun x : ↥Q₀ => (x.1 : Y.carrier))
      (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt
        (D.isLocalDiffeomorphAt_toBase (hjk x))).continuousAt
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hji : Injective j := fun x y h => Subtype.ext (Subtype.ext (D.toBase.symm.injective h))
  have hjr : ∀ y, y ∈ range j ↔ y ∉ D.tube.openTube ∧ f (D.toBase y) = Complex.I := fun y => by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨hj x, (congrArg f (D.toBase.apply_symm_apply _)).trans x.1.2⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨⟨D.toBase y, hy'⟩, fun h => hy ((toBase_mem_openTube_iff D y).1 ((hT _).1 h))⟩,
        D.toBase.symm_apply_apply y⟩
  let e : ↥Q₀ ≃ₜ ↥(range j) := (hjc.isClosedEmbedding hji).isEmbedding.toHomeomorph
  -- the two discs
  let τ : Fin 2 → ℝ := ![Real.pi / 2, -(Real.pi / 2)]
  have hτ : ∀ i, Real.cos (τ i) = 0 := fun i => by fin_cases i <;> simp [τ]
  let d : Fin 2 → C(closedBall (0 : ℂ) 1, R.carrier) := fun i =>
    ⟨fun z => D.tube 0 (τ i, z), (D.tube.continuous 0).comp (by fun_prop)⟩
  have hd : ∀ i z, d i z ∈ range j ↔ ‖(z : ℂ)‖ = 1 := fun i z => by
    have h := apply_toBase_tube D hP (τ i, (z : ℂ))
    rw [hτ, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
    rw [hjr]
    show D.tube 0 (τ i, z) ∉ _ ∧ _ ↔ _
    rw [D.tube.apply_mem_openTube_iff, not_lt]
    exact ⟨fun h => (mem_closedBall_zero_iff.1 z.2).antisymm h.1, fun h' => ⟨h'.ge, h⟩⟩
  have hcaps := FloerTheory.BorderedUniqueness.isOfType_two_caps (hQ.of_homeomorph e) d ?_ ?_ hd ?_
  · refine hcaps.of_homeomorph (Homeomorph.setCongr ?_)
    ext y
    rw [mem_union, mem_iUnion, hjr, mem_ofPred_eq]
    constructor
    · rintro (⟨hy, hy'⟩ | ⟨i, z, rfl⟩)
      · exact (hoff y hy).2 hy'
      · exact (hθ _).trans (by simp [hτ])
    · intro hy
      by_cases h : y ∈ D.tube.openTube
      · obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 h
        obtain rfl := Subsingleton.elim i 0
        rw [hθ] at hy
        have hc := (mul_eq_zero.1 (eq_zero_of_exp_eq_one (abs_mul_cos_le (hG0 w).le (hG2 w) t)
          hy)).resolve_left (hG0 w).ne'
        obtain ⟨k, rfl⟩ := Real.cos_eq_zero_iff.1 hc
        have hw' : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hw.2
        obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
        · refine .inr ⟨0, ⟨w, hw'⟩, (D.tube.apply_add_int_mul 0 (Real.pi / 2) m w).symm.trans ?_⟩
          congr 2
          push_cast
          ring
        · refine .inr ⟨1, ⟨w, hw'⟩,
            (D.tube.apply_add_int_mul 0 (-(Real.pi / 2)) (m + 1) w).symm.trans ?_⟩
          congr 2
          push_cast
          ring
      · exact .inl ⟨h, (hoff y h).1 hy⟩
  · exact fun i z z' h => Subtype.ext (D.tube.injective (s := τ i) (t := τ i) h).2.1
  · refine fun i i' hi => disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    obtain ⟨-, -, k, hk⟩ := D.tube.injective (s := τ i') (t := τ i) h
    have h2 : (2 * k - 1 : ℝ) * Real.pi = 0 ∨ (2 * k + 1 : ℝ) * Real.pi = 0 := by
      fin_cases i <;> fin_cases i'
      · exact (hi rfl).elim
      · right
        simp [τ] at hk
        linarith
      · left
        simp [τ] at hk
        linarith
      · exact (hi rfl).elim
    rcases h2 with h2 | h2 <;>
    · have h3 := (mul_eq_zero.1 h2).resolve_right Real.pi_ne_zero
      norm_cast at h3
      omega
  · intro i z h
    obtain ⟨x, hx⟩ := id h
    have hz := (hd i z).1 h
    rw [← show e x = ⟨d i z, h⟩ from Subtype.ext hx, Surface.isPlanarAt_homeomorph_iff]
    refine Surface.not_isPlanarAt_of_mem_closure_compl x.2 
      (Surface.IsOfType.isPlanarAt_of_closed hS _) ?_
    obtain ⟨p, hp, hpx⟩ := (D.exists_norm_eq_iff (d i z) 1).1 ⟨(τ i, z), hz, rfl⟩
    rw [← hx, D.toBase.apply_symm_apply] at hpx
    obtain ⟨t, s, hxs, hs⟩ := hpoint x.1 ⟨p, hpx⟩
    obtain ⟨-, hs, -⟩ := P.injective (s := p.1) (t := t) (hpx.trans hs.symm)
    rw [hs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hp
    rw [show Q₀ᶜ = β '' (univ ×ˢ Ioo (-1 : ℝ) 1) from compl_compl _, ← hxs]
    refine image_closure_subset_closure_image hβ.continuous ⟨_, ?_, rfl⟩
    rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
    exact ⟨mem_univ _, abs_le.1 hp.le⟩

end Surgery

/-- A quarter turn. -/
theorem exp_sub_pi_div_two (x : ℝ) : Complex.exp (↑(x - Real.pi / 2) * Complex.I) =
    -Complex.I * Complex.exp (x * Complex.I) := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I, mul_comm]

/-- **Surgery on a curve in a fibre**, framed by the fibre. -/
theorem exists_surgeredAngle {Y Z R : BasedThreeManifold} {C : Link (𝓡 3) Y.carrier 1}
    {P : Tube C} (E : DualTube Y Z (backTurn P)) (D : DualTube Z R E.tube) {f : Y.carrier → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1)
    (hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x ≠ 0)
    (hP : ∀ t w, f (P 0 (t, w)) = Complex.I *
      Complex.exp (Complex.I * (radialShrink 1 (2 * radialShrink 1 w)).re))
    {g : ℕ} (hg : Surface.IsOfType ↥{x | f x = 1} (g + 1) 0 0)
    (hC : IsConnected ({x | f x = Complex.I} \ range (C 0))) :
    ∃ (θ : R.carrier → ℂ) (v : R.carrier → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧
      (∀ y, ‖θ y‖ = 1) ∧ (∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0) ∧
      Surface.IsOfType ↥{y | θ y = 1} g 0 0 ∧ ContinuousOn v (range (D.knot 0))ᶜ ∧
      ∀ y ∉ range (D.knot 0),
        θ y = f (E.toBase (D.toBase y)) * Complex.exp (v y * Complex.I) := by
  obtain ⟨G, κ, hG0, hG2, hκ, hκ0, θ, hθ, hθT, hsm, hr⟩ := exists_angle (skipTube E D) hP hf hreg
  have hI : ∀ z : ℂ, -Complex.I * z = 1 ↔ z = Complex.I := fun z => by
    constructor
    · intro h
      have := congrArg (Complex.I * ·) h
      simpa [← mul_assoc] using this
    · rintro rfl
      simp
  have hS := isOfType_fibre_of_mul_exp Y.orientation (contMDiff_mul_left (-Complex.I) hf)
    (fun x => by rw [norm_mul, norm_neg, Complex.norm_I, one_mul, h1])
    (fun x => mfderiv_mul_left_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hf (hreg x)) hf h1 hreg
    (v := fun _ => 0 - Real.pi / 2) continuous_const
    (fun x => by rw [exp_sub_pi_div_two]; simp [mul_comm]) hg
  have hS := hS.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => hI (f x)))
  refine ⟨θ, fun y => κ y - Real.pi / 2, hsm, fun y => ?_, hr,
    isOfType_surgered (skipTube E D) hP hS hC hG0 hG2 hθT fun y hy => ?_,
    (hκ.sub continuous_const).continuousOn, fun y _ => ?_⟩
  · rw [hθ, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, h1, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  · rw [hθ, hκ0 y hy, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, hI]
  · rw [hθ, exp_sub_pi_div_two]
    exact (mul_right_comm _ _ _).trans (mul_comm _ _)

end RefinedNotions.ClosedTwist
