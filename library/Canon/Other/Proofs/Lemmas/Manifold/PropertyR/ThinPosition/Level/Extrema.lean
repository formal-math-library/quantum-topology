import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Turn
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Canon.Other.Proofs.Lemmas.Topology.Plane.ParabolicCap
import Mathlib.Order.Monotone.Union

/-!
# Discs at the levels next to an extremum of the height on a knot

Next to a non-degenerate extremum of the height on the core of a tube, a ray of the normal discs
along which the height moves towards the inner side sweeps a small disc: at a level just above a
minimum it is a low disc, at one just below a maximum a high one. The ray may be chosen off the
finitely many directions in which a surgery sphere meets the tube, and then the disc avoids the
trace of the sphere.

## Main results

* `Canon.ThinPosition.eventually_exists_levelDisc_near`,
  `Canon.ThinPosition.eventually_exists_levelDisc`, `Canon.ThinPosition.exists_direction_notMem`
* `Canon.PropertyR.SurgerySphere.eventually_exists_lowDisc`
* `Canon.PropertyR.SurgerySphere.eventually_exists_highDisc`
-/

noncomputable section

open Set Filter Function Module Topology Metric
open scoped Manifold ContDiff

namespace Canon.ThinPosition

attribute [local instance] finrank_real_complex_fact'

local instance extrema_fact_four :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Near a point at which the functions of a family climb along the real direction of `ℂ`, each
serves as the coordinate in that direction, over a target that holds one ball for all of them. -/
theorem exists_heightCoordinates {P : Type*} [TopologicalSpace P] {H : P → ℝ × ℂ → ℝ} {p₀ : P}
    (hH : ∀ p, ContDiff ℝ ∞ (H p)) (hc : Continuous fun e : P × (ℝ × ℂ) => H e.1 e.2)
    (hc' : Continuous fun e : P × (ℝ × ℂ) => fderiv ℝ (H e.1) e.2 (0, 1)) {θ₀ : ℝ}
    (h0 : H p₀ (θ₀, 0) = 0) (hpos : 0 < fderiv ℝ (H p₀) (θ₀, 0) (0, 1)) {U : Set (ℝ × ℂ)}
    (hU : U ∈ 𝓝 (θ₀, (0 : ℂ))) :
    ∃ δ > 0, ∀ᶠ p in 𝓝 p₀, ∃ Φ : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ),
      ball (θ₀, (0 : ℂ)) δ ⊆ Φ.target ∧ Φ.source ⊆ U ∧
      (∀ q, Φ q = (q.1, (H p q : ℂ) + q.2.im * Complex.I)) ∧
      ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ q ∈ Φ.source, (q.1, (0 : ℂ)) ∈ Φ.source ∧
        (q.2.im = 0 → (H p (q.1, 0) ≤ H p q ↔ 0 ≤ q.2.re)) := by
  set c := fderiv ℝ (H p₀) (θ₀, 0) (0, 1) / 2 with hc0
  have hcpos : 0 < c := half_pos hpos
  have hev : ∀ᶠ e in 𝓝 (p₀, (θ₀, (0 : ℂ))), e.2 ∈ U ∧ c < fderiv ℝ (H e.1) e.2 (0, 1) :=
    ((continuousAt_snd (p := (p₀, (θ₀, (0 : ℂ))))).eventually hU).and
      (hc'.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos)))
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hgood⟩ := eventually_prod_iff.1 hev
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  have hev' : ∀ᶠ e in 𝓝 (p₀, (θ₀, (0 : ℂ))), |H e.1 e.2| < c * a / 4 :=
    hc.abs.continuousAt.eventually_lt continuousAt_const (by rw [h0, abs_zero]; positivity)
  rw [nhds_prod_eq] at hev'
  obtain ⟨pc, hpc, pd, hpd, hsmall⟩ := eventually_prod_iff.1 hev'
  obtain ⟨a', ha', hball'⟩ := Metric.eventually_nhds_iff.1 hpd
  have hδ : 0 < min (min a' (a / 2)) (c * a / 4) := by positivity
  refine ⟨_, hδ, (hpa.and hpc).mono fun p ⟨hp, hp'⟩ => ?_⟩
  let Pm : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, (H p q : ℂ) + q.2.im * Complex.I)
  let D : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℝ × ℂ) := fun q => (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (Complex.ofRealCLM.comp (fderiv ℝ (H p) q) +
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight Complex.I)
  have hD : ∀ q, HasFDerivAt Pm (D q) q := fun q => by
    refine hasFDerivAt_fst.prodMk ((Complex.ofRealCLM.hasFDerivAt.comp q
      ((hH p).differentiable (by simp) q).hasFDerivAt).add ?_)
    simpa [Complex.real_smul] using
      ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt (x := q)).smul_const
        Complex.I
  have hP : ContDiff ℝ ∞ Pm := contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp (hH p)).add
    ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const))
  set B := ball (θ₀, (0 : ℂ)) a
  have hslope : ∀ q ∈ B, c < fderiv ℝ (H p) q (0, 1) := fun q hq => (hgood hp (hball hq)).2
  have hinv : ∀ q ∈ B, Injective (D q) := fun q hq => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : v.1 = 0 := by simpa [D] using congrArg Prod.fst hv
    have h2 : (fderiv ℝ (H p) q v : ℂ) + v.2.im * Complex.I = 0 := by
      simpa [D, Complex.real_smul] using congrArg Prod.snd hv
    have h3 : v.2.im = 0 := by simpa using congrArg Complex.im h2
    have hv' : v = v.2.re • ((0, 1) : ℝ × ℂ) :=
      Prod.ext (by simp [h1]) (Complex.ext (by simp) (by simp [h3]))
    have h4 : v.2.re * fderiv ℝ (H p) q (0, 1) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hv']
      simpa using congrArg Complex.re h2
    rw [hv', (mul_eq_zero.1 h4).resolve_right (hcpos.trans (hslope q hq)).ne', zero_smul]
  let e : ∀ q ∈ B, ((ℝ × ℂ) ≃L[ℝ] ℝ × ℂ) := fun q hq =>
    (LinearEquiv.ofInjectiveEndo (D q : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) (hinv q hq)).toContinuousLinearEquiv
  have he : ∀ q hq, HasFDerivAt Pm ((e q hq : ℝ × ℂ →L[ℝ] ℝ × ℂ)) q := fun q _ => hD q
  -- along the real lines the function climbs
  have hline : ∀ q ∈ B, ∀ t : ℝ, (q.1, (t : ℂ) + q.2.im * Complex.I) ∈ B →
      HasDerivAt (fun t : ℝ => H p (q.1, (t : ℂ) + q.2.im * Complex.I))
        (fderiv ℝ (H p) (q.1, (t : ℂ) + q.2.im * Complex.I) (0, 1)) t := fun q _ t _ =>
    ((hH p).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t q.1).prodMk
        (((hasDerivAt_id t).ofReal_comp).add_const ((q.2.im : ℂ) * Complex.I)))
  have hconv : ∀ q : ℝ × ℂ,
      Convex ℝ {t : ℝ | (q.1, (t : ℂ) + q.2.im * Complex.I) ∈ B} :=
    fun q x hx y hy u v hu hv h => by
    have h' := convex_ball (θ₀, (0 : ℂ)) a hx hy hu hv h
    have he : u • (q.1, (x : ℂ) + q.2.im * Complex.I) + v • (q.1, (y : ℂ) + q.2.im * Complex.I) =
        (q.1, ((u • x + v • y : ℝ) : ℂ) + q.2.im * Complex.I) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [← add_mul, h, one_mul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Complex.real_smul, Complex.ofReal_add,
          Complex.ofReal_mul]
        have hsum : (u : ℂ) + v = 1 := by exact_mod_cast h
        linear_combination ((q.2.im : ℂ) * Complex.I) * hsum
    rw [mem_ofPred_eq, ← he]
    exact h'
  have hmono : ∀ q ∈ B, StrictMonoOn (fun t : ℝ => H p (q.1, (t : ℂ) + q.2.im * Complex.I))
      {t : ℝ | (q.1, (t : ℂ) + q.2.im * Complex.I) ∈ B} := fun q hq =>
    strictMonoOn_of_deriv_pos (hconv q)
      (fun t ht => (hline q hq t ht).continuousAt.continuousWithinAt) fun t ht => by
        have ht' : (q.1, (t : ℂ) + q.2.im * Complex.I) ∈ B :=
          interior_subset (s := {t : ℝ | (q.1, (t : ℂ) + q.2.im * Complex.I) ∈ B}) ht
        rw [(hline q hq t ht').deriv]
        exact hcpos.trans (hslope _ ht')
  have hq' : ∀ q : ℝ × ℂ, (q.1, (q.2.re : ℂ) + q.2.im * Complex.I) = q := fun q => by
    simp [Complex.re_add_im]
  have hinj : InjOn Pm B := fun q hq q' hq'' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hi : q.2.im = q'.2.im := by simpa [Pm] using congrArg Complex.im h2
    have hr : H p q = H p q' := by simpa [Pm] using congrArg Complex.re h2
    refine Prod.ext h1 (Complex.ext ((hmono q hq).injOn (x₁ := q.2.re) (x₂ := q'.2.re) ?_ ?_ ?_) hi)
    · show (q.1, _) ∈ B
      rwa [hq']
    · show (q.1, (q'.2.re : ℂ) + q.2.im * Complex.I) ∈ B
      rw [show q.1 = q'.1 from h1, hi, hq']
      exact hq''
    · show H p (q.1, _) = H p (q.1, _)
      rwa [hq', show q.1 = q'.1 from h1, hi, hq']
  have hopen : IsOpenMap ((hinj.toPartialEquiv Pm B).source.domRestrict
      (hinj.toPartialEquiv Pm B)) := by
    refine IsOpenMap.of_nhds_le fun q => ?_
    have hn : map Pm (𝓝 (q : ℝ × ℂ)) = 𝓝 (Pm q) :=
      (hP.contDiffAt.hasStrictFDerivAt' (he q q.2) (by simp)).map_nhds_eq_of_equiv
    rw [show (hinj.toPartialEquiv Pm B).source.domRestrict (hinj.toPartialEquiv Pm B) =
      Pm ∘ Subtype.val from rfl, ← map_map, map_nhds_subtype_coe_eq_nhds q.2
        (isOpen_ball.mem_nhds q.2)]
    exact hn.ge
  let Φ : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ) := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv Pm B) hP.continuous.continuousOn hopen isOpen_ball
  refine ⟨Φ, fun v hv => ?_, fun q hq => (hgood hp (hball hq)).1, fun q => rfl, fun y hy => ?_,
    fun q hq => ?_⟩
  · show v ∈ Pm '' B
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, lt_min_iff] at hv
    obtain ⟨⟨⟨hv1, hv2⟩, hv1', hv2'⟩, -, hv3⟩ := hv
    have hre := (Complex.abs_re_le_norm v.2).trans_lt hv3
    have him := (Complex.abs_im_le_norm v.2).trans_lt hv2'
    have him' := (Complex.abs_im_le_norm v.2).trans_lt hv2
    have hin : ∀ t : ℝ, |t| ≤ a / 2 → (v.1, (t : ℂ) + v.2.im * Complex.I) ∈ B := fun t ht => by
      simp only [B, mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq]
      refine ⟨by linarith, ?_⟩
      refine (norm_add_le _ _).trans_lt ?_
      simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
      linarith
    have h0' : |H p (v.1, (0 : ℝ) + v.2.im * Complex.I)| < c * a / 4 := by
      refine hsmall hp' (hball' ?_)
      simp only [Complex.ofReal_zero, zero_add, Prod.dist_eq, max_lt_iff, dist_zero_right,
        Real.dist_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      exact ⟨hv1, him'⟩
    set g := fun t : ℝ => H p (v.1, (t : ℂ) + v.2.im * Complex.I)
    have hd : ∀ t ∈ Icc (-(a / 2)) (a / 2),
        HasDerivAt g (fderiv ℝ (H p) (v.1, (t : ℂ) + v.2.im * Complex.I) (0, 1)) t := fun t ht => by
      simpa using hline _ (hin t (abs_le.2 ht)) t (by simpa using hin t (abs_le.2 ht))
    have hmvt : ∀ x y, -(a / 2) ≤ x → x ≤ y → y ≤ a / 2 → c * (y - x) ≤ g y - g x :=
      fun x y hx hxy hy => (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hd t (interior_subset (s := Icc _ _) ht)).deriv]
          exact (hslope _ (hin t (abs_le.2 (interior_subset (s := Icc _ _) ht)))).le)
        x ⟨hx, hxy.trans hy⟩ y ⟨hx.trans hxy, hy⟩ hxy
    have hlo := hmvt (-(a / 2)) 0 le_rfl (by linarith) (by linarith)
    have hhi := hmvt 0 (a / 2) (by linarith) (by linarith) le_rfl
    have hg0 := abs_lt.1 h0'
    obtain ⟨t, ht, hgt⟩ : ∃ t ∈ Icc (-(a / 2)) (a / 2), g t = v.2.re :=
      intermediate_value_Icc (by linarith) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        ⟨by linarith [(abs_lt.1 hre).1], by linarith [(abs_lt.1 hre).2]⟩
    refine ⟨_, hin t (abs_le.2 ht), ?_⟩
    simp only [g] at hgt
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [Pm, hgt]
  · have hmem : Φ.symm y ∈ B := Φ.map_target hy
    exact (Φ.contDiffAt_symm (f₀' := e (Φ.symm y) hmem) hy (he _ hmem)
      hP.contDiffAt).contDiffWithinAt
  · have h0m : (q.1, (0 : ℂ)) ∈ B := by
      have h : q ∈ B := hq
      simp only [B, mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_zero] at h ⊢
      exact ⟨h.1, ha⟩
    refine ⟨h0m, fun him => ?_⟩
    have h := (hmono q hq).le_iff_le (a := 0) (b := q.2.re) (by simpa [him] using h0m)
      (show (q.1, _) ∈ B by rw [hq']; exact hq)
    have he : (q.1, (q.2.re : ℂ)) = q := Prod.ext rfl (Complex.ext (by simp) (by simp [him]))
    simpa [him, he] using h

/-- A function with a non-degenerate minimum of value zero is the square of an increasing
coordinate near it. -/
theorem exists_sqrt_coordinate {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {θ₀ : ℝ} (h0 : g θ₀ = 0)
    (hd : deriv g θ₀ = 0) (hdd : 0 < deriv (deriv g) θ₀) :
    ∃ d > 0, ∃ T : ℝ ≃ₜ ℝ, StrictMono T ∧ T θ₀ = 0 ∧
      ∀ θ ∈ Icc (θ₀ - d) (θ₀ + d), T θ ^ 2 = g θ := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hev : ∀ᶠ θ in 𝓝[≠] θ₀, 0 < slope (deriv g) θ₀ θ :=
    (hasDerivAt_iff_tendsto_slope.1 ((hg'.differentiable (by simp) θ₀).hasDerivAt)).eventually
      (eventually_gt_nhds hdd)
  obtain ⟨d, hdpos, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hsign : ∀ θ, |θ - θ₀| < d → θ ≠ θ₀ → 0 < (θ - θ₀) * deriv g θ := fun θ hθ hne => by
    have h := hball (by rwa [Real.dist_eq]) hne
    rw [slope_def_field, hd, sub_zero] at h
    rw [show (θ - θ₀) * deriv g θ = deriv g θ / (θ - θ₀) * (θ - θ₀) ^ 2 by
      field_simp [sub_ne_zero.2 hne]]
    exact mul_pos h (by positivity)
  have hanti : StrictAntiOn g (Icc (θ₀ - d) θ₀) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hg.continuous.continuousOn fun θ hθ => by
      rw [interior_Icc] at hθ
      by_contra! h
      nlinarith [hsign θ (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hθ.2.ne, hθ.2]
  have hmono : StrictMonoOn g (Icc θ₀ (θ₀ + d)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuous.continuousOn fun θ hθ => by
      rw [interior_Icc] at hθ
      by_contra! h
      nlinarith [hsign θ (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hθ.1.ne', hθ.1]
  have hl : ∀ θ ∈ Icc (θ₀ - d) θ₀, 0 ≤ g θ := fun θ hθ =>
    h0.symm.trans_le (hanti.antitoneOn hθ (right_mem_Icc.2 (by linarith)) hθ.2)
  have hr : ∀ θ ∈ Icc θ₀ (θ₀ + d), 0 ≤ g θ := fun θ hθ =>
    h0.symm.trans_le (hmono.monotoneOn (left_mem_Icc.2 (by linarith)) hθ hθ.1)
  let τ : ℝ → ℝ := fun θ =>
    if θ ≤ θ₀ then -√(g (max θ (θ₀ - d))) + (θ - max θ (θ₀ - d))
    else √(g (min θ (θ₀ + d))) + (θ - min θ (θ₀ + d))
  have hτ0 : τ θ₀ = 0 := by
    simp only [τ, le_refl, ↓reduceIte, max_eq_left (show θ₀ - d ≤ θ₀ by linarith), h0]
    simp
  have hτc : Continuous τ := by
    refine Continuous.if_le (((hg.continuous.comp (by fun_prop)).sqrt.neg).add (by fun_prop))
      ((hg.continuous.comp (by fun_prop)).sqrt.add (by fun_prop)) continuous_id continuous_const
      fun θ hθ => ?_
    subst hθ
    rw [max_eq_left (by linarith), min_eq_left (by linarith), h0]
    simp
  have hL : StrictMonoOn τ (Iic θ₀) := fun a ha b hb hab => by
    simp only [mem_Iic] at ha hb
    simp only [τ, ha, hb, ↓reduceIte]
    rcases le_or_gt b (θ₀ - d) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      linarith
    rw [max_eq_left h.le, sub_self, add_zero]
    rcases le_or_gt a (θ₀ - d) with h' | h'
    · rw [max_eq_right h']
      have := Real.sqrt_lt_sqrt (hl b ⟨h.le, hb⟩)
        (hanti (left_mem_Icc.2 (by linarith)) ⟨h.le, hb⟩ h)
      linarith
    · rw [max_eq_left h'.le, sub_self, add_zero]
      exact neg_lt_neg (Real.sqrt_lt_sqrt (hl b ⟨h.le, hb⟩)
        (hanti ⟨h'.le, ha⟩ ⟨h.le, hb⟩ hab))
  have hR : StrictMonoOn τ (Ici θ₀) := by
    have heq : ∀ θ ∈ Ici θ₀, τ θ = √(g (min θ (θ₀ + d))) + (θ - min θ (θ₀ + d)) := fun θ hθ => by
      rcases (mem_Ici.1 hθ).eq_or_lt with rfl | hlt
      · rw [hτ0, min_eq_left (by linarith), h0]
        simp
      · simp only [τ, hlt.not_ge, ↓reduceIte]
    intro a ha b hb hab
    rw [heq a ha, heq b hb]
    simp only [mem_Ici] at ha hb
    rcases le_or_gt (θ₀ + d) a with h | h
    · rw [min_eq_right h, min_eq_right (by linarith)]
      linarith
    rw [min_eq_left h.le, sub_self, add_zero]
    rcases le_or_gt (θ₀ + d) b with h' | h'
    · rw [min_eq_right h']
      have := Real.sqrt_lt_sqrt (hr a ⟨ha, h.le⟩)
        (hmono ⟨ha, h.le⟩ (right_mem_Icc.2 (by linarith)) h)
      linarith
    · rw [min_eq_left h'.le, sub_self, add_zero]
      exact Real.sqrt_lt_sqrt (hr a ⟨ha, h.le⟩) (hmono ⟨ha, h.le⟩ ⟨hb, h'.le⟩ hab)
  have hs : StrictMono τ := StrictMonoOn.Iic_union_Ici hL hR
  have htop : Tendsto τ atTop atTop := by
    refine (tendsto_atTop_add_const_right atTop (√(g (θ₀ + d)) - (θ₀ + d)) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (θ₀ + d)] with θ hθ
    simp only [τ, (show ¬θ ≤ θ₀ by linarith), ↓reduceIte, min_eq_right hθ, id_eq]
    ring
  have hbot : Tendsto τ atBot atBot := by
    refine (tendsto_atBot_add_const_right atBot (-√(g (θ₀ - d)) - (θ₀ - d)) tendsto_id).congr' ?_
    filter_upwards [eventually_le_atBot (θ₀ - d)] with θ hθ
    simp only [τ, (show θ ≤ θ₀ by linarith), ↓reduceIte, max_eq_right hθ, id_eq]
    ring
  refine ⟨d, hdpos, (hs.orderIsoOfSurjective τ (hτc.surjective htop hbot)).toHomeomorph, hs, hτ0,
    fun θ hθ => ?_⟩
  show τ θ ^ 2 = g θ
  rcases le_or_gt θ θ₀ with h | h
  · simp only [τ, h, ↓reduceIte, max_eq_left hθ.1, sub_self, add_zero, neg_sq]
    exact Real.sq_sqrt (hl θ ⟨hθ.1, h⟩)
  · simp only [τ, h.not_ge, ↓reduceIte, min_eq_left hθ.2, sub_self, add_zero]
    exact Real.sq_sqrt (hr θ ⟨h.le, hθ.2⟩)

/-- The image of an interval under a continuous increasing function. -/
private theorem image_Icc_eq {h : ℝ → ℝ} (hm : Monotone h) (hc : Continuous h) {a b : ℝ}
    (hab : a ≤ b) : h '' Icc a b = Icc (h a) (h b) :=
  Subset.antisymm (hm.image_Icc_subset) (intermediate_value_Icc hab hc.continuousOn)

/-- Next to a non-degenerate minimum along the core, the coordinates of a tube hold a thickened
cap at each level just above: its half circle is the core below the level, its diameter a smooth
arc at the level, and it lies in the half plane of the ray. In a family that is constant on the core
one bound on the level serves for all functions near a given one. -/
theorem eventually_exists_cap {P : Type*} [TopologicalSpace P] {H : P → ℝ × ℂ → ℝ} {p₀ : P}
    (hH : ∀ p, ContDiff ℝ ∞ (H p)) (hc : Continuous fun e : P × (ℝ × ℂ) => H e.1 e.2)
    (hc' : Continuous fun e : P × (ℝ × ℂ) => fderiv ℝ (H e.1) e.2 (0, 1))
    (hcore : ∀ p t, H p (t, 0) = H p₀ (t, 0)) {θ₀ : ℝ} (h0 : H p₀ (θ₀, 0) = 0)
    (hd : deriv (fun t => H p₀ (t, 0)) θ₀ = 0)
    (hdd : 0 < deriv (deriv fun t => H p₀ (t, 0)) θ₀)
    (hpos : 0 < fderiv ℝ (H p₀) (θ₀, 0) (0, 1)) {U : Set (ℝ × ℂ)} (hU : U ∈ 𝓝 (θ₀, (0 : ℂ))) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀, ∃ (q : ℂ × ℝ → ℝ × ℂ) (γ : ℝ → ℝ × ℂ),
      IsOpenEmbedding q ∧ (∀ p, q p ∈ U) ∧
      (∀ z ∈ halfDisc, (q (z, 0)).2.im = 0 ∧ 0 ≤ (q (z, 0)).2.re ∧
        ((q (z, 0)).2 = 0 ↔ z ∈ halfCircle)) ∧
      (∀ x : ℝ, H e.2 (q ((x : ℂ), 0)) = e.1) ∧
      (∀ z : ℂ, 0 < z.im → H e.2 (q (z, 0)) < e.1) ∧
      ContDiff ℝ ∞ γ ∧ (∀ x, γ x ∈ U) ∧ InjOn γ (Icc (-1) 1) ∧
      γ '' Icc (-1) 1 = (fun x : ℝ => q ((x : ℂ), 0)) '' Icc (-1) 1 ∧
      γ (-1) = q (-1, 0) ∧ γ 1 = q (1, 0) := by
  obtain ⟨d, hdpos, T, hT, hT0, hTsq⟩ := exists_sqrt_coordinate (g := fun t => H p₀ (t, 0))
    ((hH p₀).comp (contDiff_id.prodMk contDiff_const)) h0 hd hdd
  replace hTsq : ∀ θ ∈ Icc (θ₀ - d) (θ₀ + d), T θ ^ 2 = H p₀ (θ, 0) := hTsq
  have hU' : U ∩ {q : ℝ × ℂ | |q.1 - θ₀| < d} ∈ 𝓝 (θ₀, (0 : ℂ)) :=
    inter_mem hU ((isOpen_lt (show Continuous fun q : ℝ × ℂ => |q.1 - θ₀| by fun_prop)
      continuous_const).mem_nhds (by simpa using hdpos))
  obtain ⟨δ, hδ, hcoord⟩ := exists_heightCoordinates hH hc hc' h0 hpos hU'
  -- the radius in which the coordinates are good
  obtain ⟨η, hη, hTη⟩ := Metric.continuousAt_iff.1
    (T.symm.continuous.continuousAt (x := 0)) (δ / 4) (by positivity)
  have hTs0 : T.symm 0 = θ₀ := T.symm_apply_eq.2 hT0.symm
  have hlev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0 ∧ ε < min (δ / 6) ((η / 5) ^ 2) :=
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (eventually_lt_nhds
      (show (0 : ℝ) < min (δ / 6) ((η / 5) ^ 2) by positivity)))
  filter_upwards [hlev.prod_mk hcoord]
  rintro ⟨ε, p⟩ ⟨⟨hε, hεb⟩, Φ, hball, hsrc, hΦ, hΦs, hsign⟩
  simp only [mem_Ioi] at hε
  have hεδ : 6 * ε < δ := by linarith [hεb.trans_le (min_le_left _ _)]
  have hr : 0 < √ε := Real.sqrt_pos.2 hε
  have hre : 5 * √ε < η := by
    have h := Real.sqrt_lt_sqrt hε.le (hεb.trans_le (min_le_right _ _))
    rw [Real.sqrt_sq (by positivity)] at h
    linarith
  have hclose : ∀ x : ℝ, |x| < 5 → |T.symm (√ε * x) - θ₀| < δ / 4 := fun x hx => by
    have h := hTη (x := √ε * x) (by
      rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos hr]
      nlinarith)
    rwa [Real.dist_eq, hTs0] at h
  let A : ℂ × ℝ ≃ₜ ℝ × ℂ :=
    { toFun := fun p => (T.symm (√ε * p.1.re),
        ((ε * (1 - p.1.im) : ℝ) : ℂ) + ((ε * p.2 : ℝ) : ℂ) * Complex.I)
      invFun := fun q => (((T q.1 / √ε : ℝ) : ℂ) + ((1 - q.2.re / ε : ℝ) : ℂ) * Complex.I,
        q.2.im / ε)
      left_inv := fun p => Prod.ext (Complex.ext (by simp [hr.ne']) (by simp [hε.ne']))
        (by simp [hε.ne'])
      right_inv := fun q => by
        refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          rw [mul_div_cancel₀ _ hr.ne', T.symm_apply_apply]
        · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.mul_re,
            Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_self, add_zero, zero_add]
          field_simp
          ring
        · simp [hε.ne', mul_div_cancel₀]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let l : ℝ → ℝ := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ)
  have hl : ∀ t, |l t| < 1 := fun t => by
    simpa [l, OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] using
      (OpenPartialHomeomorph.univUnitBall (E := ℝ)).map_source (mem_univ t)
  have hl0 : l 0 = 0 := by simp [l]
  let a : ℂ × ℝ → ℝ × ℂ := A ∘ Prod.map parabolaMap l
  have ha : IsOpenEmbedding a := A.isOpenEmbedding.comp (isOpenEmbedding_parabolaMap.prodMap
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl))
  have hat : ∀ p, a p ∈ Φ.target := fun p => hball (by
    have hw := norm_parabolaMap_lt p.1
    have h₁ := abs_lt.1 ((Complex.abs_re_le_norm (parabolaMap p.1)).trans_lt hw)
    have h₂ := abs_lt.1 ((Complex.abs_im_le_norm (parabolaMap p.1)).trans_lt hw)
    have h₃ := abs_lt.1 (hl p.2)
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq]
      show |T.symm (√ε * (parabolaMap p.1).re) - θ₀| < δ
      exact (hclose _ (abs_lt.2 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩)).trans (by linarith)
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [a, A, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, comp_apply, Prod.map]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        zero_add]
      rw [abs_mul, abs_mul, abs_of_pos hε]
      have : |1 - (parabolaMap p.1).im| < 5 := abs_lt.2 ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
      nlinarith [mul_lt_mul_of_pos_left this hε, mul_lt_mul_of_pos_left (hl p.2) hε])
  set q : ℂ × ℝ → ℝ × ℂ := Φ.symm ∘ a
  have hqs : ∀ p, q p ∈ Φ.source := fun p => Φ.map_target (hat p)
  have hq : IsOpenEmbedding q := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (Φ.continuousOn_symm.comp_continuous ha.continuous hat)
      (fun p p' e => ha.injective (Φ.symm.injOn (hat p) (hat p') e)) fun W hW => ?_
    rw [image_comp]
    exact Φ.symm.isOpen_image_of_subset_source (ha.isOpenMap W hW)
      (image_subset_iff.2 fun p _ => hat p)
  -- the values in the coordinates
  have hq1 : ∀ z : ℂ, (q (z, 0)).1 = T.symm (√ε * (parabolaMap z).re) ∧ (q (z, 0)).2.im = 0 ∧
      H p (q (z, 0)) = ε * (1 - (parabolaMap z).im) ∧
      H p ((q (z, 0)).1, 0) = ε * (parabolaMap z).re ^ 2 := fun z => by
    have h : Φ (q (z, 0)) = a (z, 0) := Φ.right_inv (hat (z, 0))
    rw [hΦ] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
    have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
    simp [a, A, hl0] at h1 h2 h3
    refine ⟨h1, h3, h2, ?_⟩
    have hI := hsrc (hqs (z, 0))
    have hI' := abs_lt.1 (show |(q (z, 0)).1 - θ₀| < d from hI.2)
    rw [hcore, ← hTsq _ ⟨by linarith [hI'.1], by linarith [hI'.2]⟩, h1, T.apply_symm_apply, mul_pow,
      Real.sq_sqrt hε.le]
  -- the arc
  have hqx : ∀ x : ℝ,
      q ((x : ℂ), 0) = Φ.symm (T.symm (√ε * diameterMap x), (ε : ℂ)) := fun x => by
    simp [q, a, A, hl0, parabolaMap_ofReal]
  set t₁ := T.symm (-√ε)
  set t₂ := T.symm (√ε)
  have hT' : StrictMono T.symm := fun x y hxy => hT.lt_iff_lt.1 (by simpa using hxy)
  have ht12 : t₁ < t₂ := hT' (by linarith)
  let α : ℝ → ℝ := fun x => (t₁ + t₂) / 2 + (t₂ - t₁) / 2 * diameterMap x
  have hα : StrictMono α := fun x y hxy => by
    have := mul_lt_mul_of_pos_left (strictMono_diameterMap hxy)
      (show 0 < (t₂ - t₁) / 2 by linarith)
    simp only [α]
    linarith
  have hα₁ : α (-1) = t₁ := by simp only [α, diameterMap_neg_one]; ring
  have hα₂ : α 1 = t₂ := by simp only [α, diameterMap_one]; ring
  have hβ₁ : T.symm (√ε * diameterMap (-1)) = t₁ := by simp [t₁, diameterMap_neg_one]
  have hβ₂ : T.symm (√ε * diameterMap 1) = t₂ := by simp [t₂, diameterMap_one]
  have hαt : ∀ x, (α x, (ε : ℂ)) ∈ Φ.target := fun x => hball (by
    have h₁ := abs_lt.1 (hclose (-1) (by norm_num))
    have h₂ := abs_lt.1 (hclose 1 (by norm_num))
    rw [mul_neg_one] at h₁
    rw [mul_one] at h₂
    have hc := abs_lt.1 (abs_diameterMap_lt x)
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq]
    refine ⟨?_, ?_⟩
    · rw [abs_lt]
      simp only [α]
      constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
      linarith)
  have hα' : ContDiff ℝ ∞ α :=
    contDiff_const.add (contDiff_const.mul (contDiff_diameterMap.of_le le_top))
  refine ⟨q, fun x => Φ.symm (α x, (ε : ℂ)), hq, fun p => (hsrc (hqs p)).1, fun z hz => ?_,
    fun x => ?_, fun z hz => ?_, ?_, fun x => (hsrc (Φ.map_target (hαt x))).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, him, hHq, hH0q⟩ := hq1 z
    refine ⟨him, ((hsign _ (hqs (z, 0))).2 him).1 ?_, fun h => ?_, fun h => ?_⟩
    · rw [hHq, hH0q]
      have := (norm_le_one_iff_parabolaMap hz.2).1 hz.1
      nlinarith
    · rw [show ((q (z, 0)).1, (0 : ℂ)) = q (z, 0) from Prod.ext rfl h.symm, hHq] at hH0q
      exact ⟨(norm_eq_one_iff_parabolaMap hz.2).2 (by linarith [mul_left_cancel₀ hε.ne' hH0q]),
        hz.2⟩
    · have he := (norm_eq_one_iff_parabolaMap hz.2).1 h.1
      refine (congrArg Prod.snd (Φ.injOn (hsign _ (hqs (z, 0))).1 (hqs (z, 0)) ?_)).symm
      rw [hΦ, hΦ, hH0q, hHq, him,
        show 1 - (parabolaMap z).im = (parabolaMap z).re ^ 2 by linarith]
      simp
  · rw [(hq1 x).2.2.1, parabolaMap_ofReal, Complex.ofReal_im, sub_zero, mul_one]
  · rw [(hq1 z).2.2.1]
    have := (parabolaMap_im_pos_iff z).2 hz
    nlinarith
  · exact contDiff_iff_contDiffAt.2 fun x => ((hΦs _ (hαt x)).contDiffAt
      (Φ.open_target.mem_nhds (hαt x))).comp x (hα'.prodMk contDiff_const).contDiffAt
  · exact fun x _ y _ e => hα.injective (congrArg Prod.fst (Φ.symm.injOn (hαt x) (hαt y) e))
  · have hmem : Icc t₁ t₂ = (fun x => T.symm (√ε * diameterMap x)) '' Icc (-1) 1 := by
      rw [image_Icc_eq (fun x y h => hT'.monotone
        (mul_le_mul_of_nonneg_left (strictMono_diameterMap.monotone h) hr.le))
        (T.symm.continuous.comp (continuous_const.mul contDiff_diameterMap.continuous))
        (by norm_num : (-1 : ℝ) ≤ 1), hβ₁, hβ₂]
    have hmem' : Icc t₁ t₂ = α '' Icc (-1) 1 := by
      rw [image_Icc_eq hα.monotone hα'.continuous (by norm_num : (-1 : ℝ) ≤ 1), hα₁, hα₂]
    calc (fun x => Φ.symm (α x, (ε : ℂ))) '' Icc (-1) 1
        = (fun t => Φ.symm (t, (ε : ℂ))) '' (α '' Icc (-1) 1) := by rw [image_image]
      _ = (fun t => Φ.symm (t, (ε : ℂ))) ''
          ((fun x => T.symm (√ε * diameterMap x)) '' Icc (-1) 1) := by rw [← hmem', hmem]
      _ = _ := by simp only [image_image, hqx]
  · show Φ.symm (α (-1), (ε : ℂ)) = _
    rw [hα₁, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, hqx, hβ₁]
  · show Φ.symm (α 1, (ε : ℂ)) = _
    rw [hα₂, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, hqx, hβ₂]

variable {K : Knot} {f : Circle × ℂ → SphereThree}

/-- Next to a non-degenerate extremum of the height on the core, each ray of the normal discs near
one along which the height moves to the inner side sweeps a disc at each nearby level on that side,
nearby the same for all of them. -/
theorem eventually_exists_levelDisc_near (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hK : coreCircle f = K.1.sphereImage) {σ : ℝ} (hσ : σ ^ 2 = 1) {θ₀ : ℝ}
    (hpole : (f (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1)
    (hd : deriv (fun t => tubeHeight f (t, 0)) θ₀ = 0)
    (hdd : 0 < σ * deriv (deriv fun t => tubeHeight f (t, 0)) θ₀) {u₀ : Circle}
    (hu : 0 < σ * fderiv ℝ (tubeHeight f) (θ₀, 0) (0, (u₀ : ℂ))) {V : Set SphereThree}
    (hV : V ∈ 𝓝 (f (Circle.exp θ₀, 0))) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u₀, ∃ D : LevelDisc K (tubeHeight f (θ₀, 0) + σ * e.1),
      (∀ z ∈ halfCircle, 0 < z.im →
        σ * (D.thick (z, 0)).1 3 < σ * (tubeHeight f (θ₀, 0) + σ * e.1)) ∧
      D.disc ⊆ V ∩ f '' {p | ∃ s : ℝ, 0 ≤ s ∧ p.2 = (s : ℂ) * e.2} := by
  set m := tubeHeight f (θ₀, 0) with hm
  have hG := contDiff_tubeHeight hf.contMDiff
  have hσσ : σ * σ = 1 := by rwa [sq] at hσ
  let M : Circle → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun u => (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ContinuousLinearMap.mul ℝ ℂ (u : ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hM : ∀ u q, M u q = (q.1, (u : ℂ) * q.2) := fun u q => rfl
  let H : Circle → ℝ × ℂ → ℝ := fun u q => σ * (tubeHeight f (M u q) - m)
  have hH : ∀ u, ContDiff ℝ ∞ (H u) := fun u =>
    contDiff_const.mul ((hG.comp (M u).contDiff).sub contDiff_const)
  have hH0 : ∀ u θ, H u (θ, 0) = σ * (tubeHeight f (θ, 0) - m) := fun u θ => by simp [H, hM]
  have hHd : ∀ u q, fderiv ℝ (H u) q (0, 1) =
      σ * fderiv ℝ (tubeHeight f) (q.1, (u : ℂ) * q.2) (0, (u : ℂ)) := fun u q => by
    have h : HasFDerivAt (H u) (σ • ((fderiv ℝ (tubeHeight f) (M u q)).comp (M u))) q :=
      (((hG.differentiable (by simp) _).hasFDerivAt.comp _ (M u).hasFDerivAt).sub_const m).const_mul
        σ
    rw [h.fderiv]
    simp [hM]
  have hHc : Continuous fun e : Circle × (ℝ × ℂ) => H e.1 e.2 := by
    simp only [H, hM]
    exact continuous_const.mul ((hG.continuous.comp (by fun_prop)).sub continuous_const)
  have hHc' : Continuous fun e : Circle × (ℝ × ℂ) => fderiv ℝ (H e.1) e.2 (0, 1) := by
    simp only [hHd]
    exact continuous_const.mul (((hG.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
      (by fun_prop))
  have hpos : 0 < fderiv ℝ (H u₀) (θ₀, 0) (0, 1) := by simpa [hHd] using hu
  have hg0 : H u₀ (θ₀, 0) = 0 := by rw [hH0, sub_self, mul_zero]
  have hder : deriv (fun t => H u₀ (t, 0)) =
      fun t => σ * deriv (fun t => tubeHeight f (t, 0)) t := by
    funext t
    simp only [hH0]
    exact (((hasDerivAt_tubeHeight_core hf.contMDiff t).sub_const m).const_mul σ).deriv.trans
      (by rw [(hasDerivAt_tubeHeight_core hf.contMDiff t).deriv])
  -- the tube near the point, in the coordinate along the ray
  let G : Circle × (ℝ × ℂ) → SphereThree := fun e => f (Circle.exp e.2.1, (e.1 : ℂ) * e.2.2)
  have hGc : Continuous G := hfo.continuous.comp (by fun_prop)
  obtain ⟨A, hA, U, hU, hAU⟩ : ∃ A ∈ 𝓝 u₀, ∃ U ∈ 𝓝 (θ₀, (0 : ℂ)),
      A ×ˢ U ⊆ {e | |e.2.1 - θ₀| < 1 ∧ (G e).1 3 ^ 2 ≠ 1} ∩ G ⁻¹' V := by
    refine mem_nhds_prod_iff.1 (inter_mem
      (((isOpen_lt (show Continuous fun e : Circle × (ℝ × ℂ) => |e.2.1 - θ₀| by fun_prop)
        continuous_const).inter (isOpen_ne.preimage (((EuclideanSpace.proj (3 : Fin 4) :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp
            (continuous_subtype_val.comp hGc)).pow 2))).mem_nhds
        ⟨by simp, by simpa [G] using hpole⟩)
      (hGc.continuousAt.preimage_mem_nhds (by simpa [G] using hV)))
  filter_upwards [eventually_exists_cap hH hHc hHc' (fun u t => by simp only [hH0]) hg0
    (by rw [hder]; simp [hd]) (by rw [hder, deriv_const_mul_field']; exact hdd) hpos hU,
    (eventually_of_mem hA fun _ h => h).prod_inr _]
  rintro ⟨ε, u⟩ ⟨q, γ, hq, hqU, hqz, hqx, hqlow, hγ, hγU, hγi, hγim, hγ₁, hγ₂⟩ huA
  let F : ℝ × ℂ → SphereThree := fun q => f (Circle.exp (M u q).1, (M u q).2)
  have hFc : Continuous F := hfo.continuous.comp (by fun_prop)
  replace hAU : ∀ p ∈ U, (|p.1 - θ₀| < 1 ∧ (F p).1 3 ^ 2 ≠ 1) ∧ F p ∈ V :=
    fun p hp => hAU (mk_mem_prod huA hp)
  have hFinj : InjOn F U := fun p hp q hq e => by
    have h := hfo.injective e
    simp only [hM, Prod.mk.injEq] at h
    refine Prod.ext (eq_of_exp_eq_exp ?_ h.1) (mul_left_cancel₀ (Circle.coe_ne_zero u) h.2)
    have h₁ := abs_lt.1 (hAU p hp).1.1
    have h₂ := abs_lt.1 (hAU q hq).1.1
    exact abs_lt.2 ⟨by linarith [h₁.1, h₂.2, Real.two_le_pi],
      by linarith [h₁.2, h₂.1, Real.two_le_pi]⟩
  have hFopen : IsOpenMap F :=
    hfo.isOpenMap.comp ((TQFT.isLocalDiffeomorph_circleExp.isLocalHomeomorph.isOpenMap.prodMap
      (Homeomorph.mulLeft₀ (u : ℂ) (Circle.coe_ne_zero u)).isOpenMap))
  have hcoe : ContDiff ℝ ∞ fun p : ℝ × ℂ => (F p).1 :=
    (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere.comp hf.contMDiff).comp
      contMDiff_unrollTube)).comp (M u).contDiff
  have hnp : ∀ p ∈ U, F p ≠ SphereThree.northPole := fun p hp h =>
    (hAU p hp).1.2 (by rw [(SphereThree.eq_northPole_iff _).1 h, one_pow])
  have hσh : ∀ p, σ * (F p).1 3 = σ * m + H u p := fun p => by
    show σ * tubeHeight f (M u p) = σ * m + σ * (tubeHeight f (M u p) - m)
    ring
  have hcore : ∀ p, F p ∈ K.1.sphereImage ↔ p.2 = 0 := fun p => by
    rw [← hK]
    refine ⟨fun ⟨w, hw⟩ => ?_, fun h => ⟨Circle.exp p.1, by simp [F, hM, h]⟩⟩
    simpa [hM] using (congrArg Prod.snd (hfo.injective hw)).symm
  have hγ' : ∀ x, toSphereThree (ofSphereThree (F (γ x))) = F (γ x) := fun x =>
    toSphereThree_ofSphereThree (hnp _ (hγU x))
  refine ⟨{ thick := F ∘ q, arc := fun x => ofSphereThree (F (γ x)), isOpenEmbedding := ?_,
            inter_knot := ?_, height_diameter := fun x _ => ?_, contDiff_arc := ?_,
            injOn_arc := ?_, image_arc := ?_, arc_neg_one := ?_, arc_one := ?_ }, ?_, ?_⟩
  · exact IsOpenEmbedding.of_continuous_injective_isOpenMap (hFc.comp hq.continuous)
      (fun p p' e => hq.injective (hFinj (hqU p) (hqU p') e)) (hFopen.comp hq.isOpenMap)
  · ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, (hqz z hz).2.2.1 ((hcore _).1 hy), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ halfDisc := ⟨hz.1.le, hz.2⟩
      exact ⟨⟨z, hz', rfl⟩, (hcore _).2 ((hqz z hz').2.2.2 hz)⟩
  · show (F (q ((x : ℂ), 0))).1 3 = m + σ * ε
    linear_combination σ * hσh (q ((x : ℂ), 0)) + σ * hqx x
      - ((F (q ((x : ℂ), 0))).1 3 - m) * hσσ
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    show ContDiffAt ℝ ∞ (stereographicExtension ∘ (fun p => (F p).1) ∘ γ) x
    exact ContDiffAt.comp x (contDiffAt_stereographicExtension fun h =>
      hnp _ (hγU x) ((SphereThree.eq_northPole_iff _).2 h)) (hcoe.comp hγ).contDiffAt
  · intro x hx y hy e
    have h := congrArg toSphereThree e
    rw [hγ', hγ'] at h
    exact hγi hx hy (hFinj (hγU x) (hγU y) h)
  · rw [image_image, show (fun x => toSphereThree (ofSphereThree (F (γ x)))) = F ∘ γ from
      funext hγ', image_comp, hγim, ← image_comp]
    rfl
  · rw [hγ', hγ₁, comp_apply]
  · rw [hγ', hγ₂, comp_apply]
  · intro z _ him
    show σ * (F (q (z, 0))).1 3 < σ * (m + σ * ε)
    rw [hσh, mul_add, ← mul_assoc, hσσ, one_mul]
    linarith [hqlow z him]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨him, hre, -⟩ := hqz z hz
    refine ⟨(hAU _ (hqU (z, 0))).2, (Circle.exp (q (z, 0)).1, (u : ℂ) * (q (z, 0)).2),
      ⟨(q (z, 0)).2.re, hre, ?_⟩, rfl⟩
    show (u : ℂ) * (q (z, 0)).2 = _
    rw [mul_comm, show (((q (z, 0)).2.re : ℝ) : ℂ) = (q (z, 0)).2 from
      Complex.ext (by simp) (by simp [him])]

/-- Next to a non-degenerate extremum of the height on the core, a ray of the normal discs along
which the height moves to the inner side sweeps a disc at each nearby level on that side. -/
theorem eventually_exists_levelDisc (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hK : coreCircle f = K.1.sphereImage) {σ : ℝ} (hσ : σ ^ 2 = 1) {θ₀ : ℝ}
    (hpole : (f (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1)
    (hd : deriv (fun t => tubeHeight f (t, 0)) θ₀ = 0)
    (hdd : 0 < σ * deriv (deriv fun t => tubeHeight f (t, 0)) θ₀) {u : Circle}
    (hu : 0 < σ * fderiv ℝ (tubeHeight f) (θ₀, 0) (0, (u : ℂ))) {V : Set SphereThree}
    (hV : V ∈ 𝓝 (f (Circle.exp θ₀, 0))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ D : LevelDisc K (tubeHeight f (θ₀, 0) + σ * ε),
      (∀ z ∈ halfCircle, 0 < z.im →
        σ * (D.thick (z, 0)).1 3 < σ * (tubeHeight f (θ₀, 0) + σ * ε)) ∧
      D.disc ⊆ V ∩ f '' {p | ∃ s : ℝ, 0 ≤ s ∧ p.2 = (s : ℂ) * u} :=
  (eventually_exists_levelDisc_near hfo hf hK hσ hpole hd hdd hu hV).curry.mono
    fun _ h => h.self_of_nhds

/-- At an extremum of the height on the core some direction off finitely many moves the height to
the inner side. -/
theorem exists_direction_notMem (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    {σ θ₀ : ℝ}
    (hσ : σ ≠ 0) (hpole : (f (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1)
    (hd : deriv (fun t => tubeHeight f (t, 0)) θ₀ = 0) {B : Set Circle} (hB : B.Finite) :
    ∃ u : Circle, u ∉ B ∧ 0 < σ * fderiv ℝ (tubeHeight f) (θ₀, 0) (0, (u : ℂ)) := by
  set L : ℂ →L[ℝ] ℝ :=
    σ • (fderiv ℝ (tubeHeight f) (θ₀, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hL : L ≠ 0 := fun h => by
    refine fderiv_tubeHeight_ne_zero hf
      (q := (θ₀, 0)) hpole ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : fderiv ℝ (tubeHeight f) (θ₀, 0) (1, 0) = 0 :=
      (hasDerivAt_tubeHeight_core hf.contMDiff θ₀).deriv.symm.trans hd
    have h2 : fderiv ℝ (tubeHeight f) (θ₀, 0) (0, v.2) = 0 := by
      simpa [L, hσ] using DFunLike.congr_fun h v.2
    rw [show v = v.1 • ((1, 0) : ℝ × ℂ) + (0, v.2) by simp, map_add, map_smul, h1, h2]
    simp
  obtain ⟨θ, hθ, -⟩ := exists_angle hL ∅ 1
  have hopen : IsOpen {t : ℝ | 0 < L (Circle.exp t * 1 : Circle)} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen θ hθ
  have hinf : (Circle.exp '' Ioo (θ - min ρ 1) (θ + min ρ 1)).Infinite := by
    refine (Ioo_infinite (by linarith [lt_min hρ one_pos])).image fun a ha b hb h => ?_
    refine eq_of_exp_eq_exp (abs_lt.2 ?_) h
    constructor <;>
      linarith [ha.1, ha.2, hb.1, hb.2, Real.two_le_pi, min_le_right ρ 1]
  obtain ⟨_, ⟨t, ht, rfl⟩, hu⟩ := (hinf.sdiff hB).nonempty
  refine ⟨Circle.exp t, hu, ?_⟩
  have h := hball (show t ∈ ball θ ρ by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left ρ 1])
  simpa [L] using h

end Canon.ThinPosition

namespace Canon.PropertyR.SurgerySphere

open ThinPosition

attribute [local instance] finrank_real_complex_fact'

variable {K : Knot} (S : SurgerySphere K)

private theorem eventually_exists_extremalDisc {σ θ₀ : ℝ} (hσ : σ ^ 2 = 1)
    (hpole : (S.tube (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1)
    (hd : deriv (fun t => tubeHeight S.tube (t, 0)) θ₀ = 0)
    (hdd : 0 < σ * deriv (deriv fun t => tubeHeight S.tube (t, 0)) θ₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ D : LevelDisc K (tubeHeight S.tube (θ₀, 0) + σ * ε),
      (∀ z ∈ halfCircle, 0 < z.im →
        σ * (D.thick (z, 0)).1 3 < σ * (tubeHeight S.tube (θ₀, 0) + σ * ε)) ∧
      Disjoint D.disc S.planar := by
  obtain ⟨u, hu, hpos⟩ :=
    exists_direction_notMem S.seifert.1.isLocalDiffeomorph (σ := σ)
      (fun h => by simp [h] at hσ) hpole hd S.marks.finite_toSet
  filter_upwards [eventually_exists_levelDisc S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph S.seifert.1.range_core hσ hpole hd hdd hpos univ_mem]
    with ε ⟨D, hD, hsub⟩
  refine ⟨D, hD, disjoint_left.2 fun x hx hxp => ?_⟩
  obtain ⟨-, ⟨z, w⟩, ⟨s, hs, rfl⟩, rfl⟩ := hsub hx
  rcases hs.eq_or_lt with rfl | hpos'
  · exact hxp.1 ⟨z, by simp⟩
  · exact hu ((S.tube_mem_planar_iff z u hpos').1 hxp)

/-- Just above a minimum of the height on the knot there is a low disc off the trace. -/
theorem eventually_exists_lowDisc {θ₀ : ℝ} (hpole : (S.tube (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1)
    (hd : deriv (fun t => tubeHeight S.tube (t, 0)) θ₀ = 0)
    (hdd : 0 < deriv (deriv fun t => tubeHeight S.tube (t, 0)) θ₀) :
    ∀ᶠ r in 𝓝[>] tubeHeight S.tube (θ₀, 0),
      ∃ D : LevelDisc K r, D.IsLow ∧ Disjoint D.disc S.planar := by
  set m := tubeHeight S.tube (θ₀, 0)
  have hto : Tendsto (fun r => r - m) (𝓝[>] m) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,
      eventually_nhdsWithin_of_forall fun r hr => mem_Ioi.2 (sub_pos.2 (mem_Ioi.1 hr))⟩
    simpa using ((continuous_id.fun_sub
      (continuous_const (y := m))).tendsto m).mono_left nhdsWithin_le_nhds
  filter_upwards [hto.eventually (S.eventually_exists_extremalDisc (one_pow 2) hpole hd
    (by rwa [one_mul]))] with r hr
  rw [show m + 1 * (r - m) = r by ring] at hr
  obtain ⟨D, hD, hdis⟩ := hr
  exact ⟨D, fun z hz him => by simpa using hD z hz him, hdis⟩

/-- Just below a maximum of the height on the knot there is a high disc off the trace. -/
theorem eventually_exists_highDisc {θ₀ : ℝ} (hpole : (S.tube (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1)
    (hd : deriv (fun t => tubeHeight S.tube (t, 0)) θ₀ = 0)
    (hdd : deriv (deriv fun t => tubeHeight S.tube (t, 0)) θ₀ < 0) :
    ∀ᶠ r in 𝓝[<] tubeHeight S.tube (θ₀, 0),
      ∃ D : LevelDisc K r, D.IsHigh ∧ Disjoint D.disc S.planar := by
  set m := tubeHeight S.tube (θ₀, 0)
  have hto : Tendsto (fun r => m - r) (𝓝[<] m) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,
      eventually_nhdsWithin_of_forall fun r hr => mem_Ioi.2 (sub_pos.2 (mem_Iio.1 hr))⟩
    simpa using (((continuous_const (y := m)).fun_sub
      continuous_id).tendsto m).mono_left nhdsWithin_le_nhds
  filter_upwards [hto.eventually (S.eventually_exists_extremalDisc (σ := -1) neg_one_sq hpole hd
    (by linarith))] with r hr
  rw [show m + -1 * (m - r) = r by ring] at hr
  obtain ⟨D, hD, hdis⟩ := hr
  exact ⟨D, fun z hz him => by linarith [hD z hz him], hdis⟩

end Canon.PropertyR.SurgerySphere

end
