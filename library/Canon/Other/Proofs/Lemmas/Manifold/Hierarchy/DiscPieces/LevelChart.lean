import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.Shell
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# A meridian chart at an innermost circle on a level

The levels of the height of a tetrahedron are seen from the centre, so stereographic projection of
the direction makes a level less a point a plane, and the height is the third coordinate. Finitely
many disjoint surfaces transverse to a level cut it there in circles; an innermost one is the rim of
a meridian chart in which the height is the vertical coordinate.

## Main results

* `Canon.Chartwise.exists_levelChart`
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Chartwise

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Where the vertical derivative of a function does not vanish on an open set with convex
vertical sections, it can replace the vertical coordinate. -/
private theorem exists_verticalChart {φ : ℂ × ℝ → ℝ} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hconv : ∀ w t t', (w, t) ∈ U → (w, t') ∈ U → ∀ s ∈ Icc t t', (w, s) ∈ U)
    (hd : ∀ p ∈ U, fderiv ℝ φ p (0, 1) ≠ 0) :
    ∃ Q : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), Q.source = U ∧
      (∀ p, Q p = (p.1, φ p)) ∧ ContDiffOn ℝ ∞ Q.symm Q.target := by
  have hdiff : ∀ p ∈ U, HasFDerivAt (fun q : ℂ × ℝ => (q.1, φ q))
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ φ p)) p := fun p hp =>
    hasFDerivAt_fst.prodMk
      ((hφ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hinj : InjOn (fun q : ℂ × ℝ => (q.1, φ q)) U := by
    rintro ⟨w, t⟩ hp ⟨w', t'⟩ hq hpq
    obtain ⟨h1 : w = w', h2 : φ (w, t) = φ (w', t')⟩ := Prod.ext_iff.1 hpq
    subst h1
    suffices key : ∀ a a', (w, a) ∈ U → (w, a') ∈ U → φ (w, a) = φ (w, a') → ¬ a < a' by
      rcases lt_trichotomy t t' with h | h | h
      exacts [(key _ _ hp hq h2 h).elim, by rw [h], (key _ _ hq hp h2.symm h).elim]
    intro a a' hp hq h2 htt
    have hder : ∀ s ∈ Icc a a',
        HasDerivAt (fun r => φ (w, r)) (fderiv ℝ φ (w, s) (0, 1)) s := fun s hs =>
      ((hφ.contDiffAt (hU.mem_nhds (hconv w a a' hp hq s hs))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s w).prodMk (hasDerivAt_id s))
    obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero htt
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt) h2
      fun s hs => hder s (Ioo_subset_Icc_self hs)
    exact hd _ (hconv w a a' hp hq s (Ioo_subset_Icc_self hs)) hs0
  obtain ⟨Q, hQ, -, hQv, hQs⟩ := exists_smoothChart_of_injOn hU (contDiffOn_fst.prodMk hφ) hinj
    fun p hp => by
      rw [(hdiff p hp).fderiv]
      have : Injective ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ φ p)) :=
        (injective_iff_map_eq_zero _).2 fun v hv => by
          obtain ⟨h1 : v.1 = 0, h2 : fderiv ℝ φ p v = 0⟩ := Prod.ext_iff.1 hv
          rw [show v = v.2 • ((0 : ℂ), (1 : ℝ)) from Prod.ext (by simp [h1]) (by simp), map_smul,
            smul_eq_mul, mul_eq_zero, or_iff_left (hd p hp)] at h2
          exact Prod.ext h1 h2
      exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩
  exact ⟨Q, hQ, hQv, hQs⟩

/-- The direction with stereographic coordinate `w`. -/
private def polarDirection (w : ℂ) : E3 := !₂[2 * w.re, 2 * w.im, ‖w‖ ^ 2 - 1]

/-- The denominator of stereographic projection from the third axis. -/
private def polarGap (v : E3) : ℝ := ‖v‖ - v 2

private theorem norm_polarDirection (w : ℂ) : ‖polarDirection w‖ = ‖w‖ ^ 2 + 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_eq_sq (by positivity)
    (by positivity)]
  have : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  simp [polarDirection, this]
  ring_nf
  simp only [sq_abs]
  ring

private theorem polarGap_smul {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    polarGap (r • polarDirection w) = 2 * r := by
  rw [polarGap, norm_smul, Real.norm_of_nonneg hr, norm_polarDirection]
  simp [polarDirection]
  ring

/-- Space less a ray is a product of the plane and a half-line, by stereographic projection of
the direction from a point off the ray. -/
private theorem exists_polarChart (c u : E3) (hu : ‖u‖ = 1) :
    ∃ (D : ℂ → E3) (P : OpenPartialHomeomorph (ℂ × ℝ) E3), P.source = univ ×ˢ Ioi 0 ∧
      (∀ w, D w ≠ 0) ∧ (∀ p, P p = c + p.2 • D p.1) ∧
      ContDiff ℝ ∞ (P : ℂ × ℝ → E3) ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      ∀ x, x ∉ P.target → ∃ a : ℝ, 0 ≤ a ∧ x = c + a • u := by
  set e₂ : E3 := !₂[0, 0, 1]
  have he₂ : ‖u‖ = ‖e₂‖ := by simp [hu, e₂, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  let R : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (u - e₂))ᗮ.reflection
  have hR : R u = e₂ := Submodule.reflection_sub he₂
  have hRs : ∀ x, R (R x) = x := Submodule.reflection_reflection _
  have hD : ∀ w, polarDirection w ≠ 0 := fun w h => by
    have := norm_polarDirection w
    rw [h, norm_zero] at this
    nlinarith [sq_nonneg ‖w‖]
  have hgap : ∀ {v : E3}, 0 < polarGap v → v ≠ 0 := fun hv h => by simp [polarGap, h] at hv
  let P : OpenPartialHomeomorph (ℂ × ℝ) E3 :=
    { toFun := fun p => c + p.2 • R (polarDirection p.1)
      invFun := fun x => (⟨R (x - c) 0 / polarGap (R (x - c)), R (x - c) 1 / polarGap (R (x - c))⟩,
        polarGap (R (x - c)) / 2)
      source := univ ×ˢ Ioi 0
      target := {x | 0 < polarGap (R (x - c))}
      map_source' := fun p hp => by
        simp [hRs, polarGap_smul (show 0 ≤ p.2 from le_of_lt hp.2), show 0 < p.2 from hp.2]
      map_target' := fun x hx => ⟨mem_univ _, half_pos hx⟩
      left_inv' := fun p hp => by
        have hr : 0 < p.2 := hp.2
        simp only [add_sub_cancel_left, map_smul, hRs, polarGap_smul hr.le]
        refine Prod.ext (Complex.ext ?_ ?_) (by simp) <;>
          · simp [polarDirection]
            field_simp
      right_inv' := fun x hx => by
        change 0 < polarGap (R (x - c)) at hx
        suffices h : (polarGap (R (x - c)) / 2) • polarDirection
            ⟨R (x - c) 0 / polarGap (R (x - c)), R (x - c) 1 / polarGap (R (x - c))⟩ = R (x - c) by
          show c + (polarGap (R (x - c)) / 2) • R (polarDirection ⟨R (x - c) 0 /
            polarGap (R (x - c)), R (x - c) 1 / polarGap (R (x - c))⟩) = x
          rw [← map_smul, h, hRs, add_sub_cancel]
        generalize R (x - c) = v at hx ⊢
        have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp
        have hg : ‖v‖ = polarGap v + v 2 := by simp [polarGap]
        rw [hg] at hn
        ext i
        fin_cases i <;> simp [polarDirection, Complex.sq_norm, Complex.normSq_mk]
        · field_simp
        · field_simp
        · field_simp
          nlinarith
      open_source := isOpen_univ.prod isOpen_Ioi
      open_target := isOpen_lt continuous_const (by unfold polarGap; fun_prop)
      continuousOn_toFun := by unfold polarDirection; fun_prop
      continuousOn_invFun := by
        have hv : Continuous fun x => R (x - c) := by fun_prop
        refine ContinuousOn.prodMk ?_ (by unfold polarGap; fun_prop)
        exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
          (((((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp hv).continuousOn.div
            (by unfold polarGap; fun_prop) fun x hx => ne_of_gt hx).prodMk
          ((((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp hv).continuousOn.div
            (by unfold polarGap; fun_prop) fun x hx => ne_of_gt hx)) }
  refine ⟨fun w => R (polarDirection w), P, rfl, fun w h => hD w (by simpa using h),
    fun p => rfl, ?_, ?_, fun x hx => ?_⟩
  · refine contDiff_const.add (contDiff_snd.smul (R.toContinuousLinearEquiv.contDiff.comp ?_))
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp [polarDirection]
    · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)
    · exact contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)
    · exact ((contDiff_norm_sq ℝ).comp contDiff_fst).sub contDiff_const
  · have hv : ContDiff ℝ ∞ fun x => R (x - c) :=
      R.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
    have hi : ∀ i, ContDiff ℝ ∞ fun x => R (x - c) i := fun i => (contDiff_piLp_apply 2).comp hv
    have hg : ContDiffOn ℝ ∞ (fun x => polarGap (R (x - c))) P.target := fun x hx =>
      (((contDiffAt_norm ℝ (hgap hx)).comp x hv.contDiffAt).sub
        (hi 2).contDiffAt).contDiffWithinAt
    refine ContDiffOn.prodMk ?_ (hg.div_const 2)
    exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      (((hi 0).contDiffOn.div hg fun x hx => ne_of_gt hx).prodMk
        ((hi 1).contDiffOn.div hg fun x hx => ne_of_gt hx))
  · have hle : ‖R (x - c)‖ ≤ R (x - c) 2 := sub_nonpos.1 (not_lt.1 hx)
    have hn : ‖R (x - c)‖ ^ 2 = R (x - c) 0 ^ 2 + R (x - c) 1 ^ 2 + R (x - c) 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    refine ⟨‖R (x - c)‖, norm_nonneg _, ?_⟩
    have h2 : R (x - c) = ‖R (x - c)‖ • e₂ := by
      generalize R (x - c) = v at hle hn ⊢
      have hsq : v 0 ^ 2 + v 1 ^ 2 ≤ 0 := by
        nlinarith [norm_nonneg v, mul_self_le_mul_self (norm_nonneg _) hle]
      ext i
      fin_cases i <;> simp [e₂] <;>
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), norm_nonneg v]
    rw [← hR, ← map_smul] at h2
    rw [← R.injective h2, add_sub_cancel]

variable (b : AffineBasis (Fin 4) ℝ E3)

private theorem coord_centroid (i : Fin 4) :
    b.coord i (Finset.univ.centroid ℝ b) = 1 / 4 := by
  rw [b.coord_apply_centroid (Finset.mem_univ i)]
  simp

private theorem contDiff_baryHeight : ContDiff ℝ ∞ (baryHeight b) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun x => b.coord i x := fun i => by
    rw [show (fun x => b.coord i x) = ⇑(b.coord i).linear.toContinuousLinearMap +
      fun _ => b.coord i 0 from (b.coord i).decomp]
    exact (b.coord i).linear.toContinuousLinearMap.contDiff.add contDiff_const
  exact contDiff_prod fun i _ => hc i

/-- The slope of the height along a ray from the centre. -/
private def raySlope (v : E3) (t : ℝ) : ℝ :=
  ∑ i, (∏ k ∈ Finset.univ.erase i, (1 / 4 + t * (b.coord k).linear v)) * (b.coord i).linear v

private theorem coord_ray (v : E3) (t : ℝ) (i : Fin 4) :
    b.coord i (Finset.univ.centroid ℝ b + t • v) = 1 / 4 + t * (b.coord i).linear v := by
  have h := (b.coord i).map_vadd (Finset.univ.centroid ℝ b) (t • v)
  rw [vadd_eq_add, vadd_eq_add, coord_centroid, map_smul, smul_eq_mul, add_comm] at h
  rw [h]
  ring

private theorem hasDerivAt_baryHeight_ray (v : E3) (t : ℝ) :
    HasDerivAt (fun s => baryHeight b (Finset.univ.centroid ℝ b + s • v)) (raySlope b v t) t := by
  have h := HasDerivAt.finsetProd (u := Finset.univ)
    (f := fun i s => 1 / 4 + s * (b.coord i).linear v) (x := t)
    fun i _ => ((hasDerivAt_id t).mul_const _).const_add (1 / 4)
  simp only [baryHeight, coord_ray]
  refine (h.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · rw [Finset.prod_apply]
  · simp only [raySlope, smul_eq_mul, one_mul]

/-- Along a ray from the centre the height falls inside the tetrahedron, and the slope at the
centre is zero. -/
private theorem raySlope_neg {v : E3} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t)
    (hmem : Finset.univ.centroid ℝ b + t • v ∈ interior (convexHull ℝ (range b))) :
    raySlope b v t < 0 := by
  set l := fun i => (b.coord i).linear v
  have hsum : ∑ i, l i = 0 := by
    have h1 := b.sum_coord_apply_eq_one (Finset.univ.centroid ℝ b + (1 : ℝ) • v)
    simp only [coord_ray, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at h1
    simp only [l]
    rw [nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have hne : ∃ i, l i ≠ 0 := by
    by_contra! hall
    refine hv ?_
    have h := b.linear_combination_coord_eq_self (Finset.univ.centroid ℝ b + (1 : ℝ) • v)
    have h0 := b.linear_combination_coord_eq_self (Finset.univ.centroid ℝ b)
    simp only [coord_centroid] at h0
    simp only [coord_ray, show ∀ i, (b.coord i).linear v = 0 from hall, mul_zero, add_zero] at h
    rw [one_smul] at h
    exact add_eq_left.1 (h.symm.trans h0)
  rw [b.interior_convexHull] at hmem
  have hpos : ∀ i, 0 < 1 / 4 + t * l i := fun i => coord_ray b v t i ▸ hmem i
  have hkey : raySlope b v t = (∏ k, (1 / 4 + t * l k)) * ∑ i, l i / (1 / 4 + t * l i) := by
    rw [raySlope, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have := (hpos i).ne'
    change _ * l i = _
    rw [mul_div_assoc']
    refine (eq_div_iff this).2 ?_
    simp only [l]
    ring
  rw [hkey]
  refine mul_neg_of_pos_of_neg (Finset.prod_pos fun i _ => hpos i) ?_
  have hid : ∀ i, l i / (1 / 4 + t * l i) = 4 * l i - 4 * t * (l i ^ 2 / (1 / 4 + t * l i)) :=
    fun i => by
      have := (hpos i).ne'
      rw [eq_sub_iff_add_eq, mul_div_assoc', ← add_div, div_eq_iff this]
      ring
  simp only [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_sub,
    Left.neg_neg_iff]
  refine mul_pos (mul_pos four_pos ht) (Finset.sum_pos' (fun i _ => ?_) ?_)
  · exact div_nonneg (sq_nonneg _) (hpos i).le
  · obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_univ i, div_pos (by positivity) (hpos i)⟩

private theorem strictAntiOn_baryHeight_ray {v : E3} (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (hmem : Finset.univ.centroid ℝ b + a • v ∈ interior (convexHull ℝ (range b))) :
    StrictAntiOn (fun s => baryHeight b (Finset.univ.centroid ℝ b + s • v)) (Icc 0 a) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 a)
    (fun s _ => (hasDerivAt_baryHeight_ray b v s).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_baryHeight_ray b v s).deriv]
  refine raySlope_neg b hv hs.1 ?_
  have hc : Finset.univ.centroid ℝ b ∈ interior (convexHull ℝ (range b)) := by
    rw [b.interior_convexHull]
    exact fun i => coord_centroid b i ▸ by norm_num
  have := (convex_convexHull ℝ (range b)).interior.add_smul_sub_mem hc hmem
    (t := s / a) ⟨div_nonneg hs.1.le ha, div_le_one_of_le₀ hs.2.le ha⟩
  rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hs.1.trans hs.2).ne'] at this

/-- A chart in which a level less one of its points is the plane at height zero and the height is
the vertical coordinate. -/
private theorem exists_planeChart {m : ℝ} (hm : 0 < m)
    (hmc : m < baryHeight b (Finset.univ.centroid ℝ b)) {q₀ : E3}
    (hq₀ : q₀ ∈ convexHull ℝ (range b)) (hq₀m : baryHeight b q₀ = m) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) E3, (∀ w : ℂ, ((w, (0 : ℝ)) : ℂ × ℝ) ∈ e.source) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, baryHeight b (e p) = m + p.2) ∧
      e.target ⊆ interior (convexHull ℝ (range b)) ∧
      ∀ x ∈ convexHull ℝ (range b), baryHeight b x = m → x ≠ q₀ → x ∈ e.target := by
  set Δ := convexHull ℝ (range b)
  set c := Finset.univ.centroid ℝ b
  have hint : ∀ {x}, x ∈ Δ → baryHeight b x = m → x ∈ interior Δ := fun hx h =>
    (mem_interior_convexHull_iff_baryHeight_pos b _).2 ⟨hx, h ▸ hm⟩
  have hq₀c : q₀ ≠ c := fun h => hmc.ne' (h ▸ hq₀m)
  have hn : 0 < ‖q₀ - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hq₀c)
  obtain ⟨D, P, hPs, hD, hP, hPd, hPd', hout⟩ :=
    exists_polarChart c (‖q₀ - c‖⁻¹ • (q₀ - c)) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  set U : Set (ℂ × ℝ) := univ ×ˢ Ioi 0 ∩ (P : ℂ × ℝ → E3) ⁻¹' interior Δ
  have hU : IsOpen U :=
    (isOpen_univ.prod isOpen_Ioi).inter (isOpen_interior.preimage hPd.continuous)
  have hφ : ContDiff ℝ ∞ fun p => baryHeight b (P p) - m :=
    ((contDiff_baryHeight b).comp hPd).sub contDiff_const
  have hline : ∀ w t, HasDerivAt (fun s => baryHeight b (P (w, s)) - m)
      (raySlope b (D w) t) t := fun w t => by
    simp only [hP]
    exact (hasDerivAt_baryHeight_ray b (D w) t).sub_const m
  obtain ⟨Q, hQs, hQ, hQd⟩ := exists_verticalChart hU hφ.contDiffOn (fun w t t' ht ht' s hs => by
    refine ⟨⟨mem_univ _, (show 0 < t from ht.1.2).trans_le hs.1⟩, ?_⟩
    rcases (hs.1.trans hs.2).eq_or_lt with rfl | hlt
    · obtain rfl := le_antisymm hs.1 hs.2
      exact ht.2
    have h1 : P (w, s) = P (w, t) + ((s - t) / (t' - t)) • (P (w, t') - P (w, t)) := by
      simp only [hP, add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne'), sub_smul]
      abel
    show P (w, s) ∈ interior Δ
    rw [h1]
    exact (convex_convexHull ℝ (range b)).interior.add_smul_sub_mem ht.2 ht'.2
      ⟨div_nonneg (by linarith [hs.1]) (by linarith),
        div_le_one_of_le₀ (by linarith [hs.2]) (by linarith)⟩) fun p hp => by
    have h1 := (hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    rw [h1.unique (hline p.1 p.2)]
    refine (raySlope_neg b (hD _) hp.1.2 ?_).ne
    have h2 : P p ∈ interior Δ := hp.2
    rwa [hP] at h2
  set e := Q.symm.trans P
  have hes : e.source = Q.target := by
    refine inter_eq_left.2 fun p hp => ?_
    rw [hPs]
    exact ((hQs ▸ Q.map_target hp : Q.symm p ∈ U)).1
  have hval : ∀ p ∈ U, Q p ∈ e.source ∧ e (Q p) = P p := fun p hp => by
    have hp' : p ∈ Q.source := hQs.symm ▸ hp
    exact ⟨hes ▸ Q.map_source hp', congrArg P (Q.left_inv hp')⟩
  refine ⟨e, fun w => ?_, ?_, ?_, fun p hp => ?_, fun y hy => ?_, fun x hx hxm hxq => ?_⟩
  · -- on every ray the height falls from above `m` to zero
    have hcomp : IsCompact Δ := (finite_range b).isCompact_convexHull ℝ
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall c
    have hex : ∃ r : ℝ, 0 ≤ r ∧ c + r • D w ∉ Δ := by
      refine ⟨(|M| + 1) / ‖D w‖, by positivity, fun h => ?_⟩
      have := hM h
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hD w))] at this
      linarith [le_abs_self M]
    obtain ⟨R, hR0, hR⟩ := hex
    have hcont : Continuous fun r : ℝ => c + r • D w := by fun_prop
    set S := {r : ℝ | r ∈ Icc 0 R ∧ c + r • D w ∈ Δ}
    have hSc : IsCompact S := isCompact_Icc.inter_right (hcomp.isClosed.preimage hcont)
    have hc0 : c ∈ Δ := by
      rw [show Δ = _ from b.convexHull_eq_nonneg_coord]
      exact fun i => coord_centroid b i ▸ by norm_num
    have hne : S.Nonempty := ⟨0, ⟨le_rfl, hR0⟩, by simpa using hc0⟩
    obtain ⟨r₁, ⟨hr₁, hr₁Δ⟩, hmax⟩ := hSc.exists_isGreatest hne
    have hzero : baryHeight b (c + r₁ • D w) = 0 := by
      by_contra h0
      have hint' : c + r₁ • D w ∈ interior Δ := by
        refine (mem_interior_convexHull_iff_baryHeight_pos b _).2
          ⟨hr₁Δ, lt_of_le_of_ne ?_ (Ne.symm h0)⟩
        have := hr₁Δ
        rw [show Δ = _ from b.convexHull_eq_nonneg_coord] at this
        exact Finset.prod_nonneg fun i _ => this i
      have hlt : r₁ < R := hr₁.2.lt_of_ne fun h => hR (h ▸ hr₁Δ)
      obtain ⟨r, hr, hrS⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT hlt) fun r hr => hr).and
        (nhdsWithin_le_nhds ((hcont.tendsto r₁).eventually_mem
          (isOpen_interior.mem_nhds hint')))).exists
      exact hr.1.not_ge (hmax ⟨⟨hr₁.1.trans hr.1.le, hr.2.le⟩, interior_subset hrS⟩)
    obtain ⟨r, hr, hrm⟩ := intermediate_value_Icc' hr₁.1
      (((contDiff_baryHeight b).continuous.comp hcont).continuousOn)
      (show m ∈ Icc (baryHeight b (c + r₁ • D w)) (baryHeight b (c + (0 : ℝ) • D w)) by
        rw [hzero, zero_smul, add_zero]
        exact ⟨hm.le, hmc.le⟩)
    have hrm' : baryHeight b (c + r • D w) = m := hrm
    have hrΔ : c + r • D w ∈ Δ := by
      rcases hr₁.1.eq_or_lt with h | h
      · obtain rfl : r = 0 := le_antisymm (hr.2.trans h.ge) hr.1
        simpa using hc0
      have := (convex_convexHull ℝ (range b)).add_smul_sub_mem hc0 hr₁Δ
        (t := r / r₁) ⟨div_nonneg hr.1 h.le, div_le_one_of_le₀ hr.2 h.le⟩
      rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ h.ne'] at this
    have hr0 : 0 < r := hr.1.lt_of_ne fun h => hmc.ne' (by rw [← hrm', ← h, zero_smul, add_zero])
    have hmem : ((w, r) : ℂ × ℝ) ∈ U := ⟨⟨mem_univ _, hr0⟩, by
      show P (w, r) ∈ interior Δ
      rw [hP]
      exact hint hrΔ hrm'⟩
    convert (hval _ hmem).1 using 1
    rw [hQ, hP, hrm', sub_self]
  · exact hPd.comp_contDiffOn (hQd.mono hes.le)
  · intro y hy
    have hQc : ContDiffOn ℝ ∞ (Q : ℂ × ℝ → ℂ × ℝ) Q.source :=
      (contDiffOn_fst.prodMk hφ.contDiffOn).congr fun p _ => hQ p
    exact ((hQc.comp (hPd'.mono fun z hz => hz.1) fun z hz => hz.2) y hy)
  · rw [hes] at hp
    have h := congrArg Prod.snd (Q.right_inv hp)
    rw [hQ] at h
    show baryHeight b (P (Q.symm p)) = m + p.2
    linarith [show baryHeight b (P (Q.symm p)) - m = p.2 from h]
  · obtain ⟨hy1, hy2⟩ : y ∈ P.target ∧ P.symm y ∈ Q.source := hy
    rw [hQs] at hy2
    have := hy2.2
    rwa [mem_preimage, P.right_inv hy1] at this
  · have hxP : x ∈ P.target := by
      by_contra hn'
      obtain ⟨a, ha, rfl⟩ := hout x hn'
      have hv : ‖q₀ - c‖⁻¹ • (q₀ - c) ≠ 0 :=
        smul_ne_zero (inv_ne_zero hn.ne') (sub_ne_zero.2 hq₀c)
      have hqe : c + ‖q₀ - c‖ • ‖q₀ - c‖⁻¹ • (q₀ - c) = q₀ := by
        rw [smul_inv_smul₀ hn.ne', add_sub_cancel]
      rcases lt_trichotomy a ‖q₀ - c‖ with h | h | h
      · have := strictAntiOn_baryHeight_ray b hv hn.le (hqe.symm ▸ hint hq₀ hq₀m)
          ⟨ha, h.le⟩ ⟨hn.le, le_rfl⟩ h
        simp only [c] at this hqe hxm
        rw [hqe, hxm, hq₀m] at this
        exact lt_irrefl m this
      · exact hxq (h ▸ hqe)
      · have := strictAntiOn_baryHeight_ray b hv ha (hint hx hxm) ⟨hn.le, h.le⟩ ⟨ha, le_rfl⟩ h
        simp only [c] at this hqe hxm
        rw [hqe, hxm, hq₀m] at this
        exact lt_irrefl m this
    refine ⟨hxP, ?_⟩
    rw [mem_preimage]
    show P.symm x ∈ Q.source
    rw [hQs]
    exact ⟨hPs ▸ P.map_target hxP, by rw [mem_preimage, P.right_inv hxP]; exact hint hx hxm⟩

/-- An innermost circle of the traces of disjoint surfaces transverse to a level is the rim of a
meridian chart in which the height is the vertical coordinate. -/
theorem exists_levelChart {I : Finset ℕ} {h : ℕ → E3 → ℝ}
    (hh : ∀ i ∈ I, ContDiff ℝ ∞ (h i))
    (hreg : ∀ i ∈ I, ∀ x ∈ convexHull ℝ (range b), h i x = 0 → fderiv ℝ (h i) x ≠ 0)
    (hdisj : (I : Set ℕ).Pairwise fun i k =>
      ∀ x ∈ convexHull ℝ (range b), h i x = 0 → h k x ≠ 0)
    {m : ℝ} (hm : 0 < m)
    (htr : ∀ i ∈ I, ∀ x ∈ convexHull ℝ (range b), h i x = 0 → baryHeight b x = m →
      ∃ v, fderiv ℝ (h i) x v = 0 ∧ fderiv ℝ (baryHeight b) x v ≠ 0)
    (hne : ∃ i ∈ I, ∃ x ∈ convexHull ℝ (range b), h i x = 0 ∧ baryHeight b x = m) :
    ∃ i ∈ I, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ e : OpenPartialHomeomorph (ℂ × ℝ) E3,
      IsMeridianChart (fun x => σ * h i x) e ∧
      (∀ p ∈ e.source, baryHeight b (e p) = m + p.2) ∧
      e.target ⊆ interior (convexHull ℝ (range b)) ∧
      ∀ k ∈ I, k ≠ i → Disjoint e.target {x | h k x = 0} := by
  classical
  set Δ := convexHull ℝ (range b)
  obtain ⟨i₀, hi₀, x₀, hx₀Δ, hx₀, hx₀m⟩ := hne
  have hH := contDiff_baryHeight b
  have hintx₀ : x₀ ∈ interior Δ :=
    (mem_interior_convexHull_iff_baryHeight_pos b _).2 ⟨hx₀Δ, hx₀m ▸ hm⟩
  obtain ⟨v₀, hv₀, hv₀'⟩ := htr i₀ hi₀ x₀ hx₀Δ hx₀ hx₀m
  have hmc : m < baryHeight b (Finset.univ.centroid ℝ b) := by
    have hne : x₀ - Finset.univ.centroid ℝ b ≠ 0 := fun h => hv₀' (by
      rw [sub_eq_zero.1 h]
      have h1 := (hH.differentiable (by simp) (Finset.univ.centroid ℝ b)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt_of_eq 0 (((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add
        (Finset.univ.centroid ℝ b)) (by simp)
      rw [one_smul] at h2
      rw [h2.unique (hasDerivAt_baryHeight_ray b v₀ 0)]
      simp only [raySlope, zero_mul, add_zero, Finset.prod_const, Finset.card_erase_of_mem,
        Finset.mem_univ, ← Finset.mul_sum]
      have h3 := b.sum_coord_apply_eq_one (Finset.univ.centroid ℝ b + (1 : ℝ) • v₀)
      simp only [coord_ray, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, one_mul] at h3
      rw [nsmul_eq_mul] at h3
      push_cast at h3
      rw [show ∑ i, (b.coord i).linear v₀ = 0 by linarith, mul_zero])
    have := strictAntiOn_baryHeight_ray b hne zero_le_one (by simpa using hintx₀)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    simpa [hx₀m] using this
  -- a point of the level off the surfaces
  obtain ⟨q₀, hq₀Δ, hq₀m, hq₀⟩ : ∃ q ∈ Δ, baryHeight b q = m ∧ ∀ i ∈ I, h i q ≠ 0 := by
    have hL := ((hh i₀ hi₀).differentiable (by simp) x₀).hasFDerivAt.prodMk
      (hH.differentiable (by simp) x₀).hasFDerivAt
    have hs : HasStrictFDerivAt (fun x => (h i₀ x, baryHeight b x))
        ((fderiv ℝ (h i₀) x₀).prod (fderiv ℝ (baryHeight b) x₀)) x₀ :=
      ((hh i₀ hi₀).prodMk hH).contDiffAt.hasStrictFDerivAt' hL (by simp)
    have hsurj : ((fderiv ℝ (h i₀) x₀).prod (fderiv ℝ (baryHeight b) x₀)).range = ⊤ := by
      obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (h i₀) x₀ w ≠ 0 := by
        by_contra! hall
        exact hreg i₀ hi₀ x₀ hx₀Δ hx₀ (ContinuousLinearMap.ext hall)
      refine LinearMap.range_eq_top.2 fun y => ?_
      refine ⟨(y.1 / fderiv ℝ (h i₀) x₀ w) • w +
        ((y.2 - y.1 / fderiv ℝ (h i₀) x₀ w * fderiv ℝ (baryHeight b) x₀ w) /
          fderiv ℝ (baryHeight b) x₀ v₀) • v₀, ?_⟩
      refine Prod.ext ?_ ?_
      · simp [hv₀, hw]
      · simp [div_mul_cancel₀ _ hv₀']
    have hnb : {x | x ∈ Δ ∧ ∀ k ∈ I, k ≠ i₀ → h k x ≠ 0} ∈ 𝓝 x₀ := by
      refine inter_mem (mem_interior_iff_mem_nhds.1 hintx₀) ?_
      refine (eventually_all_finset I).2 fun k hk => ?_
      by_cases hki : k = i₀
      · exact .of_forall fun x hne' => absurd hki hne'
      · filter_upwards [(hh k hk).continuous.continuousAt.eventually_ne
          fun h0 => hdisj hk hi₀ hki x₀ hx₀Δ h0 hx₀] with x hx _ using hx
    have himg := image_mem_map hnb (m := fun x => (h i₀ x, baryHeight b x))
    rw [hs.map_nhds_eq_of_surj hsurj] at himg
    have htend : Tendsto (fun δ : ℝ => (δ, m)) (𝓝[≠] 0) (𝓝 (h i₀ x₀, baryHeight b x₀)) := by
      rw [hx₀, hx₀m]
      exact ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, ⟨q, hq, hqδ⟩, hδ⟩ := ((htend.eventually_mem himg).and self_mem_nhdsWithin).exists
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hqδ
    refine ⟨q, hq.1, h2, fun k hk => ?_⟩
    by_cases hki : k = i₀
    · subst hki
      exact h1.trans_ne hδ
    · exact hq.2 k hk hki
  obtain ⟨e, hes, hed, hed', heH, heΔ, hesur⟩ := exists_planeChart b hm hmc hq₀Δ hq₀m
  -- the traces in the plane
  let f : ℕ → ℂ → ℝ := fun i w => h i (e (w, 0))
  let F : ℂ → ℝ := fun w => ∏ i ∈ I, f i w
  have hplane : ∀ w, baryHeight b (e (w, 0)) = m ∧ e (w, 0) ∈ Δ := fun w =>
    ⟨by simpa using heH _ (hes w), interior_subset (heΔ (e.map_source (hes w)))⟩
  have hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i) := fun i hi => by
    rw [← contDiffOn_univ]
    exact ((hh i hi).comp_contDiffOn hed).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun w _ => hes w
  have hother : ∀ {i k w}, i ∈ I → k ∈ I → k ≠ i → f i w = 0 → f k w ≠ 0 :=
    fun hi hk hki h0 hk0 => hdisj hk hi hki _ (hplane _).2 hk0 h0
  set K := {w : ℂ | F w = 0}
  have hKmem : ∀ w, w ∈ K ↔ ∃ i ∈ I, f i w = 0 := fun w => by
    simp [K, F, Finset.prod_eq_zero_iff]
  set Z := {x | x ∈ Δ ∧ baryHeight b x = m ∧ ∃ i ∈ I, h i x = 0}
  have hZ : IsCompact Z := by
    refine ((finite_range b).isCompact_convexHull ℝ).of_isClosed_subset ?_ fun x hx => hx.1
    have : Z = Δ ∩ {x | baryHeight b x = m} ∩ ⋃ i ∈ I, {x | h i x = 0} := by
      ext x
      simp only [Z, mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop, and_assoc]
    rw [this]
    exact ((((finite_range b).isCompact_convexHull ℝ).isClosed).inter
      (isClosed_eq hH.continuous continuous_const)).inter
      (I.finite_toSet.isClosed_biUnion fun i hi =>
        isClosed_eq (hh i hi).continuous continuous_const)
  have hZe : Z ⊆ e.target := fun x ⟨hx, hxm, i, hi, hi0⟩ =>
    hesur x hx hxm fun hq => hq₀ i hi (hq ▸ hi0)
  have hKc : IsCompact K := by
    have hKZ : K = (fun x => (e.symm x).1) '' Z := by
      ext w
      refine ⟨fun hw => ?_, ?_⟩
      · obtain ⟨i, hi, hi0⟩ := (hKmem w).1 hw
        exact ⟨_, ⟨(hplane w).2, (hplane w).1, i, hi, hi0⟩, by simp [e.left_inv (hes w)]⟩
      · rintro ⟨x, ⟨hx, hxm, i, hi, hi0⟩, rfl⟩
        have hxt := hZe ⟨hx, hxm, i, hi, hi0⟩
        refine (hKmem _).2 ⟨i, hi, ?_⟩
        have h1 := heH _ (e.map_target hxt)
        rw [e.right_inv hxt, hxm] at h1
        have h2 : (((e.symm x).1, 0) : ℂ × ℝ) = e.symm x :=
          Prod.ext rfl (show (0 : ℝ) = _ by linarith)
        simp only [f, h2, e.right_inv hxt]
        exact hi0
    rw [hKZ]
    exact hZ.image_of_continuousOn ((continuous_fst.comp_continuousOn e.continuousOn_symm).mono hZe)
  have hfd : ∀ i ∈ I, ∀ w, f i w = 0 → fderiv ℝ (f i) w ≠ 0 := fun i hi w h0 hd => by
    obtain ⟨v, hv, hv'⟩ := htr i hi _ (hplane w).2 h0 (hplane w).1
    have hed₁ := ((hed.contDiffAt (e.open_source.mem_nhds (hes w))).differentiableAt
      (by simp)).hasFDerivAt
    have hed₂ := ((hed'.contDiffAt (e.open_target.mem_nhds (e.map_source (hes w)))).differentiableAt
      (by simp)).hasFDerivAt
    set A := fderiv ℝ (e : ℂ × ℝ → E3) (w, 0)
    set B := fderiv ℝ (e.symm : E3 → ℂ × ℝ) (e (w, 0))
    have hAB : ∀ x, A (B x) = x := fun x => by
      have h1 : HasFDerivAt (fun y => e (e.symm y)) (A.comp B) (e (w, 0)) := by
        have h0 : HasFDerivAt e A (e.symm (e (w, 0))) := by rwa [e.left_inv (hes w)]
        exact h0.comp _ hed₂
      have h2 : HasFDerivAt (fun y => e (e.symm y)) (ContinuousLinearMap.id ℝ E3) (e (w, 0)) :=
        (hasFDerivAt_id _).congr_of_eventuallyEq ((e.eventually_right_inverse
          (e.map_source (hes w))).mono fun y hy => hy)
      exact congrArg (· x) (h1.unique h2)
    have hvert : ∀ p : ℂ × ℝ, fderiv ℝ (baryHeight b) (e (w, 0)) (A p) = p.2 := fun p => by
      have h1 := ((hH.differentiable (by simp)) _).hasFDerivAt.comp _ hed₁
      have h2 : HasFDerivAt (baryHeight b ∘ e) (ContinuousLinearMap.snd ℝ ℂ ℝ) (w, 0) :=
        (hasFDerivAt_snd.const_add m).congr_of_eventuallyEq <| by
          filter_upwards [e.open_source.mem_nhds (hes w)] with q hq using heH q hq
      exact congrArg (· p) (h1.unique h2)
    have hhor : ∀ z : ℂ, fderiv ℝ (h i) (e (w, 0)) (A (z, 0)) = 0 := fun z => by
      have h2 : HasFDerivAt (fun u : ℂ => (u, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) w :=
        (hasFDerivAt_id w).prodMk (hasFDerivAt_const (0 : ℝ) w)
      have h0 := ((hh i hi).differentiable (by simp) (e (w, 0))).hasFDerivAt.comp _ hed₁
      have h1 := h0.comp w h2
      rw [show f i = ((h i ∘ e) ∘ fun u : ℂ => (u, (0 : ℝ))) from rfl, h1.fderiv] at hd
      exact congrArg (· z) hd
    have hup : fderiv ℝ (h i) (e (w, 0)) (A (0, 1)) = 0 := by
      have h1 : (B v).2 = fderiv ℝ (baryHeight b) (e (w, 0)) v := by rw [← hvert, hAB]
      have h2 : B v = ((B v).1, 0) + (B v).2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
      have h3 : fderiv ℝ (h i) (e (w, 0)) (A (B v)) = 0 := by rw [hAB]; exact hv
      rw [h2, map_add, map_smul, map_add, map_smul, hhor, zero_add, smul_eq_mul, h1] at h3
      exact (mul_eq_zero.1 h3).resolve_left hv'
    refine hreg i hi _ (hplane w).2 h0 (ContinuousLinearMap.ext fun x => ?_)
    rw [← hAB x, show B x = ((B x).1, 0) + (B x).2 • ((0 : ℂ), (1 : ℝ)) from
      Prod.ext (by simp) (by simp), map_add, map_smul, map_add, map_smul, hhor, hup]
    simp
  have hFd : ∀ w ∈ K, fderiv ℝ F w ≠ 0 := fun w hw => by
    obtain ⟨i, hi, hi0⟩ := (hKmem w).1 hw
    have hFi : F = fun z => f i z * ∏ k ∈ I.erase i, f k z :=
      funext fun z => (Finset.mul_prod_erase I (fun k => f k z) hi).symm
    have hgd : DifferentiableAt ℝ (fun z => ∏ k ∈ I.erase i, f k z) w :=
      (contDiff_prod fun k hk => hf k (Finset.mem_of_mem_erase hk)).differentiable (by simp) w
    rw [hFi, fderiv_fun_mul ((hf i hi).differentiable (by simp) w) hgd, hi0, zero_smul, zero_add]
    exact smul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk =>
      hother hi (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk) hi0) (hfd i hi w hi0)
  obtain ⟨n, ψ, hψd, hψK⟩ := Alexander.exists_circles isOpen_univ hKc (subset_univ K)
    (contDiff_prod hf).contDiffOn (fun w _ => Iff.rfl) hFd
  -- an innermost circle
  have hn : Nonempty (Fin n) := by
    have hxZ : x₀ ∈ Z := ⟨hx₀Δ, hx₀m, i₀, hi₀, hx₀⟩
    have hw : (e.symm x₀).1 ∈ K := by
      refine (hKmem _).2 ⟨i₀, hi₀, ?_⟩
      have h1 := heH _ (e.map_target (hZe hxZ))
      rw [e.right_inv (hZe hxZ), hx₀m] at h1
      show h i₀ (e ((e.symm x₀).1, 0)) = 0
      rw [show (((e.symm x₀).1, 0) : ℂ × ℝ) = e.symm x₀ from
        Prod.ext rfl (show (0 : ℝ) = _ by linarith), e.right_inv (hZe hxZ)]
      exact hx₀
    obtain ⟨j, -⟩ := mem_iUnion.1 (hψK.ge hw)
    exact ⟨j⟩
  let inside : Fin n → Finset (Fin n) := fun j =>
    Finset.univ.filter fun k => ψ k '' sphere 0 1 ⊆ ψ j '' ball 0 1
  obtain ⟨j, -, hmin⟩ := Finset.univ.exists_min_image (fun j => (inside j).card)
    Finset.univ_nonempty
  have hinner : ∀ k, ¬ ψ k '' sphere 0 1 ⊆ ψ j '' ball 0 1 := fun k hkj => by
    refine (hmin k (Finset.mem_univ k)).not_gt
      (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨k, ?_, ?_⟩))
    · intro l hl
      simp only [inside, Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans ((image_mono ball_subset_closedBall).trans
        (Alexander.closedDisc_subset_disc hkj))⟩
    · simp only [inside, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, hkj⟩
    · simp only [inside, Finset.mem_filter, not_and]
      exact fun _ h => Alexander.not_subset_disc_both h h
  have hoff : ∀ w ∈ ψ j '' closedBall 0 1, w ∈ K → w ∈ ψ j '' sphere 0 1 := fun w hw hwK => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hψK.ge hwK)
    by_cases hkj : k = j
    · exact hkj ▸ hk
    rcases Alexander.subset_disc_or_compl (ψ j)
      ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image (ψ k)
        (ψ k).continuous.continuousOn) (hψd hkj) with h | h
    · exact absurd h (hinner k)
    · exact absurd hk fun _ => disjoint_left.1
        ((disjoint_image_iff (ψ j).injective).2 disjoint_compl_left) (h hk) hw
  -- the surface of the circle
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ψ j z ∈ K := fun z hz => hψK.le
    (mem_iUnion.2 ⟨j, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)⟩)
  obtain ⟨i, hi, hi1⟩ := (hKmem _).1 (hcirc 1 (by simp))
  have hrim : ∀ z : ℂ, ‖z‖ = 1 → f i (ψ j z) = 0 := fun z hz => by
    by_contra hne
    obtain ⟨k, hk, hk0⟩ := (hKmem _).1 (hcirc z hz)
    have hki : k ≠ i := fun h => hne (h ▸ hk0)
    obtain ⟨y, hy, hy1, hy2⟩ := (isPreconnected_sphere (by simp [Complex.rank_real_complex])
      (0 : ℂ) 1) ({y | f i (ψ j y) ≠ 0}) ({y | ∀ k ∈ I, k ≠ i → f k (ψ j y) ≠ 0})
      (isOpen_ne_fun ((hf i hi).continuous.comp (ψ j).continuous) continuous_const)
      (by
        simp only [ofPred_forall]
        exact isOpen_biInter_finset fun k hk => isOpen_iInter_of_finite fun _ =>
          isOpen_ne_fun ((hf k hk).continuous.comp (ψ j).continuous) continuous_const)
      (fun y hy => by
        by_cases h : f i (ψ j y) = 0
        exacts [.inr fun k hk hki => hother hi hk hki h, .inl h])
      ⟨z, mem_sphere_zero_iff_norm.2 hz, hne⟩
      ⟨1, by simp, fun k hk hki => hother hi hk hki hi1⟩
    obtain ⟨l, hl, hl0⟩ := (hKmem _).1 (hcirc y (mem_sphere_zero_iff_norm.1 hy))
    exact if hli : l = i then hy1 (hli ▸ hl0) else hy2 l hl hli hl0
  have hin : ∀ z : ℂ, ‖z‖ < 1 → ψ j z ∉ K := fun z hz hzK => by
    obtain ⟨y, hy, hyz⟩ := hoff _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz.le)) hzK
    rw [(ψ j).injective hyz] at hy
    exact hz.ne (mem_sphere_zero_iff_norm.1 hy)
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z : ℂ, ‖z‖ < 1 → 0 < σ * f i (ψ j z) := by
    have h0 : ∀ z : ℂ, ‖z‖ < 1 → f i (ψ j z) ≠ 0 := fun z hz h =>
      hin z hz ((hKmem _).2 ⟨i, hi, h⟩)
    have hc : ContinuousOn (fun z => f i (ψ j z)) (ball 0 1) :=
      ((hf i hi).continuous.comp (ψ j).continuous).continuousOn
    rcases (h0 0 (by simp)).lt_or_gt with hs | hs
    · refine ⟨-1, .inr rfl, fun z hz => ?_⟩
      by_contra hle
      obtain ⟨y, hy, hy0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value
        (mem_ball_self one_pos) (mem_ball_zero_iff.2 hz) hc ⟨hs.le, by linarith⟩
      exact h0 y (mem_ball_zero_iff.1 hy) hy0
    · refine ⟨1, .inl rfl, fun z hz => ?_⟩
      by_contra hle
      obtain ⟨y, hy, hy0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value
        (mem_ball_zero_iff.2 hz) (mem_ball_self one_pos) hc ⟨by linarith, hs.le⟩
      exact h0 y (mem_ball_zero_iff.1 hy) hy0
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- the chart over the disc, clear of the other surfaces
  let S : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (ψ j p.1, p.2), fun p => ((ψ j).symm p.1, p.2), fun p => by simp,
      fun p => by simp⟩,
      (((ψ j).contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff,
      (((ψ j).symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff⟩
  let e₀ := S.toHomeomorph.toOpenPartialHomeomorph.trans e
  set G := {x | ∀ k ∈ I, k ≠ i → h k x ≠ 0}
  have hG : IsOpen G := by
    simp only [G, ofPred_forall]
    exact isOpen_biInter_finset fun k hk => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (hh k hk).continuous continuous_const
  let e₁ := (e₀.symm.restrOpen G hG).symm
  have he₁ : ∀ p, e₁ p = e (ψ j p.1, p.2) := fun p => rfl
  have hdisc : closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ e₁.source := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    refine ⟨⟨mem_univ _, hes _⟩, fun k hk hki h0 => ?_⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · exact hin z hlt ((hKmem _).2 ⟨k, hk, h0⟩)
    · exact hother hi hk hki (hrim z heq) h0
  have he₁d : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₁ e₁.source := by
    refine ((hed.comp S.contDiff.contDiffOn fun p hp => ?_).contMDiffOn)
    exact hp.1.2
  have he₁d' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e₁.symm e₁.target :=
    (S.symm.contDiff.comp_contDiffOn (hed'.mono fun x hx => hx.1.1)).contMDiffOn
  obtain ⟨e₂, h2d, h2d', h2s, h2sign, h2lev, -⟩ :=
    exists_straightened_chart (h := fun x => σ * h i x)
      (contDiff_const.mul (hh i hi)).contMDiff he₁d he₁d' hdisc
      (fun z hz => hpos z hz)
      (fun z hz => by simp [he₁, show h i (e (ψ j z, 0)) = 0 from hrim z hz])
      fun z hz hd => by
        have h1 : HasFDerivAt (fun w => σ * f i (ψ j w))
            (σ • (fderiv ℝ (f i) (ψ j z)).comp (fderiv ℝ (ψ j) z)) z :=
          (((hf i hi).differentiable (by simp) _).hasFDerivAt.comp z
            ((ψ j).contDiff.differentiable (by simp) z).hasFDerivAt).const_mul σ
        rw [show (fun w => σ * h i (e₁ (w, 0))) = fun w => σ * f i (ψ j w) from rfl, h1.fderiv,
          smul_eq_zero, or_iff_right hσ0] at hd
        refine hfd i hi _ (hrim z hz) (ContinuousLinearMap.ext fun x => ?_)
        obtain ⟨y, rfl⟩ := ((ψ j).mfderivToContinuousLinearEquiv (by simp) z).surjective x
        show fderiv ℝ (f i) (ψ j z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ j) z y) = 0
        rw [mfderiv_eq_fderiv]
        exact congrArg (· y) hd
  have h2t : ∀ p ∈ e₂.source, e₂ p ∈ e.target ∧ e₂ p ∈ G := fun p hp => by
    obtain ⟨h1, h2⟩ := (h2lev p hp).1
    exact ⟨h1.1, h2⟩
  -- the height as the vertical coordinate
  have hF2 : ContDiffOn ℝ ∞ (fun p => baryHeight b (e₂ p) - m) e₂.source :=
    (hH.comp_contDiffOn h2d.contDiffOn).sub contDiffOn_const
  have hlev : ∀ p ∈ e₂.source, (baryHeight b (e₂ p) - m = 0 ↔ p.2 = 0) := fun p hp => by
    rw [← (h2lev p hp).2]
    obtain ⟨h1, -⟩ := h2t p hp
    have h3 := heH _ (e.map_target h1)
    rw [e.right_inv h1] at h3
    show _ ↔ (e.symm (e₂ p)).2 = 0
    constructor <;> intro h4 <;> linarith
  have hd2 : ∀ z : ℂ, ‖z‖ ≤ 1 →
      fderiv ℝ (fun p => baryHeight b (e₂ p) - m) (z, 0) (0, 1) ≠ 0 := fun z hz h0 => by
    have hzs : ((z, (0 : ℝ)) : ℂ × ℝ) ∈ e₂.source := h2s ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
    set L := fderiv ℝ (fun p => baryHeight b (e₂ p) - m) (z, 0)
    have hzero : ∀ v : ℂ, L (v, 0) = 0 := fun v => by
      have h0 := ((hF2.contDiffAt (e₂.open_source.mem_nhds hzs)).differentiableAt
        (by simp)).hasFDerivAt
      have h3 : HasFDerivAt (fun u : ℂ => (u, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)
      have h1 := h0.comp z h3
      have h2 : HasFDerivAt (fun w : ℂ => baryHeight b (e₂ (w, 0)) - m) (0 : ℂ →L[ℝ] ℝ) z :=
        (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq <| by
          filter_upwards [((continuous_id.prodMk continuous_const).tendsto z).eventually_mem
            (e₂.open_source.mem_nhds hzs)] with w hw using (hlev _ hw).2 rfl
      exact congrArg (· v) (h1.unique h2)
    have hL : L = 0 := ContinuousLinearMap.ext fun p => by
      rw [show p = ((p.1, 0) : ℂ × ℝ) + p.2 • ((0 : ℂ), (1 : ℝ)) from
        Prod.ext (by simp) (by simp), map_add, map_smul, hzero, h0]
      simp
    obtain ⟨h1, -⟩ := h2t _ hzs
    have hy0 : (e.symm (e₂ (z, 0))) ∈ e.source := e.map_target h1
    have hcomp : HasFDerivAt (fun q => baryHeight b (e₂ (e₂.symm (e q))) - m)
        (0 : ℂ × ℝ →L[ℝ] ℝ) (e.symm (e₂ (z, 0))) := by
      have h3 := ((hF2.contDiffAt (e₂.open_source.mem_nhds hzs)).differentiableAt
        (by simp)).hasFDerivAt
      have hne2 : DifferentiableAt ℝ (fun q => e₂.symm (e q)) (e.symm (e₂ (z, 0))) := by
        refine DifferentiableAt.comp _ ?_
          ((hed.contDiffAt (e.open_source.mem_nhds hy0)).differentiableAt (by simp))
        rw [e.right_inv h1]
        exact (h2d'.contDiffOn.contDiffAt (e₂.open_target.mem_nhds
          (e₂.map_source hzs))).differentiableAt (by simp)
      rw [← e₂.left_inv hzs] at h3
      have h4 := HasFDerivAt.comp (f := fun q => e₂.symm (e q)) (e.symm (e₂ (z, 0)))
        (by simpa only [e.right_inv h1] using h3) hne2.hasFDerivAt
      rw [e₂.left_inv hzs, show fderiv ℝ (fun p => baryHeight b (e₂ p) - m) (z, 0) = L from rfl,
        hL, ContinuousLinearMap.zero_comp] at h4
      exact h4
    have hsnd : HasFDerivAt (fun q : ℂ × ℝ => baryHeight b (e₂ (e₂.symm (e q))) - m)
        (ContinuousLinearMap.snd ℝ ℂ ℝ) (e.symm (e₂ (z, 0))) := by
      refine hasFDerivAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hy0, (e.continuousAt hy0).eventually_mem
        (e₂.open_target.mem_nhds (by rw [e.right_inv h1]; exact e₂.map_source hzs))] with q hq hq'
      rw [e₂.right_inv hq', heH q hq]
      ring
    have := congrArg (· ((0 : ℂ), (1 : ℝ))) (hcomp.unique hsnd)
    simp at this
  obtain ⟨δ, hδ, hbox⟩ : ∃ δ > (0 : ℝ), ball (0 : ℂ) (1 + δ) ×ˢ Ioo (-δ) δ ⊆
      e₂.source ∩ (fun p => fderiv ℝ (fun q => baryHeight b (e₂ q) - m) p (0, 1)) ⁻¹' {0}ᶜ := by
    have hopen := ((hF2.continuousOn_fderiv_of_isOpen e₂.open_source (by simp)).clm_apply
      (continuousOn_const (c := ((0 : ℂ), (1 : ℝ))))).isOpen_inter_preimage e₂.open_source
      (isOpen_compl_singleton (x := (0 : ℝ)))
    obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open hopen
      fun p hp => ⟨h2s hp, by
        obtain ⟨hz, hp2⟩ := hp
        obtain ⟨z, t⟩ := p
        obtain rfl : t = 0 := hp2
        exact hd2 z (mem_closedBall_zero_iff.1 hz)⟩
    refine ⟨δ, hδ, fun p hp => hsub (mem_thickening_iff.2 ?_)⟩
    refine ⟨((max 1 ‖p.1‖)⁻¹ • p.1, 0), ⟨mem_closedBall_zero_iff.2 ?_, rfl⟩, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right _ _
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa [abs_lt] using hp.2⟩
      have hlt := mem_ball_zero_iff.1 hp.1
      have hpos' : (0 : ℝ) < max 1 ‖p.1‖ := by positivity
      have hle1 : (max 1 ‖p.1‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      have h1 : p.1 - (max 1 ‖p.1‖)⁻¹ • p.1 = (1 - (max 1 ‖p.1‖)⁻¹) • p.1 := by
        rw [sub_smul, one_smul]
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by linarith)]
      rcases le_total ‖p.1‖ 1 with h | h
      · rw [max_eq_left h]
        simpa using hδ
      · rw [max_eq_right h, sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        linarith
  obtain ⟨Q, hQs, hQ, hQd⟩ := exists_verticalChart (isOpen_ball.prod isOpen_Ioo)
    (hF2.mono fun p hp => (hbox hp).1) (fun w t t' ht ht' s hs =>
      ⟨ht.1, ht.2.1.trans_le hs.1, hs.2.trans_lt ht'.2.2⟩) fun p hp => (hbox hp).2
  let e₃ := Q.symm.trans e₂
  have hp1 : ∀ p ∈ e₃.source, (Q.symm p).1 = p.1 ∧ e₂ (Q.symm p) = e₃ p ∧
      baryHeight b (e₃ p) = m + p.2 := fun p hp => by
    have h1 := Q.right_inv hp.1
    rw [hQ] at h1
    refine ⟨(Prod.ext_iff.1 h1).1, rfl, ?_⟩
    show baryHeight b (e₂ (Q.symm p)) = m + p.2
    linarith [show baryHeight b (e₂ (Q.symm p)) - m = p.2 from (Prod.ext_iff.1 h1).2]
  refine ⟨i, hi, σ, hσ, e₃, ⟨?_, ?_, ?_, ?_, ?_⟩, fun p hp => (hp1 p hp).2.2, ?_, ?_⟩
  · exact h2d.comp (hQd.contMDiffOn.mono fun p hp => hp.1) fun p hp => hp.2
  · have hQc : ContDiffOn ℝ ∞ (Q : ℂ × ℝ → ℂ × ℝ) Q.source :=
      (contDiffOn_fst.prodMk (hF2.mono fun p hp => (hbox (hQs ▸ hp)).1)).congr fun p _ => hQ p
    exact hQc.contMDiffOn.comp (h2d'.mono fun y hy => hy.1) fun y hy => hy.2
  · rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    have hmem : ((z, (0 : ℝ)) : ℂ × ℝ) ∈ ball (0 : ℂ) (1 + δ) ×ˢ Ioo (-δ) δ :=
      ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hz]), by linarith, hδ⟩
    have hQz : Q (z, 0) = (z, 0) := by
      rw [hQ, (hlev _ (hbox hmem).1).2 rfl]
    refine ⟨hQz ▸ Q.map_source (hQs.symm ▸ hmem), ?_⟩
    show Q.symm (z, 0) ∈ e₂.source
    rw [← hQz, Q.left_inv (hQs.symm ▸ hmem)]
    exact (hbox hmem).1
  · intro p hp
    obtain ⟨h1, -⟩ := hp1 p hp
    rw [← h1]
    exact (h2sign _ hp.2).1
  · intro p hp
    obtain ⟨h1, -⟩ := hp1 p hp
    rw [← h1]
    exact (h2sign _ hp.2).2
  · intro y hy
    exact heΔ (e₂.right_inv hy.1 ▸ (h2t _ (e₂.map_target hy.1)).1)
  · intro k hk hki
    exact disjoint_left.2 fun y hy hy0 => ((e₂.right_inv hy.1 ▸ (h2t _ (e₂.map_target hy.1)).2 :
      y ∈ G)) k hk hki hy0

end Canon.Chartwise

end
