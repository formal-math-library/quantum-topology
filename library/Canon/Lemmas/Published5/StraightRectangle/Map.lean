/-
The conformal map of the strip with two marked points onto a straight rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Lemmas.Published5.StraightRectangle.SlownessEnds
import Canon.Published5.HolomorphicRectangle
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The map onto the straight rectangle

## Main results

* `Published5.StraightRectangle.exists_primitive`: the map in the closed strip without the marked
  points.
-/

open scoped ContDiff Real Topology
open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5.StraightRectangle

variable {h : ℝ}

/-- The closed strip with only the part `J` of its left edge. -/
def openEdge (J : Set ℝ) : Set ℂ :=
  {z | z.re ∈ Icc (0 : ℝ) 1 ∧ (z.re = 0 → z.im ∈ J)}

theorem convex_openEdge {J : Set ℝ} (hJ : Convex ℝ J) : Convex ℝ (openEdge J) := by
  intro z hz w hw a b ha hb hab
  have hre : (a • z + b • w).re = a * z.re + b * w.re := by simp
  have him : (a • z + b • w).im = a * z.im + b * w.im := by simp
  refine ⟨by rw [hre]; exact convex_Icc 0 1 hz.1 hw.1 ha hb hab, fun h0 => ?_⟩
  rw [hre] at h0
  rw [him]
  have h1 := mul_nonneg ha hz.1.1
  have h2 := mul_nonneg hb hw.1.1
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hw.2 (by linarith)
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab
    subst hab
    simpa using hz.2 (by linarith)
  exact hJ (hz.2 ((mul_eq_zero.1 (by linarith : a * z.re = 0)).resolve_left ha'.ne'))
    (hw.2 ((mul_eq_zero.1 (by linarith : b * w.re = 0)).resolve_left hb'.ne')) ha hb hab

/-- **The map.**  In the closed strip without the marked points the inverse of the slowness has a
primitive. -/
theorem exists_primitive (hh : 0 < h) : ∃ m : ℂ → ℂ, ∀ p ∈ strip \ {(0, 0), (0, h)},
    HasDerivWithinAt m (-I * (slowness h (pt p))⁻¹) {z | z.re ∈ Icc (0 : ℝ) 1} (pt p) := by
  set f : ℂ → ℂ := fun z => -I * (slowness h z)⁻¹ with hf
  set Ω : ℂ → ℂ →L[ℂ] ℂ := fun z => ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1 (f z) with hΩ
  refine ⟨fun z => ∫ᶜ x in .segment (1 / 2 : ℂ) z, Ω x, fun p hp => ?_⟩
  have key : ∀ J : Set ℝ, Convex ℝ J → IsOpen J → (0 : ℝ) ∉ J → h ∉ J → (p.1 = 0 → p.2 ∈ J) →
      HasDerivWithinAt (fun z => ∫ᶜ x in .segment (1 / 2 : ℂ) z, Ω x) (f (pt p))
        {z | z.re ∈ Icc (0 : ℝ) 1} (pt p) := by
    intro J hJ hJo h0 h1 hpJ
    have hmem : pt p ∈ openEdge J := ⟨by simpa [pt_eq] using hp.1.1, by simpa [pt_eq] using hpJ⟩
    have hd : ∀ z ∈ openEdge J, HasDerivAt f (deriv f z) z := fun z hz => by
      have hz' : equivRealProdCLM z ∈ strip \ {(0, 0), (0, h)} := by
        refine ⟨⟨hz.1, mem_univ _⟩, ?_⟩
        rw [equivRealProdCLM_apply, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq]
        rintro (e | e)
        · exact h0 (e.2 ▸ hz.2 e.1)
        · exact h1 (e.2 ▸ hz.2 e.1)
      have h2 := analyticAt_slowness hz'
      rw [pt, ContinuousLinearEquiv.symm_apply_apply] at h2
      exact ((h2.differentiableAt.inv (slowness_ne_zero h z)).const_mul (-I)).hasDerivAt
    have hcx := convex_openEdge hJ
    have h3 : HasFDerivWithinAt (fun z => ∫ᶜ x in .segment (1 / 2 : ℂ) z, Ω x) (Ω (pt p))
        (openEdge J) (pt p) := by
      refine hcx.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
        (fun z hz => (ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1).hasFDerivAt.comp_hasDerivWithinAt z
          (hd z hz).hasDerivWithinAt |>.restrictScalars ℝ) (fun z _ x _ y _ => by simp; ring)
        ⟨by norm_num, fun h => by norm_num at h⟩ hmem
    have h4 := h3.hasDerivWithinAt.congr_deriv (show Ω (pt p) 1 = f (pt p) by simp [hΩ])
    refine h4.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨{z | z.re ≠ 0} ∪ {z | z.im ∈ J},
      (isOpen_ne.preimage continuous_re).union (hJo.preimage continuous_im), ?_, fun z hz =>
        ⟨hz.2, fun h0 => hz.1.resolve_left (not_not.2 h0)⟩⟩)
    exact or_iff_not_imp_left.2 fun h0 => hmem.2 (not_not.1 h0)
  have h0 : p.1 = 0 → p.2 ≠ 0 ∧ p.2 ≠ h := fun e =>
    ⟨fun e' => hp.2 (Or.inl (Prod.ext e e')), fun e' => hp.2 (Or.inr (Prod.ext e e'))⟩
  rcases lt_or_ge p.2 0 with h1 | h1
  · exact key (Iio 0) (convex_Iio 0) isOpen_Iio self_notMem_Iio hh.not_gt fun _ => h1
  rcases lt_or_ge h p.2 with h2 | h2
  · exact key (Ioi h) (convex_Ioi h) isOpen_Ioi hh.not_gt self_notMem_Ioi fun _ => h2
  · exact key (Ioo 0 h) (convex_Ioo 0 h) isOpen_Ioo (fun h => lt_irrefl _ h.1)
      (fun h => lt_irrefl _ h.2) fun e => ⟨h1.lt_of_ne (h0 e).1.symm, h2.lt_of_ne (h0 e).2⟩

/-- The differential of a holomorphic function with the derivative `c`, in coordinates. -/
def dz : ℂ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ ℂ).flip equivRealProdCLM.symm).comp
    (ContinuousLinearMap.mul ℝ ℂ)

@[simp]
theorem dz_apply (c : ℂ) (v : ℝ × ℝ) : dz c v = c * pt v := rfl

/-- The differential of a holomorphic function, in coordinates. -/
theorem hasFDerivWithinAt_comp_pt {f : ℂ → ℂ} {c : ℂ} {p : ℝ × ℝ} (hf : HasDerivAt f c (pt p)) :
    HasFDerivWithinAt (fun p => f (pt p)) (dz c) strip p :=
  ((hf.hasFDerivAt.restrictScalars ℝ).comp p
    equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ => mul_comm _ _) |>.hasFDerivWithinAt

/-- The chain rule at a marked point. -/
theorem hasFDerivWithinAt_comp_cornerPoint {f : ℝ × ℝ → ℂ} {c : ℂ} {k : ℝ} {q : ℝ × ℝ}
    (hq0 : q.2 < 0)
    (hf : HasFDerivWithinAt f (dz c) strip (cornerPoint q + (0, k))) :
    HasFDerivWithinAt (fun q => f (cornerPoint q + (0, k))) (dz (c * cornerDerivative q)) strip
      q := by
  have h1 : HasFDerivWithinAt (fun q => cornerPoint q + ((0 : ℝ), k)) _ (strip ∩ {q | q.2 < 0}) q :=
    ((hasFDerivAt_cornerPoint hq0).add_const _).hasFDerivWithinAt
  have h2 := hf.comp q h1 fun q' hq' => by
    obtain ⟨hm, -⟩ := (cornerPoint_mem hq'.1 hq'.2).1
    exact ⟨by simpa using hm.1, mem_univ _⟩
  refine (h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.preimage continuous_snd).mem_nhds hq0)))
  show c * equivRealProdCLM.symm (equivRealProdCLM (pt v * cornerDerivative q)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, dz_apply]
  ring

/-- A function along an interval whose velocity is real has a constant imaginary part, and one whose
velocity is imaginary a constant real part. -/
theorem exists_eq_of_velocity {J : Set ℝ} (hJ : IsOpen J) (hJ' : IsPreconnected J) {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ J, HasDerivAt g (g' t) t) (L : ℂ →L[ℝ] ℝ) (hL : ∀ t ∈ J, L (g' t) = 0) :
    ∃ a, ∀ t ∈ J, L (g t) = a := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, h0⟩
  · exact ⟨0, fun t ht => ht.elim⟩
  have hd : ∀ t ∈ J, HasDerivAt (fun t => L (g t)) 0 t := fun t ht =>
    (L.hasFDerivAt.comp_hasDerivAt t (hg t ht)).congr_deriv (hL t ht)
  exact ⟨L (g t₀), fun t ht => hJ.is_const_of_deriv_eq_zero hJ'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv) ht
      h0⟩

/-- The strip without the marked points has unique derivatives. -/
theorem uniqueDiffOn_marked (h : ℝ) : UniqueDiffOn ℝ (strip \ {(0, 0), (0, h)}) :=
  uniqueDiffOn_strip.inter (toFinite _).isClosed.isOpen_compl

/-- The slowness is smooth in the closed strip without the marked points. -/
theorem contDiffOn_slowness (h : ℝ) :
    ContDiffOn ℝ ∞ (fun p => slowness h (pt p)) (strip \ {(0, 0), (0, h)}) := fun p hp =>
  ((analyticAt_slowness hp).contDiffAt.restrict_scalars ℝ |>.comp p
    equivRealProdCLM.symm.contDiff.contDiffAt).contDiffWithinAt

/-- Off the marked points the weights of the operator of the rectangle are positive. -/
theorem weights_pos {p : ℝ × ℝ} (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    0 < triangleWeight (p - (0, h)) * triangleWeight p :=
  mul_pos (triangleWeight_pos fun e => hp.2 (Or.inr (sub_eq_zero.1 e)))
    (triangleWeight_pos fun e => hp.2 (Or.inl e))

/-- Off the marked points the weights are smooth. -/
theorem contDiffOn_weights (h : ℝ) : ContDiffOn ℝ ∞
    (fun p => triangleWeight (p - (0, h)) * triangleWeight p) (strip \ {(0, 0), (0, h)}) :=
  fun p hp => by
    have h1 : p - (0, h) ≠ 0 := fun e => hp.2 (Or.inr (sub_eq_zero.1 e))
    exact (((contDiffAt_triangleWeight h1).comp p (contDiffAt_id.sub contDiffAt_const)).mul
      (contDiffAt_triangleWeight fun e => hp.2 (Or.inl e))).contDiffWithinAt

/-- The map is smooth. -/
theorem contDiffOn_map {m : ℝ × ℝ → ℂ} (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
    HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) :
    ContDiffOn ℝ ∞ m (strip \ {(0, 0), (0, h)}) := by
  have hd := fun p hp => (hm p hp).mono (sdiff_subset (t := {(0, 0), (0, h)}))
  refine (contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_marked h)).2
    ⟨fun p hp => (hd p hp).differentiableWithinAt, ?_⟩
  exact (dz.contDiff.comp_contDiffOn (contDiffOn_const.mul ((contDiffOn_slowness h).inv
    fun p _ => slowness_ne_zero h _))).congr fun p hp =>
      (hd p hp).fderivWithin (uniqueDiffOn_marked h p hp)

/-- The velocity of the map in the time. -/
theorem hasDerivAt_time {m : ℝ × ℝ → ℂ} (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
    HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) {s t : ℝ}
    (hp : (s, t) ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}) :
    HasDerivAt (fun t => m (s, t)) (slowness h (pt (s, t)))⁻¹ t := by
  have h1 : HasDerivWithinAt (fun x : ℝ => (s, x)) ((0 : ℝ), (1 : ℝ)) univ t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t) |>.hasDerivWithinAt
  refine (hasDerivWithinAt_univ.1 ((hm _ hp).comp_hasDerivWithinAt t h1 fun x _ =>
    ⟨hp.1.1, mem_univ _⟩)).congr_deriv ?_
  simp [pt_eq]
  linear_combination (-(slowness h _)⁻¹) * I_sq

/-- The points of the edges. -/
theorem edge_mem (t : ℝ) : (1, t) ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)} ∧
    (t ≠ 0 → t ≠ h → (0, t) ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}) := by
  refine ⟨⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun e => ?_⟩, fun h1 h2 =>
    ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, fun e => ?_⟩⟩ <;>
    rw [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at e
  · exact e.elim (fun e => one_ne_zero e.1) fun e => one_ne_zero e.1
  · exact e.elim (fun e => h1 e.2) fun e => h2 e.2

/-- The map in the coordinates of the strip: its differential, and its edges, which are straight. -/
theorem exists_map_edges (hh : 0 < h) : ∃ (m : ℝ × ℝ → ℂ) (a b a' b' : ℝ),
    (∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) ∧
    (∀ t : ℝ, (m (1, t)).im = a ∧ (t < 0 → (m (0, t)).re = b) ∧
      (0 < t → t < h → (m (0, t)).im = a') ∧ (h < t → (m (0, t)).re = b')) := by
  obtain ⟨m, hm⟩ := exists_primitive hh
  have hd : ∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt (fun p => m (pt p)) (dz (-I * (slowness h (pt p))⁻¹)) strip p := by
    intro p hp
    have h1 := (hm p hp).hasFDerivWithinAt.restrictScalars ℝ
    refine (h1.comp p equivRealProdCLM.symm.hasFDerivWithinAt fun q hq => ?_).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    · simpa [pt_eq] using hq.1
    · simp [mul_comm]
  obtain ⟨a, ha⟩ := exists_eq_of_velocity isOpen_univ isPreconnected_univ
    (fun t _ => hasDerivAt_time hd (edge_mem t).1) imCLM fun t _ => by
      obtain ⟨r, -, e⟩ := exists_slowness_right h t
      rw [e, ← ofReal_inv]
      exact ofReal_im r⁻¹
  obtain ⟨b, hb⟩ := exists_eq_of_velocity isOpen_Iio isPreconnected_Iio
    (fun t (h1 : t < 0) => hasDerivAt_time hd ((edge_mem t).2 h1.ne (h1.trans hh).ne)) reCLM
      fun t h1 => by
      obtain ⟨r, -, e⟩ := (exists_slowness_left hh t).2.2 h1
      rw [e]
      simp
  obtain ⟨a', ha'⟩ := exists_eq_of_velocity isOpen_Ioo isPreconnected_Ioo
    (fun t (h1 : t ∈ Ioo 0 h) => hasDerivAt_time hd ((edge_mem t).2 h1.1.ne' h1.2.ne)) imCLM
      fun t h1 => by
      obtain ⟨r, -, e⟩ := (exists_slowness_left hh t).1 h1.1 h1.2
      rw [e, ← ofReal_inv]
      exact ofReal_im r⁻¹
  obtain ⟨b', hb'⟩ := exists_eq_of_velocity isOpen_Ioi isPreconnected_Ioi
    (fun t (h1 : h < t) => hasDerivAt_time hd ((edge_mem t).2 (hh.trans h1).ne' h1.ne')) reCLM
      fun t h1 => by
      obtain ⟨r, -, e⟩ := (exists_slowness_left hh t).2.1 h1
      rw [e]
      simp
  exact ⟨_, a, b, a', b', hd, fun t =>
    ⟨ha t (mem_univ _), hb t, fun h1 h2 => ha' t ⟨h1, h2⟩, hb' t⟩⟩

/-- The map has limits at the four vertices. -/
theorem exists_vertices (hh : 0 < h) {m : ℝ × ℝ → ℂ} (hm : ∀ p ∈ strip \ {(0, 0), (0, h)},
    HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) :
    (∀ σ : ℤˣ, ∃ x, EndLimit m (fun _ => x) σ) ∧ ∀ k, k = 0 ∨ k = h →
      ∃ x, EndLimit (fun q => m (cornerPoint q + (0, k))) (fun _ => x) (-1) := by
  have hdz : ContDiff ℝ ∞ fun c : ℂ => dz (-I * c) :=
    dz.contDiff.comp (contDiff_const.mul contDiff_id)
  refine ⟨fun σ => ?_, fun k hk => ?_⟩
  · refine exists_endLimit_of_fderivWithin (T₀ := |h| + 1) (fun p hp ht => hm p ⟨hp, fun e => ?_⟩)
      (((endLimit_velocity h σ).comp_contDiff hdz).congr_limit fun s _ => by simp)
    rw [mem_insert_iff, mem_singleton_iff] at e
    have := neg_abs_le h
    have := le_abs_self h
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases e with e | e <;>
      simp [e] at ht <;> linarith
  · obtain ⟨T, hT1, hT⟩ := exists_corner_mem hh hk
    refine exists_endLimit_of_fderivWithin (T₀ := T) (fun q hq ht => ?_)
      (((endLimit_velocity_corner hh hk).comp_contDiff hdz).congr_limit fun s _ => by simp)
    obtain ⟨h1, h2⟩ := hT q hq (by simpa using ht)
    rw [← mul_assoc]
    exact hasFDerivWithinAt_comp_cornerPoint h1 (hm _ h2)

end Published5.StraightRectangle

end
