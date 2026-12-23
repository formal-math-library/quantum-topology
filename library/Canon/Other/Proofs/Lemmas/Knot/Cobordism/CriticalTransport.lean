import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Collar
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# Critical points under changes of time

A stretch of a cobordism between two slices has no critical points at its ends, and its critical
points, their kinds included, do not see the rest of the cobordism and go along with increasing
affine changes of time.

## Main results

* `LinkCobordism.IsSliceAt.not_isCriticalPoint`;
* `LinkCobordism.isCriticalPoint_retime_iff`, `LinkCobordism.HasOneCriticalPointOver.retime`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ M₀ M₁ L L' : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism M₀ M₁}
  {a b α β : ℝ}

/-- On a slice the time is stationary nowhere. -/
theorem IsSliceAt.not_isCriticalPoint {p : SpaceTime} (h : T.IsSliceAt p.2 L) :
    ¬ T.IsCriticalPoint p := fun hc => by
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (h.1.subset (show p.1 ∈ {x | (x, p.2) ∈ T.carrier} from hc.1))
  obtain ⟨w, hw, hpos⟩ := h.2 i s
  rw [show ((L.curve i s, p.2) : SpaceTime) = p from Prod.ext hs rfl] at hpos
  exact hw.ne' (hc.2 w (mem_tangentSpan_of_isPositiveFrame T hpos).1)

/-- The change of time by `t ↦ α * t + β` as a bijection of space-time. -/
private def retimeEquiv (hα : α ≠ 0) (β : ℝ) : SpaceTime ≃ SpaceTime where
  toFun p := (p.1, α * p.2 + β)
  invFun p := (p.1, (p.2 - β) / α)
  left_inv p := Prod.ext rfl (by field_simp; ring)
  right_inv p := Prod.ext rfl (by field_simp; ring)

variable (hα : 0 < α)
  (hmem : ∀ x, ∀ t ∈ Icc a b, (x, α * t + β) ∈ T'.carrier ↔ (x, t) ∈ T.carrier)
include hα hmem

private theorem inter_eq :
    T'.carrier ∩ {q | q.2 ∈ Ioo (α * a + β) (α * b + β)} =
      retimeEquiv hα.ne' β '' T.carrier ∩ {q | q.2 ∈ Ioo (α * a + β) (α * b + β)} := by
  refine Set.ext fun q => and_congr_left fun hq => ?_
  have ht : (q.2 - β) / α ∈ Icc a b :=
    ⟨(le_div_iff₀ hα).2 (by linarith [hq.1]), (div_le_iff₀ hα).2 (by linarith [hq.2])⟩
  rw [mem_image_equiv]
  conv_rhs => rw [show (retimeEquiv hα.ne' β).symm q = (q.1, (q.2 - β) / α) from rfl]
  rw [← hmem q.1 _ ht, show α * ((q.2 - β) / α) + β = q.2 by field_simp; ring]

/-- At inner times the critical points are the same. -/
theorem isCriticalPoint_retime_iff {p : SpaceTime} (hp : p.2 ∈ Ioo a b) :
    T'.IsCriticalPoint (p.1, α * p.2 + β) ↔ T.IsCriticalPoint p := by
  set e := retimeEquiv hα.ne' β
  have hcd : ContDiff ℝ ∞ e := contDiff_fst.prodMk (by fun_prop)
  have hcd' : ContDiff ℝ ∞ e.symm := contDiff_fst.prodMk (by fun_prop)
  have hU : IsOpen {q : SpaceTime | q.2 ∈ Ioo (α * a + β) (α * b + β)} :=
    isOpen_Ioo.preimage continuous_snd
  have hpU : (e p).2 ∈ Ioo (α * a + β) (α * b + β) :=
    ⟨show α * a + β < α * p.2 + β by nlinarith [hp.1],
      show α * p.2 + β < α * b + β by nlinarith [hp.2]⟩
  have hd : ∀ v, fderiv ℝ e.symm (e p) v = (v.1, v.2 / α) := fun v => by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := e p)).prodMk
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := e p)).sub_const β).mul_const α⁻¹)
    rw [show (⇑e.symm : SpaceTime → SpaceTime) = fun q => (q.1, (q.2 - β) * α⁻¹) from
      funext fun q => rfl, h.fderiv]
    simp [div_eq_inv_mul]
  change e p ∈ T'.carrier ∧ _ ↔ _
  refine and_congr ((hmem p.1 p.2 (Ioo_subset_Icc_self hp)).trans Iff.rfl) ?_
  rw [show tangentSpan T'.carrier (p.1, α * p.2 + β) = tangentSpan (e '' T.carrier) (e p) from
    tangentSpan_congr_open hU hpU (inter_eq hα hmem)]
  refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · have h1 := h (v.1, α * v.2) ((mem_tangentSpan_image_iff (hcd.differentiable (by simp))
      (hcd'.differentiable (by simp))).2 (by
        rw [hd, e.symm_apply_apply]
        simpa [hα.ne'] using hv))
    simpa [hα.ne'] using h1
  · have h1 := (mem_tangentSpan_image_iff (hcd.differentiable (by simp))
      (hcd'.differentiable (by simp))).1 hv
    rw [hd, e.symm_apply_apply] at h1
    simpa [hα.ne'] using h _ h1

/-- A single critical point stays one, and the only one between the ends. -/
theorem HasOneCriticalPointOver.retime (ha : T.IsSliceAt a L) (hb : T.IsSliceAt b L')
    (ha' : T'.IsSliceAt (α * a + β) L) (hb' : T'.IsSliceAt (α * b + β) L')
    {centre : ℝ × ℝ} {radius : ℝ} (h : T.HasOneCriticalPointOver a b centre radius) :
    T'.HasOneCriticalPointOver (α * a + β) (α * b + β) centre radius := by
  obtain ⟨p, ⟨hc, -, f, hf, hfp, hinj, hfT, hhess⟩, hd, hpt, huniq⟩ := h
  have hp : p.2 ∈ Ioo a b :=
    ⟨hpt.1.lt_of_ne fun e => (e ▸ ha).not_isCriticalPoint hc,
      hpt.2.lt_of_ne fun e => (e ▸ hb).not_isCriticalPoint hc⟩
  have h01 : α * a + β < α * p.2 + β ∧ α * p.2 + β < α * b + β :=
    ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩
  have hc' := (isCriticalPoint_retime_iff hα hmem hp).2 hc
  have hslab := T'.mem_slab _ hc'.1
  have hint : α * p.2 + β ∈ Ioo (0 : ℝ) 1 :=
    ⟨hslab.1.lt_of_ne fun e => IsSliceAt.not_isCriticalPoint (L := M₀)
      (show T'.IsSliceAt (α * p.2 + β) M₀ from (show (0 : ℝ) = α * p.2 + β from e) ▸ T'.slice_zero)
      hc',
    hslab.2.lt_of_ne fun e => IsSliceAt.not_isCriticalPoint (L := M₁)
      (show T'.IsSliceAt (α * p.2 + β) M₁ from (show α * p.2 + β = 1 from e).symm ▸ T'.slice_one)
      hc'⟩
  set g : ℝ × ℝ → SpaceTime := fun y => ((f y).1, α * (f y).2 + β)
  have hg : ContDiffAt ℝ ∞ g 0 :=
    hf.fst.prodMk ((contDiffAt_const.mul hf.snd).add contDiffAt_const)
  refine ⟨(p.1, α * p.2 + β), ⟨hc', hint, g, hg,
    by simp [g, hfp], ?_, ?_, ?_⟩, hd, ⟨h01.1.le, h01.2.le⟩, fun q hq hqd hqt => ?_⟩
  · have hdg : ∀ u, fderiv ℝ g 0 u = ((fderiv ℝ f 0 u).1, α * (fderiv ℝ f 0 u).2) := fun u => by
      have h1 := (hf.differentiableAt (by simp)).hasFDerivAt
      have h := h1.fst.prodMk ((h1.snd.const_mul α).add_const β)
      rw [h.fderiv]
      simp
    intro u v huv
    rw [hdg, hdg, Prod.mk.injEq] at huv
    exact hinj (Prod.ext huv.1 (mul_left_cancel₀ hα.ne' huv.2))
  · have hev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), (f y).2 ∈ Ioo a b :=
      hf.continuousAt.snd.eventually (isOpen_Ioo.mem_nhds
        (show (f 0).2 ∈ Ioo a b by rw [hfp]; exact hp))
    filter_upwards [hfT, hev] with y hy hy'
    exact (hmem _ _ (Ioo_subset_Icc_self hy')).2 hy
  · have := invertibleOfNonzero hα.ne'
    have e : (fderiv ℝ fun y => (g y).2) = α • fderiv ℝ (fun y => (f y).2) :=
      funext fun y => by
        show fderiv ℝ (fun y => α * (f y).2 + β) y = _
        rw [fderiv_add_const]
        exact fderiv_const_smul_of_invertible (𝕜 := ℝ) (f := fun y => (f y).2) (x := y) α
    have hd2 : DifferentiableAt ℝ (fderiv ℝ fun y => (f y).2) 0 :=
      (hf.snd.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
    rw [e, (hd2.hasFDerivAt.const_smul α).fderiv]
    exact fun u v huv => hhess (smul_right_injective _ hα.ne' huv)
  · have hq2 : q.2 ∈ Ioo (α * a + β) (α * b + β) :=
      ⟨hqt.1.lt_of_ne fun e => (e ▸ ha').not_isCriticalPoint hq,
        hqt.2.lt_of_ne fun e => (e ▸ hb').not_isCriticalPoint hq⟩
    have ht : (q.2 - β) / α ∈ Ioo a b :=
      ⟨(lt_div_iff₀ hα).2 (by linarith [hq2.1]), (div_lt_iff₀ hα).2 (by linarith [hq2.2])⟩
    have e : α * ((q.2 - β) / α) + β = q.2 := by field_simp; ring
    have hq' : T.IsCriticalPoint (q.1, (q.2 - β) / α) :=
      (isCriticalPoint_retime_iff hα hmem ht).1 (by simpa only [e] using hq)
    rw [← huniq _ hq' hqd (Ioo_subset_Icc_self ht)]
    exact Prod.ext rfl e.symm

/-- A critical point that is no extremum of the time stays none. -/
theorem not_isLocalExtrOn_retime {p : SpaceTime} (hp : p.2 ∈ Ioo a b)
    (h : ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T.carrier p) :
    ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T'.carrier (p.1, α * p.2 + β) := by
  intro h'
  refine h ?_
  have ht : Tendsto (fun q : SpaceTime => ((q.1, α * q.2 + β) : SpaceTime)) (𝓝[T.carrier] p)
      (𝓝[T'.carrier] (p.1, α * p.2 + β)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) p).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp)] with q hq hq'
    exact (hmem _ _ (Ioo_subset_Icc_self hq')).2 hq
  rcases h' with h' | h'
  · exact .inl ((ht.eventually h').mono fun q hq => le_of_mul_le_mul_left
      (by linarith [show α * p.2 + β ≤ α * q.2 + β from hq]) hα)
  · exact .inr ((ht.eventually h').mono fun q hq => le_of_mul_le_mul_left
      (by linarith [show α * q.2 + β ≤ α * p.2 + β from hq]) hα)

end Canon.LinkCobordism
