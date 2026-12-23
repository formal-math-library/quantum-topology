import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.TorusModel

/-!
# Lifting the upper handlebody over the handle of a stabilisation

Raising the points of a chart vertically, by a height of compact support, carries the old upper
handlebody into the new one. On the surface off the strip joining the two feet the segments stay
in the new handlebody, so there the loops of the two handlebodies correspond.

## Main definitions

* `Canon.CassonHeegaard.StabilisedModel.footStrip`

## Main results

* `Canon.CassonHeegaard.StabilisedModel.torusMap_notMem_footStrip`
* `Canon.CassonHeegaard.IsHandleChart.exists_upperHom`
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold ContDiff unitInterval

namespace Canon.CassonHeegaard

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace StabilisedModel

/-- The strip over the segment between the centres of the two feet, as wide as they are. -/
def footStrip : Set E3 := {v | |v 0| ≤ 2 ∧ |v 1| ≤ 1 / 2}

/-- The torus near the puncture keeps away from the strip. -/
theorem torusMap_notMem_footStrip {z : Circle × Circle} (hz : z ≠ 1)
    (hfar : (z, (0 : ℝ)) ∉ farTorus) : torusMap z ∉ footStrip := by
  rintro ⟨hx, hy⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 9 / 4 ∧
      (Circle.exp v.1, Circle.exp v.2) = z := by
    by_contra! h
    exact hfar ⟨rfl, h⟩
  have hb : ∀ a : ℝ, a ^ 2 ≤ 9 / 4 → 0 < Real.cos a := fun a ha => Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_gt_three], by nlinarith [Real.pi_gt_three]⟩
  have hp := hb v.1 (by nlinarith)
  have hq := hb v.2 (by nlinarith)
  have h₁ := Real.sin_sq_add_cos_sq v.1
  have h₂ := Real.sin_sq_add_cos_sq v.2
  have hd := torusDenom_pos hz
  have hD : torusDenom (Circle.exp v.1, Circle.exp v.2) =
      Real.sqrt (1 + 15 * Real.sin v.1 ^ 2) - Real.cos v.2 := by
    rw [torusDenom_of_nonneg (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; exact hp.le),
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [torusMap_zero, hD, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hx
  rw [torusMap_one, hD, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hy
  rw [hD] at hd
  set S := Real.sqrt (1 + 15 * Real.sin v.1 ^ 2)
  set s := Real.sin v.1
  set q := Real.cos v.2
  have hS : S ^ 2 = 1 + 15 * s ^ 2 := Real.sq_sqrt (by positivity)
  have h15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul,
    abs_of_pos (show (0 : ℝ) < 15 / 2 by norm_num)] at hx
  rw [abs_neg, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul,
    abs_of_pos (show (0 : ℝ) < Real.sqrt 15 / 2 by positivity)] at hy
  have hx' := pow_le_pow_left₀ (by positivity) hx 2
  have hy' := pow_le_pow_left₀ (by positivity) hy 2
  simp only [mul_pow, div_pow, sq_abs, h15] at hx' hy'
  -- the sum of the squares leaves `16 q ≤ S`
  have hsum : 15 / 2 * S * (S - q) ≤ 8 * (S - q) ^ 2 := by
    ring_nf at hx' hy' hS h₂ ⊢
    linarith
  have hq16 : 16 * q ≤ S := by
    have : 15 * S ≤ 16 * (S - q) :=
      le_of_mul_le_mul_right (by linarith [sq (S - q)]) hd
    linarith
  have hS4 : S ≤ 4 := abs_le_of_sq_le_sq' (by nlinarith only [hS, h₁, sq_nonneg (Real.cos v.1)])
    (by norm_num) |>.2
  have hq4 : q ≤ 1 / 4 := by linarith
  have hsb : s ^ 2 ≤ v.1 ^ 2 := sq_le_sq.2 Real.abs_sin_le_abs
  have hb2 : 3 / 2 ≤ v.2 ^ 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := v.2)]
  have hS2 : S ^ 2 ≤ 49 / 4 := by linarith
  have hsin : 15 / 16 ≤ Real.sin v.2 ^ 2 := by nlinarith only [hq4, hq, h₂]
  have hDS : (S - q) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hd.le (by linarith) 2
  linarith

/-- The height by which a point is raised. -/
private def bump (v : E3) : ℝ :=
  max 0 (9 - v 0 ^ 2 - v 1 ^ 2) * max 0 (min 1 (4 - v 2))

/-- The part `r` of the lift. -/
private def lift (r : ℝ) (v : E3) : E3 := v + (r * bump v) • EuclideanSpace.single 2 1

private theorem lift_coord (r : ℝ) (v : E3) :
    lift r v 0 = v 0 ∧ lift r v 1 = v 1 ∧ lift r v 2 = v 2 + r * bump v := by
  simp [lift]

private theorem bump_nonneg (v : E3) : 0 ≤ bump v :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

/-- The full lift carries the upper half space into the upper half of the model. -/
private theorem lift_one_mem_upper {v : E3} (hv : 0 ≤ v 2) : lift 1 v ∈ upper := by
  obtain ⟨h0, h1, h2⟩ := lift_coord 1 v
  have hb := bump_nonneg v
  refine mem_upper_iff.2 ⟨by linarith, ?_⟩
  by_contra! hF
  rw [coreDistSq, h0, h1, h2, one_mul] at hF
  have hs := Real.sq_sqrt (show 0 ≤ v 0 ^ 2 + (v 2 + bump v) ^ 2 by positivity)
  have hρ : Real.sqrt (v 0 ^ 2 + (v 2 + bump v) ^ 2) < 5 / 2 := by nlinarith
  have hxy : v 0 ^ 2 + (v 2 + bump v) ^ 2 < 25 / 4 := by
    nlinarith [Real.sqrt_nonneg (v 0 ^ 2 + (v 2 + bump v) ^ 2)]
  have hz : v 2 + bump v < 5 / 2 := by nlinarith
  have hz2 : 1 ≤ 4 - v 2 := by linarith
  rw [bump, min_eq_left hz2, max_eq_right (zero_le_one' ℝ),
    mul_one] at hz
  nlinarith [le_max_right 0 (9 - v 0 ^ 2 - v 1 ^ 2)]

/-- Off the strip the segments of the lift from the plane stay in the upper half. -/
private theorem lift_mem_upper {v : E3} {r : ℝ} (hr : 0 ≤ r) (h2 : v 2 = 0)
    (hh : v ∉ unknottedHandle) (hs : v ∉ footStrip) : lift r v ∈ upper := by
  obtain ⟨e0, e1, e2⟩ := lift_coord r v
  have hb := mul_nonneg hr (bump_nonneg v)
  refine mem_upper_iff.2 ⟨by linarith, ?_⟩
  rw [coreDistSq, e0, e1, e2, h2, zero_add]
  rw [mem_unknottedHandle_iff, coreDistSq, h2, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
    Real.sqrt_sq_eq_abs, not_and, not_le] at hh
  rw [footStrip, mem_ofPred_eq, not_and_or, not_le, not_le] at hs
  rcases hs with hs | hs
  · have : |v 0| ≤ Real.sqrt (v 0 ^ 2 + (r * bump v) ^ 2) :=
      Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    nlinarith [hh le_rfl]
  · nlinarith [sq_abs (v 1)]

end StabilisedModel

open StabilisedModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : ManifoldOrientation (𝓡 3) M} {U V U' V' : Set M}
  {φ : E3 → M}

namespace IsHandleChart

variable (hφ : IsHandleChart o U V U' V' φ)
include hφ

private theorem exists_lift (hV : IsClosed V) :
    ∃ G : C(I × V, M), (∀ p : V, G (0, p) = p) ∧ (∀ p : V, G (1, p) ∈ V') ∧
      ∀ p : V, (p : M) ∈ U → (∀ v, φ v = p → v ∉ unknottedHandle ∧ v ∉ footStrip) →
        ∀ r, G (r, p) ∈ V' := by
  classical
  set e := hφ.isOpenEmbedding.toOpenPartialHomeomorph φ
  have hval : ∀ v, e.symm (φ v) = v := fun v => e.left_inv (mem_univ v)
  set box : Set E3 := {v | v 0 ^ 2 + v 1 ^ 2 ≤ 9} ∩ {v | 0 ≤ v 2} ∩ {v | v 2 ≤ 4}
  have hboxc : IsCompact box := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall (x := (0 : E3))
      (r := 5)).subset fun v ⟨⟨h01, h2⟩, h4⟩ => mem_closedBall_zero_iff.2 ?_)
    · exact ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (by fun_prop))).inter
        (isClosed_le (by fun_prop) continuous_const)
    · simp only [mem_ofPred_eq] at h01 h2 h4
      nlinarith [norm_sq_eq v, norm_nonneg v]
  have hK : IsClosed (φ '' box) := (hboxc.image hφ.isOpenEmbedding.continuous).isClosed
  have hout : ∀ v, φ v ∈ V → v ∉ box → bump v = 0 := fun v hv hn => by
    have h2 : 0 ≤ v 2 := hφ.preimage_right.le hv
    rw [bump, mul_eq_zero, max_eq_left_iff, max_eq_left_iff, sub_sub, sub_nonpos]
    by_contra! h
    exact hn ⟨⟨h.1.le, h2⟩, show v 2 ≤ 4 by linarith [min_le_right 1 (4 - v 2), h.2]⟩
  let G : I × V → M := fun q =>
    if (q.2 : M) ∈ range φ then φ (lift q.1 (e.symm q.2)) else q.2
  have hGφ : ∀ (r : I) (p : V) (v : E3), φ v = p → G (r, p) = φ (lift r v) := fun r p v h => by
    simp only [G, if_pos (show (p : M) ∈ range φ from ⟨v, h⟩)]
    rw [← h, hval]
  have hGout : ∀ (r : I) (p : V), (p : M) ∉ range φ → G (r, p) = p := fun r p h => by
    simp only [G, if_neg h]
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun ⟨r, p⟩ => ?_
    have hp : Continuous fun q : I × V => (q.2 : M) := continuous_subtype_val.comp continuous_snd
    by_cases hr : (p : M) ∈ range φ
    · have hA := hφ.isOpenEmbedding.isOpen_range.preimage hp
      refine ContinuousAt.congr ?_
        (Filter.eventuallyEq_of_mem (hA.mem_nhds hr) fun q hq => (if_pos hq).symm)
      have hes : ContinuousAt (fun q : I × V => e.symm q.2) (r, p) :=
        (e.continuousAt_symm (by simpa [e] using hr)).comp hp.continuousAt
      refine hφ.isOpenEmbedding.continuous.continuousAt.comp ?_
      have hl : Continuous fun w : ℝ × E3 => lift w.1 w.2 := by
        unfold lift bump
        fun_prop
      exact hl.continuousAt.comp (ContinuousAt.prodMk (by fun_prop) hes)
    · have hB := hK.isOpen_compl.preimage hp
      refine ContinuousAt.congr hp.continuousAt
        (Filter.eventuallyEq_of_mem (hB.mem_nhds fun h => hr (image_subset_range _ _ h)) ?_)
      rintro ⟨r', p'⟩ hq
      by_cases h' : (p' : M) ∈ range φ
      · obtain ⟨v, hv⟩ := h'
        rw [hGφ r' p' v hv, lift, hout v (hv.symm ▸ p'.2) fun h => hq ⟨v, h, hv⟩]
        simpa using hv.symm
      · exact (hGout r' p' h').symm
  refine ⟨⟨G, hG⟩, fun p => ?_, fun p => ?_, fun p hU hgood r => ?_⟩ <;>
    simp only [ContinuousMap.coe_mk]
  all_goals by_cases hp : (p : M) ∈ range φ
  · obtain ⟨v, hv⟩ := hp
    rw [hGφ 0 p v hv, ← hv]
    simp [lift]
  · exact hGout 0 p hp
  · obtain ⟨v, hv⟩ := hp
    rw [hGφ 1 p v hv]
    exact hφ.preimage_handle_right.ge
      (lift_one_mem_upper (hφ.preimage_right.le (show φ v ∈ V from hv.symm ▸ p.2)))
  · rw [hGout 1 p hp]
    exact (hφ.mem_right_iff hV fun h => hp (image_subset_range _ _ h)).2 p.2
  · obtain ⟨v, hv⟩ := hp
    rw [hGφ r p v hv]
    have h2 : v 2 = 0 := le_antisymm (hφ.preimage_left.le (show φ v ∈ U from hv.symm ▸ hU))
      (hφ.preimage_right.le (show φ v ∈ V from hv.symm ▸ p.2))
    exact hφ.preimage_handle_right.ge (lift_mem_upper r.2.1 h2 (hgood v hv).1 (hgood v hv).2)
  · rw [hGout r p hp]
    exact (hφ.mem_right_iff hV fun h => hp (image_subset_range _ _ h)).2 p.2

/-- There is a map of the group of the old upper handlebody to that of the new one that keeps the
classes of the loops of the surface off the handle and the strip. -/
theorem exists_upperHom (hV : IsClosed V) (x : ↥(U' ∩ V')) (x' : ↥(U ∩ V))
    (hx : (x : M) = x') (hgood : ∀ v, φ v = (x : M) → v ∉ unknottedHandle ∧ v ∉ footStrip) :
    ∃ j : FundamentalGroup ↥V (inclusion inter_subset_right x') →*
        FundamentalGroup ↥V' (inclusion inter_subset_right x),
      ∀ (c : Path x x) (c' : Path x' x'), (∀ t, (c t : M) = c' t) →
        (∀ t v, φ v = (c t : M) → v ∉ unknottedHandle ∧ v ∉ footStrip) →
        j (FundamentalGroup.map
            ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x'
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c'))) =
          FundamentalGroup.map
            ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) := by
  obtain ⟨G, hG0, hG1, hGgood⟩ := hφ.exists_lift hV
  obtain ⟨m, hm'⟩ := x'
  obtain ⟨m₀, hm⟩ := x
  obtain rfl : m₀ = m := hx
  let Z : Type _ := {y : ↥(U ∩ V) // ∀ v, φ v = y → v ∉ unknottedHandle ∧ v ∉ footStrip}
  let ι : C(Z, V) := ⟨fun y => inclusion inter_subset_right y.1,
    (continuous_inclusion inter_subset_right).comp continuous_subtype_val⟩
  let s : C(V, V') := ⟨fun p => ⟨G (1, p), hG1 p⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hseg : ∀ (r : I) (y : Z), G (r, ι y) ∈ V' := fun r y => hGgood (ι y) y.1.2.1 y.2 r
  let f : C(Z, V') := ⟨fun y => ⟨y.1, hG0 (ι y) ▸ hseg 0 y⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let H : f.Homotopy (s.comp ι) :=
    { toFun := fun q => ⟨G (q.1, ι q.2), hseg q.1 q.2⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun y => Subtype.ext (hG0 (ι y))
      map_one_left := fun y => rfl }
  let z₀ : Z := ⟨⟨m₀, hm'⟩, hgood⟩
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt z₀)).symm.toMonoidHom.comp
    (FundamentalGroup.map s (ι z₀)), fun c c' hcc hc => ?_⟩
  let d : Path z₀ z₀ :=
    { toFun := fun t => ⟨c' t, fun v hv => hc t v (hv.trans (hcc t).symm)⟩
      continuous_toFun := c'.continuous.subtype_mk _
      source' := Subtype.ext c'.source
      target' := Subtype.ext c'.target }
  have e : c.map (continuous_inclusion inter_subset_right) = d.map f.continuous :=
    Path.ext (funext fun t => Subtype.ext (hcc t))
  show (FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt z₀)).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (d.map (s.comp ι).continuous))) =
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (c.map (continuous_inclusion inter_subset_right)))
  rw [MulEquiv.symm_apply_eq, e]
  show _ = (CategoryTheory.Iso.conj _) _
  rw [CategoryTheory.Iso.conj_apply, CategoryTheory.Iso.eq_inv_comp]
  exact (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H d)).symm

end IsHandleChart

end Canon.CassonHeegaard

end
