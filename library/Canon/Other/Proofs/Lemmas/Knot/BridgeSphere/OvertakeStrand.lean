import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Crossing
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.GraphLeaf
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.TubeChart

/-!
# The strand rising from a puncture of a leaf

When the knot rises into the clean near side of an outer leaf, the strand from the puncture to
just past the next maximum meets the placed sphere at the puncture only. Round it are coordinates
in which it is vertical, the directed height is the height along it plus a tilt, and the sphere is
a graph over the horizontal plane.

## Main definitions

* `Canon.BridgeSphere.strandColumn`, `Canon.BridgeSphere.strandHeight`,
  `Canon.BridgeSphere.IsStrandChart`.

## Main statements

* `Canon.BridgeSphere.exists_strandChart`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace Manifold
open Set Filter Function Real

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev pr (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The point of the vertical axis at a height. -/
private abbrev axisPt (s : ℝ) : E := !₂[0, 0, s]

/-- The points with foot within `r` of the origin and height in `[l, u]`. -/
def strandColumn (l u r : ℝ) : Set E := {p | ‖foot p‖ ≤ r ∧ p 2 ∈ Icc l u}

lemma isCompact_strandColumn (l u r : ℝ) : IsCompact (strandColumn l u r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le foot.continuous.norm continuous_const).inter
      (isClosed_Icc.preimage (pr 2).continuous)
  · refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : E))
      (r := |r| + |r| + (|l| + |u|))) fun p hp => ?_
    obtain ⟨h1, h2⟩ := hp
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    rw [mem_closedBall_zero_iff]
    have e : ‖p‖ ≤ |p 0| + |p 1| + |p 2| := by
      refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
      rw [← sq, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
    have : |p 2| ≤ |l| + |u| := abs_le.2
      ⟨by linarith [h2.1, neg_abs_le l, abs_nonneg u],
        by linarith [h2.2, le_abs_self u, abs_nonneg l]⟩
    simp [foot] at h1
    linarith [le_abs_self r]

/-- Thin columns are in every neighbourhood of their axis. -/
lemma eventually_strandColumn_subset {U : Set E} (hU : IsOpen U) {l u : ℝ}
    (h : ∀ s ∈ Icc l u, axisPt s ∈ U) : ∀ᶠ r in 𝓝[>] (0 : ℝ), strandColumn l u r ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ :=
    ((isCompact_Icc (a := l) (b := u)).image (f := axisPt) (by fun_prop)).exists_thickening_subset_open
      hU (image_subset_iff.2 h)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with r hr p hp
  refine hsub (Metric.mem_thickening_iff.2 ⟨axisPt (p 2), mem_image_of_mem _ hp.2, ?_⟩)
  have h1 := hp.1
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  simp [foot] at h1
  have e : ‖p - axisPt (p 2)‖ ≤ |p 0| + |p 1| := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    rw [← sq, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), sq_abs (p 0), sq_abs (p 1)]
  rw [dist_eq_norm]
  linarith [hr.2]

/-- The directed height along the strand from the parameter `t` in the sense `ε`. -/
def strandHeight (M : Knot) (φ : AmbientIsotopy) (t ε s : ℝ) : ℝ :=
  directedHeight true φ (M.curve (t + ε * s))

lemma contDiff_strandHeight (M : Knot) (φ : AmbientIsotopy) (t ε : ℝ) :
    ContDiff ℝ ∞ (strandHeight M φ t ε) :=
  (contDiff_directedHeight true φ).comp (M.contDiff_curve.comp (by fun_prop))

/-- A chart along the strand from the puncture at `t` in the sense `ε` to its maximum at `m`: the
strand is the axis, the directed height is the height along it plus `μ` times the first
coordinate and stays between `c` and `0`, within the column of radius `ρ` the placed sphere is
the graph of `P` and holds no critical point, and the placed knot is the axis. -/
structure IsStrandChart (M : Knot) (φ : AmbientIsotopy) (c t ε m δ ρ μ α : ℝ) (Φ : E → E)
    (W : Set E) (P : ℝ × ℝ → ℝ) : Prop where
  sign_sq : ε * ε = 1
  pos : 0 < m
  margin : 0 < δ
  radius : 0 < ρ
  short : m + 6 * δ < 1
  rises : ∀ s ∈ Ico 0 m, 0 < deriv (strandHeight M φ t ε) s
  top : deriv (strandHeight M φ t ε) m = 0
  top_neg : deriv (deriv (strandHeight M φ t ε)) m < 0
  isOpen : IsOpen W
  smooth : ContDiffOn ℝ ∞ Φ W
  injOn : InjOn Φ W
  injective_fderiv : ∀ p ∈ W, Injective (fderiv ℝ Φ p)
  axis : ∀ s ∈ Icc (-(3 * δ)) (m + 3 * δ),
    !₂[0, 0, s] ∈ W ∧ Φ !₂[0, 0, s] = φ.toFun 1 (M.curve (t + ε * s))
  height : ∀ p ∈ W, -‖Φ p‖ ^ 2 = strandHeight M φ t ε (p 2) + μ * p 0
  tilt : μ ≠ 0
  slope_pos : 0 < deriv (strandHeight M φ t ε) 0 * α + μ
  smooth_graph : ContDiff ℝ ∞ P
  graph_zero : P 0 = 0
  fderiv_graph : fderiv ℝ P 0 = α • ContinuousLinearMap.fst ℝ ℝ ℝ
  graph_lt : ∀ y : ℝ × ℝ, ‖y‖ ≤ ρ → |P y| < δ
  column_subset : strandColumn (-(2 * δ)) (m + 2 * δ) ρ ⊆ W
  sphere : ∀ p ∈ strandColumn (-(2 * δ)) (m + 2 * δ) ρ,
    (‖φ.invFun 1 (Φ p)‖ = 1 ↔ p 2 = P (foot p))
  knot : ∀ p ∈ strandColumn (-(2 * δ)) (m + 2 * δ) ρ,
    φ.invFun 1 (Φ p) ∈ range M.curve → foot p = 0
  window : ∀ p ∈ strandColumn (-(2 * δ)) (m + 2 * δ) ρ,
    c < strandHeight M φ t ε (p 2) + μ * p 0 ∧ strandHeight M φ t ε (p 2) + μ * p 0 < 0
  regular : ∀ p ∈ strandColumn (-(2 * δ)) (m + 2 * δ) ρ,
    φ.invFun 1 (Φ p) ∉ sphereCritical (radialHeight φ)

variable {M : Knot} {φ : AmbientIsotopy} {σ m₀ : E} {D : Set E} {t : ℝ}

/-- The strand rises in one sense up to a first maximum less than a turn away. -/
lemma exists_rise (h : IsPosition M φ) (hn : ‖M.curve t‖ = 1) :
    ∃ ε m : ℝ, ε * ε = 1 ∧ m ∈ Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Ico 0 m, 0 < deriv (strandHeight M φ t ε) s) ∧
      deriv (strandHeight M φ t ε) m = 0 ∧ deriv (deriv (strandHeight M φ t ε)) m < 0 := by
  set f := fun u => radialHeight φ (M.curve u) with hf_def
  have hf : ContDiff ℝ ∞ f := (contDiff_radialHeight φ).comp M.contDiff_curve
  have hsimple : HasSimpleCriticalPoints f := by
    rw [hf_def, radialHeight_curve]; exact h.knot.simple
  have hft : deriv f t ≠ 0 := h.deriv_ne_zero t hn
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 0 < ε * -deriv f t := by
    rcases hft.lt_or_gt with h' | h'
    exacts [⟨1, one_mul 1, by linarith⟩, ⟨-1, by norm_num, by linarith⟩]
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
  set Z := strandHeight M φ t ε
  have hZ : ContDiff ℝ ∞ Z := contDiff_strandHeight M φ t ε
  have hZ1 : ∀ s, deriv Z s = ε * -deriv f (t + ε * s) := fun s => by
    have e : Z = fun s => -f (t + ε * s) := by
      funext s; simp [Z, strandHeight, directedHeight, sign, f]
    rw [e]
    exact ((((hf.differentiable (by simp)) _).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_mul ε).const_add t)).fun_neg.congr_deriv (by ring)).deriv
  have hZ2 : ∀ s, deriv Z s = 0 → deriv (deriv Z) s ≠ 0 := fun s hs => by
    have hd : HasDerivAt (fun s => ε * -deriv f (t + ε * s))
        (ε * -(deriv (deriv f) (t + ε * s) * ε)) s :=
      ((((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp) _).hasDerivAt.comp s
        (((hasDerivAt_id' s).const_mul ε).const_add t)).fun_neg.const_mul ε).congr_deriv
          (by simp)
    rw [show deriv Z = fun s => ε * -deriv f (t + ε * s) from funext hZ1, hd.deriv]
    refine mul_ne_zero hε0 (neg_ne_zero.2 (mul_ne_zero (hsimple _ ?_) hε0))
    simpa [hZ1, hε0] using hs
  have h01 : Z 0 = Z 1 := by
    simp only [Z, strandHeight, mul_zero, mul_one, add_zero]
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · rw [M.periodic_curve t]
    · rw [← sub_eq_add_neg, M.periodic_curve.sub_eq t]
  obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero zero_lt_one hZ.continuous.continuousOn h01
  have hdc : Continuous (deriv Z) := hZ.continuous_deriv (by simp)
  obtain ⟨m, ⟨hm, hm0⟩, hmin⟩ := (isCompact_Icc.inter_right
    (isClosed_eq hdc continuous_const) : IsCompact (Icc (0 : ℝ) 1 ∩ {s | deriv Z s = 0})
      ).exists_isMinOn (f := id) ⟨z, Ioo_subset_Icc_self hz, hz0⟩ continuousOn_id
  have hmz : m ≤ z := hmin ⟨Ioo_subset_Icc_self hz, hz0⟩
  have hZ0 : 0 < deriv Z 0 := by simpa [hZ1] using hεt
  have hm1 : 0 < m := hm.1.lt_of_ne fun e => hZ0.ne' (e.symm ▸ hm0)
  have hrise : ∀ s ∈ Ico 0 m, 0 < deriv Z s := fun s hs =>
    pos_of_isPreconnected isPreconnected_Ico hdc.continuousOn
      (fun w hw e => (not_le.2 hw.2) (hmin ⟨⟨hw.1, hw.2.le.trans hm.2⟩, e⟩))
      (left_mem_Ico.2 hm1) hs hZ0
  refine ⟨ε, m, hε, ⟨hm1, hmz.trans_lt hz.2⟩, hrise, hm0,
    (hZ2 m hm0).lt_or_gt.resolve_right fun hpos => ?_⟩
  have hs := (((contDiff_infty_iff_deriv.1 hZ).2.differentiable (by simp) m).hasDerivAt
    |>.tendsto_slope).eventually (lt_mem_nhds hpos)
  obtain ⟨s, hs, hs'⟩ := ((hs.filter_mono (nhdsWithin_mono m
    (show Iio m ⊆ {m}ᶜ from fun w hw => (mem_Iio.1 hw).ne))).and
    (Ioo_mem_nhdsLT hm1)).exists
  rw [slope_def_field, show deriv Z m = 0 from hm0, sub_zero] at hs
  have := hrise s ⟨hs'.1.le, hs'.2⟩
  have := div_neg_of_pos_of_neg this (sub_neg.2 hs'.2)
  linarith

/-- A chart along a strand whose coordinates are adapted to the sphere at the puncture. -/
lemma exists_adaptedChart (h : IsPosition M φ)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0) (hn : ‖M.curve t‖ = 1)
    {ε m δ : ℝ} (hε : ε * ε = 1) (hm : 0 < m) (hδ : 0 < δ) (hshort : m + 6 * δ < 1)
    (honly : ∀ s ∈ Icc (-(3 * δ)) (m + 3 * δ),
      deriv (strandHeight M φ t ε) s = 0 ↔ s = m) :
    ∃ (Φ : E → E) (W : Set E) (μ α b : ℝ), IsOpen W ∧ ContDiffOn ℝ ∞ Φ W ∧ InjOn Φ W ∧
      (∀ p ∈ W, Injective (fderiv ℝ Φ p)) ∧
      (∀ s ∈ Icc (-(3 * δ)) (m + 3 * δ),
        axisPt s ∈ W ∧ Φ (axisPt s) = φ.toFun 1 (M.curve (t + ε * s))) ∧
      (∀ p ∈ W, -‖Φ p‖ ^ 2 = strandHeight M φ t ε (p 2) + μ * p 0) ∧
      μ ≠ 0 ∧ b ≠ 0 ∧ 0 < deriv (strandHeight M φ t ε) 0 * α + μ ∧
      ∀ u : E, fderiv ℝ (insideFun φ ∘ Φ) (axisPt 0) u = b * (u 2 - α * u 0) := by
  set γ : ℝ → E := fun s => φ.toFun 1 (M.curve (t + ε * s))
  set Z := strandHeight M φ t ε
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
  have hγ : ContDiff ℝ ∞ γ := (φ.smooth_at 1).comp (M.contDiff_curve.comp (by fun_prop))
  have hγd : ∀ s, HasDerivAt γ (ε • deriv (M.move φ).curve (t + ε * s)) s := fun s => by
    have hd := ((M.move φ).contDiff_curve.differentiable (by simp) (t + ε * s)).hasDerivAt.scomp s
      (((hasDerivAt_id' s).const_mul ε).const_add t)
    simpa [γ, Function.comp_def, Knot.move_curve_apply] using hd
  have hne : ∀ s, γ s ≠ 0 ∧ deriv γ s ≠ 0 := fun s => by
    refine ⟨?_, ?_⟩
    · have := h.knot.ne_zero (t + ε * s)
      rwa [Knot.move_curve_apply] at this
    · rw [(hγd s).deriv]
      exact smul_ne_zero hε0 ((M.move φ).deriv_curve_ne_zero _)
  have hZγ : ∀ s, Z s = -‖γ s‖ ^ 2 := fun s => by
    simp [Z, strandHeight, directedHeight, sign, radialHeight, γ]
  have hZd : ∀ s, deriv Z s = -(2 * ⟪γ s, deriv γ s⟫) := fun s => by
    rw [show Z = fun s => -‖γ s‖ ^ 2 from funext hZγ]
    exact ((hγ.differentiable (by simp) s).hasDerivAt.norm_sq.fun_neg).deriv
  have hhor : ∀ s ∈ Icc (-(3 * δ)) (m + 3 * δ), ⟪γ s, deriv γ s⟫ = 0 ↔ s = m := fun s hs => by
    rw [← honly s hs, hZd, neg_eq_zero, mul_eq_zero, or_iff_right two_ne_zero]
  have hinjγ : InjOn γ (Icc (-(3 * δ)) (m + 3 * δ)) := fun x hx y hy e => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (M.coe_eq_of_curve_eq (φ.injective_at 1 e)))
    simp only [zsmul_eq_mul, mul_one] at hk
    have hlt : |(k : ℝ)| < 1 := by
      rw [hk, show -(t + ε * x) + (t + ε * y) = ε * (y - x) by ring, abs_mul,
        show |ε| = 1 by rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> norm_num, one_mul,
        abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    obtain rfl : k = 0 := by
      rw [← Int.cast_abs] at hlt
      have : |k| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    have : ε * (y - x) = 0 := by linarith [show ((0 : ℤ) : ℝ) = 0 from Int.cast_zero]
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hε0)).symm
  -- a horizontal tangent of the placed sphere at the puncture
  have h0 : (0 : ℝ) ∈ Icc (-(3 * δ)) (m + 3 * δ) := ⟨by linarith, by linarith⟩
  set dF := fderiv ℝ (insideFun φ) (γ 0)
  obtain ⟨w, hw, hw0⟩ : ∃ w : E, (innerSL ℝ (γ 0)).prod dF w = 0 ∧ w ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := ((innerSL ℝ (γ 0)).prod dF).toLinearMap)
        (by simp))
    exact ⟨w, hw, hw0⟩
  have hwγ : ⟪w, γ 0⟫ = 0 := by
    have := congrArg Prod.fst hw
    simpa [real_inner_comm] using this
  have hwF : dF w = 0 := by simpa using congrArg Prod.snd hw
  obtain ⟨Φ, W, hWo, hax, hΦ, hΦi, hΦd, hΦh, c', -, hΦw⟩ :=
    exists_tubeChart hγ h0 hm.ne ⟨by linarith, by linarith⟩ (fun s _ => hne s) hinjγ hhor hw0 hwγ
      (one_ne_zero (α := ℝ))
  -- the differential of the function of the sphere
  have hG : ∀ u, fderiv ℝ (insideFun φ ∘ Φ) (axisPt 0) u = dF (fderiv ℝ Φ (axisPt 0) u) :=
    fun u => by
      rw [fderiv_comp _ ((contDiff_insideFun φ).differentiable (by simp) _)
        ((hΦ.contDiffAt (hWo.mem_nhds (hax 0 h0).1)).differentiableAt (by simp)), (hax 0 h0).2]
      rfl
  set G' := fderiv ℝ (insideFun φ ∘ Φ) (axisPt 0)
  set b := G' (EuclideanSpace.single 2 1)
  set α := -G' (EuclideanSpace.single 0 1) / b
  have hb : b ≠ 0 := by
    have hc : HasDerivAt (fun s => axisPt s) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      simp only [one_smul] at this
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      ext i; fin_cases i <;> simp
    have h1 := ((((contDiff_insideFun φ).contDiffAt.comp _ (hΦ.contDiffAt
      (hWo.mem_nhds (hax 0 h0).1))).differentiableAt (n := ∞) (by simp)).hasFDerivAt
        ).comp_hasDerivAt (0 : ℝ) hc
    have h2 : HasDerivAt (fun s => ‖M.curve (t + ε * s)‖ ^ 2 - 1)
        (2 * ⟪M.curve t, ε • deriv M.curve t⟫) 0 := by
      have := (((M.contDiff_curve.differentiable (by simp) (t + ε * 0)).hasDerivAt.scomp (0 : ℝ)
        (((hasDerivAt_id' (0 : ℝ)).const_mul ε).const_add t)).norm_sq).sub_const 1
      simpa [Function.comp_def] using this
    have h3 := h1.unique (h2.congr_of_eventuallyEq ?_)
    · show G' (EuclideanSpace.single 2 1) ≠ 0
      rw [h3, real_inner_smul_right]
      exact mul_ne_zero two_ne_zero (mul_ne_zero hε0 (ht t hn))
    · filter_upwards [Ioo_mem_nhds (show -(3 * δ) < (0 : ℝ) by linarith)
        (show (0 : ℝ) < m + 3 * δ by linarith)] with s hs
      simp [(hax s (Ioo_subset_Icc_self hs)).2, insideFun, γ, φ.left_inv]
  have hG'1 : G' (EuclideanSpace.single 1 1) = 0 := by rw [hG, hΦw, map_smul, hwF, smul_zero]
  have hlin : ∀ u : E, G' u = b * (u 2 - α * u 0) := fun u => by
    have e : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 +
        u 2 • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, hG'1, smul_eq_mul]
    simp only [α]
    field_simp
    ring
  -- the puncture is not critical
  have hV : deriv Z 0 * α + -1 ≠ 0 := fun hV => by
    have hx : M.curve t ∉ sphereCritical (radialHeight φ) := fun hc =>
      h.regular t hn _ hc rfl
    refine hx ((mem_sphereCritical_iff ((contDiff_radialHeight φ).differentiable (by simp))).2
      ⟨hn, fun v hv => ?_⟩)
    have hp0 := (hΦd _ (hax 0 h0).1)
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ Φ (axisPt 0)).toLinearMap)).1 hp0 (fderiv ℝ (φ.toFun 1) (M.curve t) v)
    replace hu : fderiv ℝ Φ (axisPt 0) u = fderiv ℝ (φ.toFun 1) (M.curve t) v := hu
    have hγ0 : γ 0 = φ.toFun 1 (M.curve t) := by simp [γ]
    have h2 : u 2 = α * u 0 := by
      have := hG u
      rw [hlin, hu] at this
      have e := fderiv_insideFun_apply φ (M.curve t) v
      rw [hv, mul_zero, ← hγ0] at e
      rw [e, mul_eq_zero] at this
      linarith [this.resolve_left hb]
    have hΦat : DifferentiableAt ℝ Φ (axisPt 0) :=
      (hΦ.contDiffAt (hWo.mem_nhds (hax 0 h0).1)).differentiableAt (by simp)
    have h3 := hΦat.hasFDerivAt.norm_sq
    have h4 : HasFDerivAt (fun p : E => -Z (p 2) + p 0)
        (-(deriv Z 0 • pr 2) + pr 0) (axisPt 0) := by
      have hz : HasFDerivAt (fun p : E => Z (p 2)) (deriv Z 0 • pr 2) (axisPt 0) := by
        have hd := ((contDiff_strandHeight M φ t ε).differentiable (by simp) 0).hasDerivAt
        exact hd.comp_hasFDerivAt_of_eq (axisPt 0) (pr 2).hasFDerivAt (by simp)
      exact hz.neg.add (pr 0).hasFDerivAt
    have h5 := h3.unique (h4.congr_of_eventuallyEq (by
      filter_upwards [hWo.mem_nhds (hax 0 h0).1] with p hp
      rw [hΦh p hp, hZγ]
      ring))
    have h6 := DFunLike.congr_fun h5 u
    rw [fderiv_radialHeight_apply, ← hu, ← hγ0, ← (hax 0 h0).2]
    simp [pr, h2] at h6
    linear_combination h6 + u 0 * (-hV)
  rcases hV.lt_or_gt with hneg | hpos
  swap
  · exact ⟨Φ, W, -1, α, b, hWo, hΦ, hΦi, hΦd, hax, fun p hp => by rw [hΦh p hp, hZγ]; ring,
      by norm_num, hb, hpos, hlin⟩
  -- otherwise the first coordinate is reversed
  set T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (2 : ℝ) • (pr 0).smulRight
    (EuclideanSpace.single 0 1) with hT
  have hTc : ∀ p : E, T p 0 = -p 0 ∧ T p 1 = p 1 ∧ T p 2 = p 2 := fun p => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [T, pr]
    ring
  have hTT : ∀ p : E, T (T p) = p := fun p => by
    ext i; fin_cases i <;> simp [hTc]
  have hTax : ∀ s, T (axisPt s) = axisPt s := fun s => by
    ext i; fin_cases i <;> simp [hTc]
  have hTi : Injective T := LeftInverse.injective hTT
  have hd : ∀ p, T p ∈ W → HasFDerivAt (Φ ∘ T) ((fderiv ℝ Φ (T p)).comp T) p := fun p hp =>
    ((hΦ.contDiffAt (hWo.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p T.hasFDerivAt
  refine ⟨Φ ∘ T, T ⁻¹' W, 1, -α, b, hWo.preimage T.continuous,
    hΦ.comp T.contDiff.contDiffOn (fun p hp => hp), hΦi.comp hTi.injOn (fun p hp => hp),
    fun p hp => ?_, fun s hs => ?_, fun p hp => ?_, one_ne_zero, hb, by linarith, fun u => ?_⟩
  · rw [(hd p hp).fderiv]
    exact (hΦd _ hp).comp hTi
  · simp only [mem_preimage, comp_apply, hTax]
    exact hax s hs
  · rw [comp_apply, hΦh _ hp, (hTc p).2.2, (hTc p).1, hZγ]
    ring
  · have hp0 : T (axisPt 0) ∈ W := by rw [hTax]; exact (hax 0 h0).1
    rw [← Function.comp_assoc, fderiv_comp _ (by
        rw [hTax]
        exact (((contDiff_insideFun φ).contDiffAt.comp _ (hΦ.contDiffAt
          (hWo.mem_nhds (hax 0 h0).1))).differentiableAt (n := ∞) (by simp)))
      T.differentiableAt, T.fderiv, ContinuousLinearMap.comp_apply, hTax]
    show G' (T u) = _
    rw [hlin, (hTc u).2.2, (hTc u).1]
    ring

/-- When the knot rises from the puncture into the clean near side, the strand to the first
maximum has a chart in which the sphere is a graph. -/
theorem exists_strandChart (h : IsPosition M φ)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    (hl : IsLeaf (directedHeight true φ) σ m₀ D) (ho : IsOuter true φ σ D)
    (hcl : IsCleanInside true φ σ D) (hp : (range M.curve ∩ closure D).Subsingleton)
    (htD : M.curve t ∈ closure D) (hbad : ¬ CrossesAlike M φ σ t) {c : ℝ}
    (hc : c < directedHeight true φ (M.curve t)) :
    ∃ ε m δ ρ μ α Φ W P, IsStrandChart M φ c t ε m δ ρ μ α Φ W P := by
  have hn : ‖M.curve t‖ = 1 :=
    (hl.mem_closure_imp (contDiff_directedHeight true φ).continuous htD).1
  obtain ⟨ε, m, hε, ⟨hm0, hm1⟩, hrise, htop, htop2⟩ := exists_rise h hn
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
  set Z := strandHeight M φ t ε
  have hZ : ContDiff ℝ ∞ Z := contDiff_strandHeight M φ t ε
  have hdc : Continuous (deriv Z) := hZ.continuous_deriv (by simp)
  have hmono : StrictMonoOn Z (Icc 0 m) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 m) hZ.continuous.continuousOn fun s hs => by
      rw [interior_Icc] at hs; exact hrise s ⟨hs.1.le, hs.2⟩
  -- the strand meets the sphere at the puncture only
  set ν : ℝ → ℝ := fun s => ‖M.curve (t + ε * s)‖ ^ 2 - 1
  have hνc : Continuous ν :=
    ((M.contDiff_curve.continuous.comp (by fun_prop)).norm.pow 2).sub continuous_const
  have hν : ∀ s ∈ Ioc 0 m, ν s ≠ 0 := fun s hs e => by
    refine norm_curve_ne_one_of_rising h hl ho ht hp htD hbad hcl (u := t + ε * m)
      (v := t + ε * s) (fun v hv hd => ?_) ?_ ?_ ?_
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 e))
    · obtain ⟨s', hs', rfl⟩ : ∃ s' ∈ Ioo 0 m, t + ε * s' = v := by
        refine ⟨ε * (v - t), ?_, by rw [← mul_assoc, hε]; ring⟩
        rcases mul_self_eq_one_iff.1 hε with rfl | rfl
        · rw [uIoo_of_le (by linarith)] at hv; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
        · rw [uIoo_of_ge (by linarith)] at hv; exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
      refine (hrise s' ⟨hs'.1.le, hs'.2⟩).ne' ?_
      have e : Z = fun s => -radialHeight φ (M.curve (t + ε * s)) := by
        funext s; simp [Z, strandHeight, directedHeight, sign]
      rw [e]
      exact ((((((contDiff_radialHeight φ).comp M.contDiff_curve).differentiable (by simp)
        _).hasDerivAt.comp s' (((hasDerivAt_id' s').const_mul ε).const_add t))).fun_neg.congr_deriv
          (by simp [Function.comp_def, hd])).deriv
    · simpa [Z, strandHeight] using
        hmono (left_mem_Icc.2 hm0.le) (right_mem_Icc.2 hm0.le) hm0
    · rcases mul_self_eq_one_iff.1 hε with rfl | rfl
      · rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · simpa [hε0] using hs.1.ne'
  have hν0 : ν 0 = 0 := by simp [ν, hn]
  -- the margins
  have hnear0 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < deriv Z s ∧ (s ≠ 0 → ν s ≠ 0) := by
    refine (hdc.continuousAt.eventually (lt_mem_nhds (hrise 0 ⟨le_rfl, hm0⟩))).and ?_
    have hd : HasDerivAt ν (2 * ⟪M.curve t, ε • deriv M.curve t⟫) 0 := by
      have := (((M.contDiff_curve.differentiable (by simp) (t + ε * 0)).hasDerivAt.scomp (0 : ℝ)
        (((hasDerivAt_id' (0 : ℝ)).const_mul ε).const_add t)).norm_sq).sub_const 1
      simpa [Function.comp_def, ν] using this
    have hd0 : (2 * ⟪M.curve t, ε • deriv M.curve t⟫) ≠ 0 := by
      rw [real_inner_smul_right]
      exact mul_ne_zero two_ne_zero (mul_ne_zero hε0 (ht t hn))
    exact eventually_nhdsWithin_iff.1 (hd.eventually_ne hd0 (c := 0))
  have hnearm : ∀ᶠ s in 𝓝 m, (s ≠ m → deriv Z s ≠ 0) ∧ ν s ≠ 0 := by
    refine Eventually.and ?_ (hνc.continuousAt.eventually_ne (hν m ⟨hm0, le_rfl⟩))
    exact eventually_nhdsWithin_iff.1 (((contDiff_infty_iff_deriv.1 hZ).2.differentiable
      (by simp) m).hasDerivAt.eventually_ne htop2.ne (c := 0))
  have hwin : ∀ s ∈ Icc 0 m, c < Z s := fun s hs => hc.trans_le (le_of_eq_of_le
    (by simp [Z, strandHeight]) (hmono.monotoneOn (left_mem_Icc.2 hm0.le) hs hs.1))
  obtain ⟨e₀, he₀, he₀'⟩ := Metric.eventually_nhds_iff.1
    (hnear0.and (hZ.continuous.continuousAt.eventually (lt_mem_nhds (hwin 0 ⟨le_rfl, hm0.le⟩))))
  obtain ⟨eₘ, heₘ, heₘ'⟩ := Metric.eventually_nhds_iff.1
    (hnearm.and (hZ.continuous.continuousAt.eventually (lt_mem_nhds (hwin m ⟨hm0.le, le_rfl⟩))))
  obtain ⟨δ, hδ, hδ0, hδm, hshort⟩ : ∃ δ, 0 < δ ∧ 3 * δ < e₀ ∧ 3 * δ < eₘ ∧ m + 6 * δ < 1 := by
    refine ⟨min (min (e₀ / 4) (eₘ / 4)) ((1 - m) / 7), lt_min (lt_min (by linarith)
      (by linarith)) (by linarith), ?_, ?_, ?_⟩ <;>
    linarith [min_le_left (min (e₀ / 4) (eₘ / 4)) ((1 - m) / 7),
      min_le_right (min (e₀ / 4) (eₘ / 4)) ((1 - m) / 7), min_le_left (e₀ / 4) (eₘ / 4),
      min_le_right (e₀ / 4) (eₘ / 4)]
  have hgood : ∀ s ∈ Icc (-(3 * δ)) (m + 3 * δ),
      (deriv Z s = 0 ↔ s = m) ∧ (s ≠ 0 → ν s ≠ 0) ∧ c < Z s := by
    intro s hs
    rcases lt_or_ge s 0 with h0 | h0
    · obtain ⟨⟨h1, h2⟩, h3⟩ := he₀' (show dist s 0 < e₀ by
        rw [Real.dist_eq, sub_zero, abs_of_neg h0]; linarith [hs.1])
      exact ⟨iff_of_false h1.ne' (by linarith), h2, h3⟩
    rcases lt_or_ge m s with hsm | hsm
    · obtain ⟨⟨h1, h2⟩, h3⟩ := heₘ' (show dist s m < eₘ by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2])
      exact ⟨iff_of_false (h1 hsm.ne') hsm.ne', fun _ => h2, h3⟩
    refine ⟨⟨fun e => hsm.eq_or_lt.resolve_right fun hlt => (hrise s ⟨h0, hlt⟩).ne' e,
      fun e => e ▸ htop⟩, fun hs0 => hν s ⟨h0.lt_of_ne' hs0, hsm⟩, hwin s ⟨h0, hsm⟩⟩
  obtain ⟨Φ, W, μ, α, b, hWo, hΦ, hΦi, hΦd, hax, hΦh, hμ, hb, hV, hlin⟩ :=
    exists_adaptedChart h ht hn hε hm0 hδ hshort fun s hs => (hgood s hs).1
  have hsub : Icc (-(2 * δ)) (m + 2 * δ) ⊆ Icc (-(3 * δ)) (m + 3 * δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (-(3 * δ)) (m + 3 * δ) := ⟨by linarith, by linarith⟩
  -- the sphere is a graph near the puncture
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo _ (hax 0 h0).1
  let χ : ContDiffBump (axisPt 0) := ⟨r / 3, r / 2, by linarith, by linarith⟩
  set G : E → ℝ := fun p => χ p * (b⁻¹ * insideFun φ (Φ p))
  have hGs : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hpW : p ∈ W
    · exact χ.contDiff.contDiffAt.mul (contDiffAt_const.mul
        ((contDiff_insideFun φ).contDiffAt.comp p (hΦ.contDiffAt (hWo.mem_nhds hpW))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hps : p ∉ tsupport χ := fun hp' => hpW (hrW (by
        rw [χ.tsupport_eq] at hp'
        exact Metric.closedBall_subset_ball (show r / 2 < r by linarith) hp'))
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hps] with q hq
      simp [G, image_eq_zero_of_notMem_tsupport hq]
  have hGnear : ∀ p ∈ Metric.ball (axisPt 0) (r / 3), p ∈ W ∧
      G p = b⁻¹ * insideFun φ (Φ p) := fun p hp' => by
    refine ⟨hrW (Metric.ball_subset_ball (by linarith) hp'), ?_⟩
    simp [G, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp')]
  have hG0 : G (axisPt 0) = 0 := by
    rw [(hGnear _ (Metric.mem_ball_self (by linarith))).2, (hax 0 h0).2]
    simp [insideFun, φ.left_inv, hn]
  have hGd : ∀ u, fderiv ℝ G (axisPt 0) u = u 2 - α * u 0 := fun u => by
    have hev : G =ᶠ[𝓝 (axisPt 0)] fun p => b⁻¹ * (insideFun φ ∘ Φ) p := by
      filter_upwards [Metric.ball_mem_nhds _ (show 0 < r / 3 by linarith)] with p hp'
      exact (hGnear p hp').2
    rw [hev.fderiv_eq, fderiv_const_mul (((contDiff_insideFun φ).contDiffAt.comp _
      (hΦ.contDiffAt (hWo.mem_nhds (hax 0 h0).1))).differentiableAt (n := ∞) (by simp))]
    simp [hlin, ← mul_assoc, inv_mul_cancel₀ hb]
  obtain ⟨Ω, P, εg, hΩ, h0Ω, hP, hεg, hP0, hgr⟩ :=
    exists_graphFun hGs (isCompact_singleton (x := axisPt 0)) (by simp [hG0])
      (injOn_singleton _ _) (by simp [hGd]) (Metric.isOpen_ball (x := axisPt 0) (ε := r / 3))
      (singleton_subset_iff.2 (Metric.mem_ball_self (by linarith)))
  have hfoot0 : foot (axisPt 0) = 0 := by simp [foot]
  replace h0Ω : (0 : ℝ × ℝ) ∈ Ω := hfoot0 ▸ h0Ω ⟨_, rfl, rfl⟩
  replace hP0 : P 0 = 0 := by simpa [hfoot0] using (hP0 _ rfl).symm
  have hPd : fderiv ℝ P 0 = α • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    set j : ℝ × ℝ → E := fun y => !₂[y.1, y.2, P y]
    have hj : ContDiff ℝ ∞ j := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [j] <;> first | exact hP | fun_prop
    have hj0 : j 0 = axisPt 0 := by simp [j, hP0]
    have hev : G ∘ j =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hΩ.mem_nhds h0Ω] with y hy
      have hfy : foot (j y) = y := by simp [foot, j]
      exact ((hgr (j y) (by rwa [hfy]) (by rw [hfy]; simp [j, hεg.le])).2).2 (by rw [hfy]; simp [j])
    have hfst : fderiv ℝ (fun y : ℝ × ℝ => y.1) 0 = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      hasFDerivAt_fst.fderiv
    ext
    all_goals
      have h1 := fderiv_comp (0 : ℝ × ℝ) (hGs.differentiable (by simp) _)
        (hj.differentiable (by simp) 0)
      rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply, hj0] at h1
      have hji : ∀ i v, fderiv ℝ j 0 v i = fderiv ℝ (fun y => j y i) 0 v := fun i v => by
        rw [show (fun y => j y i) = pr i ∘ j from rfl,
          fderiv_comp (0 : ℝ × ℝ) (pr i).differentiableAt (hj.differentiable (by simp) 0),
          (pr i).fderiv]
        rfl
    · have h2 := DFunLike.congr_fun h1 ((1 : ℝ), (0 : ℝ))
      simp only [ContinuousLinearMap.comp_apply, hGd, hji] at h2
      simp [j, hfst] at h2
      simp
      linarith
    · have h2 := DFunLike.congr_fun h1 ((0 : ℝ), (1 : ℝ))
      simp only [ContinuousLinearMap.comp_apply, hGd, hji] at h2
      simp [j, hfst] at h2
      simp
      linarith
  -- the radius
  set Z' : E → ℝ := fun p => Z (p 2) + μ * p 0
  have hZ'c : Continuous Z' :=
    (hZ.continuous.comp (pr 2).continuous).add (continuous_const.mul (pr 0).continuous)
  set U₁ : Set E := W ∩ (fun p => φ.invFun 1 (Φ p)) ⁻¹' {x | ‖x‖ ≠ 1} ∪
    ({p | foot p ∈ Ω ∧ |p 2 - P (foot p)| < εg} ∩ W)
  have hψc : ContinuousOn (fun p => φ.invFun 1 (Φ p)) W :=
    (φ.smooth_inv_at 1).continuous.comp_continuousOn hΦ.continuousOn
  have hpP : Continuous fun p : E => p 2 - P (foot p) :=
    (pr 2).continuous.sub (hP.continuous.comp foot.continuous)
  have hU₁ : IsOpen U₁ :=
    (hψc.isOpen_inter_preimage hWo (isOpen_ne_fun continuous_norm continuous_const)).union
      (((hΩ.preimage foot.continuous).inter (isOpen_lt hpP.abs continuous_const)).inter hWo)
  set Cc : Set E := M.curve '' ((fun s => t + ε * s) '' Icc (m + 3 * δ) (1 - 3 * δ))
  have hCc : IsClosed Cc := ((isCompact_Icc.image (by fun_prop)).image
    M.contDiff_curve.continuous).isClosed
  have hkey : ∀ s ∈ Icc (-(2 * δ)) (m + 2 * δ), M.curve (t + ε * s) ∉ Cc := by
    rintro s hs ⟨_, ⟨s', hs', rfl⟩, e⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (M.coe_eq_of_curve_eq e))
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk' : (k : ℝ) * ε = s - s' := by
      linear_combination ε * hk + (s - s') * hε
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · have h1 : (k : ℝ) < 0 := by linarith [hs.2, hs'.1]
      have h2 : (-1 : ℝ) < k := by linarith [hs.1, hs'.2]
      have : k < 0 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    · have h1 : (0 : ℝ) < k := by linarith [hs.2, hs'.1]
      have h2 : (k : ℝ) < 1 := by linarith [hs.1, hs'.2]
      have : 0 < k := by exact_mod_cast h1
      have : k < 1 := by exact_mod_cast h2
      omega
  have hfin := h.morse.finite_sphereCritical (contDiff_radialHeight φ)
  set U₂ : Set E := (W ∩ (fun p => φ.invFun 1 (Φ p)) ⁻¹' (Cc ∪ sphereCritical (radialHeight φ))ᶜ) ∩
    (Z' ⁻¹' Ioo c 0)
  have hU₂ : IsOpen U₂ :=
    (hψc.isOpen_inter_preimage hWo (hCc.union hfin.isClosed).isOpen_compl).inter
      (isOpen_Ioo.preimage hZ'c)
  have haxis : ∀ s ∈ Icc (-(2 * δ)) (m + 2 * δ), axisPt s ∈ U₁ ∩ U₂ := by
    intro s hs
    obtain ⟨hsW, hsΦ⟩ := hax s (hsub hs)
    obtain ⟨-, hν', hcZ⟩ := hgood s (hsub hs)
    have hinv : φ.invFun 1 (Φ (axisPt s)) = M.curve (t + ε * s) := by rw [hsΦ, φ.left_inv]
    refine ⟨?_, ⟨hsW, ?_⟩, ?_⟩
    · by_cases hs0 : s = 0
      · subst hs0
        exact Or.inr ⟨⟨hfoot0.symm ▸ h0Ω, by simp [hfoot0, hP0, hεg]⟩, hsW⟩
      · refine Or.inl ⟨hsW, ?_⟩
        simp only [mem_preimage, mem_ofPred_eq, hinv]
        exact fun e => hν' hs0 (by simp [ν, e])
    · simp only [mem_preimage, hinv, mem_compl_iff, mem_union, not_or]
      refine ⟨hkey s hs, fun hcr => ?_⟩
      have hnorm := norm_of_mem_sphereCritical hcr
      by_cases hs0 : s = 0
      · subst hs0
        rw [mul_zero, add_zero] at hcr
        exact h.regular t hn _ hcr rfl
      · exact hν' hs0 (by simp [ν, hnorm])
    · have hne := h.knot.ne_zero (t + ε * s)
      rw [Knot.move_curve_apply] at hne
      refine ⟨by simpa [Z'] using hcZ, ?_⟩
      simp [Z', Z, strandHeight, directedHeight, sign, radialHeight, hne]
  have hPev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), |P y| < δ :=
    hP.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simpa [hP0] using hδ))
  obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1 hPev
  obtain ⟨rΩ, hrΩ, hΩr⟩ := Metric.isOpen_iff.1 hΩ 0 h0Ω
  obtain ⟨ρ, hρK, hρ0, hρe⟩ :=
    ((eventually_strandColumn_subset (hU₁.inter hU₂) haxis).and
      (Ioo_mem_nhdsGT (lt_min he hrΩ))).exists
  refine ⟨ε, m, δ, ρ, μ, α, Φ, W, P, hε, hm0, hδ, hρ0, hshort, hrise, htop, htop2, hWo, hΦ, hΦi,
    hΦd, hax, hΦh, hμ, hV, hP, hP0, hPd,
    fun y hy => he' (by rw [dist_zero_right]; linarith [min_le_left e rΩ]), fun p hp' => (hρK hp').2.1.1,
    fun p hp' => ?_, fun p hp' hK => ?_, fun p hp' => (hρK hp').2.2,
    fun p hp' hcr => (hρK hp').2.1.2 (Or.inr hcr)⟩
  · obtain ⟨h1 | ⟨⟨hpΩ, hpε⟩, -⟩, -⟩ := hρK hp'
    · refine iff_of_false h1.2 fun e2 => ?_
      by_cases hpΩ : foot p ∈ Ω
      · obtain ⟨hball, hiff⟩ := hgr p hpΩ (by simp [e2, hεg.le])
        have := hiff.2 e2
        rw [(hGnear p hball).2, mul_eq_zero, or_iff_right (inv_ne_zero hb), insideFun,
          sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
        exact h1.2 this
      · exact hpΩ (hΩr (mem_ball_zero_iff.2 (by linarith [hp'.1, min_le_right e rΩ])))
    · obtain ⟨hball, hiff⟩ := hgr p hpΩ hpε.le
      rw [← hiff, (hGnear p hball).2, mul_eq_zero, or_iff_right (inv_ne_zero hb), insideFun,
        sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  · obtain ⟨u, hu⟩ := hK
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ε * (u - t) - k ∈ Ico (-(3 * δ)) (1 - 3 * δ) :=
      ⟨⌊ε * (u - t) + 3 * δ⌋,
        by linarith [Int.floor_le (ε * (u - t) + 3 * δ)],
        by linarith [Int.lt_floor_add_one (ε * (u - t) + 3 * δ)]⟩
    set s := ε * (u - t) - k
    have hus : M.curve (t + ε * s) = M.curve u := by
      rcases mul_self_eq_one_iff.1 hε with e1 | e1
      · rw [show t + ε * s = u + ((-k : ℤ) : ℝ) * 1 by simp [s, e1]; ring]
        exact (M.periodic_curve.int_mul _) u
      · rw [show t + ε * s = u + (k : ℝ) * 1 by simp [s, e1]; ring]
        exact (M.periodic_curve.int_mul _) u
    rcases lt_or_ge (m + 3 * δ) s with hs | hs
    · exact absurd (Or.inl ⟨t + ε * s, ⟨s, ⟨hs.le, hk.2.le⟩, rfl⟩, hus.trans hu⟩)
        (hρK hp').2.1.2
    · obtain ⟨hsW, hsΦ⟩ := hax s ⟨hk.1, hs⟩
      have : axisPt s = p := hΦi hsW (hρK hp').2.1.1 (by
        rw [hsΦ, hus, hu, φ.right_inv])
      rw [← this]
      simp [foot]

end Canon.BridgeSphere

end
