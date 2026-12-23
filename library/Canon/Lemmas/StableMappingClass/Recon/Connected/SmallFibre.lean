/-
Maps to the circle with a fibre in small discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.SmallImage
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Maps to the circle with a small fibre

A map to the circle whose fibre over one value consists of finitely many disjoint closed pieces,
each inside a disc, has a continuous logarithm: it is homotopic to a product of maps which are
one outside discs.

## Main results

* `StableMappingClass.Recon.isNull_of_eq_one_off`: maps which are one outside a disc.
* `StableMappingClass.Recon.isNull_of_fibre_subset`: maps with a small fibre.
-/

open Bruschlinsky Set Function Metric Filter Topology

noncomputable section

namespace StableMappingClass.Recon

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- A real function on a preconnected set with values in the multiples of `2π` is constant. -/
theorem eq_of_circle_exp_eq_one {S : Set ℂ} (hS : IsPreconnected S) {F : ℂ → ℝ}
    (hF : ContinuousOn F S) (h : ∀ z ∈ S, Circle.exp (F z) = 1) {a b : ℂ} (ha : a ∈ S)
    (hb : b ∈ S) : F a = F b := by
  by_contra hne
  wlog hlt : F a < F b generalizing a b
  · exact this hb ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h a ha)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (h b hb)
  have hmn : m + 1 ≤ n := by
    have h1 : (m : ℝ) * (2 * Real.pi) < n * (2 * Real.pi) := by rw [← hm, ← hn]; exact hlt
    exact Int.add_one_le_iff.2 (by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le)
  obtain ⟨c, hc, hcv⟩ := hS.intermediate_value ha hb hF
    (show F a + Real.pi ∈ Icc (F a) (F b) by
      have : ((m : ℝ) + 1) * (2 * Real.pi) ≤ n * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) Real.two_pi_pos.le
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (h c hc)
  rw [hcv, hm] at hk
  have h2 : ((2 * (k - m) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    refine mul_right_cancel₀ Real.pi_ne_zero ?_
    linear_combination -hk
  have h3 : 2 * (k - m) = 1 := by exact_mod_cast h2
  omega

/-- A map to the circle which is one outside a compact part of a disc has a logarithm. -/
theorem isNull_of_eq_one_off {e : OpenPartialHomeomorph Y ℂ} {c : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (he : e.target = ball c R) {u : C(Y, Circle)}
    (hu : ∀ y, (y ∈ e.source → r < dist (e y) c) → u y = 1) : IsNull u := by
  classical
  have : ContractibleSpace (ball c R) :=
    (convex_ball c R).contractibleSpace (nonempty_ball.2 (hr.trans_lt hrR))
  let w : C(ball c R, Circle) := ⟨fun z => u (e.symm z), u.continuous.comp
    (e.continuousOn_symm.comp_continuous continuous_subtype_val fun z => by
      rw [he]; exact z.2)⟩
  obtain ⟨F₀, hF₀⟩ := isNull_of_contractibleSpace w
  let F : ℂ → ℝ := fun z => if h : z ∈ ball c R then F₀ ⟨z, h⟩ else 0
  have hF : ContinuousOn F (ball c R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F₀.continuous.congr fun z => (show F z = F₀ z from dif_pos z.2).symm
  have hFu : ∀ z ∈ ball c R, u (e.symm z) = Circle.exp (F z) := fun z hz => by
    rw [show F z = F₀ ⟨z, hz⟩ from dif_pos hz, ← hF₀]
    rfl
  set A : Set ℂ := ball c R \ closedBall c r
  have hA : IsPreconnected A := by
    have hA' : A = (fun p : ℝ × ℝ => c + p.1 * Circle.exp p.2) '' (Ioo r R ×ˢ univ) := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        refine ⟨(dist z c, (z - c).arg), ⟨⟨not_le.1 hz', hz⟩, trivial⟩, ?_⟩
        simp [dist_eq_norm, Circle.coe_exp]
      · rintro ⟨⟨ρ, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
        have : dist (c + ρ * Circle.exp θ) c = ρ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (hr.trans h1.le)]
        exact ⟨by rw [mem_ball, this]; exact h2,
          by rw [mem_closedBall, this]; exact not_le.2 h1⟩
    rw [hA']
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have h1 : ∀ z ∈ A, Circle.exp (F z) = 1 := fun z hz => by
    rw [← hFu z hz.1]
    refine hu _ fun _ => ?_
    rw [e.right_inv (he ▸ hz.1)]
    exact not_le.1 hz.2
  obtain ⟨a, ha⟩ : A.Nonempty := by
    have hd : dist (c + (((r + R) / 2 : ℝ) : ℂ)) c = (r + R) / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨_, by rw [mem_ball, hd]; linarith, by rw [mem_closedBall, hd]; linarith⟩
  let G : Y → ℝ := fun y => if y ∈ e.source then F (e y) - F a else 0
  have hK : IsCompact (e.symm '' closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn
      (e.continuousOn_symm.mono (he ▸ closedBall_subset_ball hrR))
  have hzero : ∀ y ∉ e.symm '' closedBall c r, G y = 0 := fun y hy => by
    by_cases hys : y ∈ e.source
    · rw [show G y = F (e y) - F a from if_pos hys, sub_eq_zero]
      refine eq_of_circle_exp_eq_one hA (hF.mono sdiff_subset) h1
        ⟨he ▸ e.map_source hys, fun h => hy ⟨_, h, e.left_inv hys⟩⟩ ha
    · exact if_neg hys
  refine ⟨⟨G, continuous_iff_continuousAt.2 fun y => ?_⟩, fun y => ?_⟩
  · by_cases hy : y ∈ e.symm '' closedBall c r
    · obtain ⟨z, hz, rfl⟩ := hy
      have hs : e.symm z ∈ e.source := e.map_target (he ▸ closedBall_subset_ball hrR hz)
      refine ContinuousAt.congr (f := fun y => F (e y) - F a)
        (((hF.continuousAt (isOpen_ball.mem_nhds (he ▸ e.map_source hs))).comp
          (e.continuousAt hs)).sub continuousAt_const) ?_
      filter_upwards [e.open_source.mem_nhds hs] with y hy
      exact (if_pos hy).symm
    · exact continuousAt_const.congr (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hy)
        fun y hy => (hzero y hy).symm)
  · change u y = Circle.exp (G y)
    by_cases hys : y ∈ e.source
    · have h2 := hFu (e y) (he ▸ e.map_source hys)
      rw [e.left_inv hys] at h2
      rw [show G y = F (e y) - F a from if_pos hys, Circle.exp_sub, h1 a ha, div_one, h2]
    · rw [show G y = 0 from if_neg hys, Circle.exp_zero]
      exact hu y fun h => absurd h hys

/-- The ramp from `0` to `2π` across the arc of half width `ε` around `1`, less the argument. -/
theorem continuous_ramp {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi) :
    Continuous fun z : Circle =>
      2 * Real.pi * max 0 (min 1 ((Complex.arg z + ε) / (2 * ε))) - Complex.arg z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : (z : ℂ) ∈ Complex.slitPlane
  · have h := (Complex.continuousAt_arg hz).comp (continuous_subtype_val.continuousAt (x := z))
    exact (continuousAt_const.mul (continuousAt_const.max (continuousAt_const.min
      ((h.add continuousAt_const).div_const _)))).sub h
  · have h0 : Complex.arg (z : ℂ) = Real.pi := by
      rw [Complex.mem_slitPlane_iff_arg] at hz
      simpa [Circle.coe_ne_zero] using hz
    have hneg : -(z : ℂ) ∈ Complex.slitPlane := by
      have := Complex.arg_eq_pi_iff.1 h0
      exact Or.inl (by simpa using this.1)
    have hc : ContinuousAt (fun w : Circle => Real.pi - Complex.arg (-(w : ℂ))) z :=
      continuousAt_const.sub (ContinuousAt.comp (f := fun w : Circle => -(w : ℂ))
        (Complex.continuousAt_arg hneg) continuous_subtype_val.neg.continuousAt)
    have hev : ∀ᶠ w : Circle in 𝓝 z, (w : ℂ).re < -Real.cos (Real.pi - ε) ∧ (w : ℂ).re < 0 ∧
        (w : ℂ).re < Real.cos ε := by
      have hzre : (z : ℂ).re = -1 := by
        have := Complex.norm_mul_cos_add_sin_mul_I (z : ℂ)
        rw [h0, Circle.norm_coe] at this
        simpa using (congrArg Complex.re this).symm
      have hcont : ContinuousAt (fun w : Circle => (w : ℂ).re) z :=
        (Complex.continuous_re.comp continuous_subtype_val).continuousAt
      have h2 : -1 < Real.cos ε := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi hε.le le_rfl hεπ
        rwa [Real.cos_pi] at this
      refine ((hcont.eventually_lt_const ?_).and
        ((hcont.eventually_lt_const ?_).and (hcont.eventually_lt_const ?_)))
      · change (z : ℂ).re < _
        rw [hzre, Real.cos_pi_sub, neg_neg]
        exact h2
      · change (z : ℂ).re < _
        rw [hzre]
        norm_num
      · change (z : ℂ).re < _
        rw [hzre]
        exact h2
    refine hc.congr ?_
    filter_upwards [hev] with w hw
    set t := Complex.arg (w : ℂ)
    have ht : (w : ℂ).re = Real.cos t := by
      rw [Complex.cos_arg (Circle.coe_ne_zero w), Circle.norm_coe, div_one]
    have hpi := Complex.arg_le_pi (w : ℂ)
    have hpi' := Complex.neg_pi_lt_arg (w : ℂ)
    have hout : ε < |t| := by
      by_contra hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hεπ.le (not_lt.1 hle)
      rw [Real.cos_abs, ← ht] at this
      linarith [hw.2.2]
    rcases lt_or_ge t 0 with hneg' | hpos
    · rw [abs_of_neg hneg'] at hout
      have him : (w : ℂ).im < 0 := Complex.arg_neg_iff.1 hneg'
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him,
        max_eq_left (le_trans (min_le_right _ _)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))]
      ring
    · rw [abs_of_nonneg hpos] at hout
      have him : 0 ≤ (w : ℂ).im := Complex.arg_nonneg_iff.1 hpos
      rw [min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one]
      rcases him.eq_or_lt with h | h
      · have harg : t = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hw.2.1, h.symm⟩
        rw [show Complex.arg (-(w : ℂ)) = 0 from
          Complex.arg_eq_zero_iff.2 ⟨by simpa using hw.2.1.le, by simp [← h]⟩, harg]
        ring
      · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
        ring

/-- **A small fibre gives a logarithm.**  A map to the circle whose fibre over one value consists
of finitely many disjoint closed pieces, each in a closed part of a disc, is null. -/
theorem isNull_of_fibre_subset [CompactSpace Y] {ι : Type*} [Finite ι] (v : C(Y, Circle)) (τ : ℝ)
    (A : ι → Set Y) (hA : ∀ i, IsClosed (A i)) (hdisj : Pairwise (Disjoint on A))
    (hcover : v ⁻¹' {Circle.exp τ} ⊆ ⋃ i, A i)
    (hdisc : ∀ i, ∃ (e : OpenPartialHomeomorph Y ℂ) (c : ℂ) (r R : ℝ), r < R ∧
      e.target = ball c R ∧ A i ⊆ e.source ∩ e ⁻¹' closedBall c r) :
    IsNull v := by
  classical
  have := Fintype.ofFinite ι
  choose e c r R hrR he hAe using hdisc
  set r' : ι → ℝ := fun i => (max (r i) 0 + R i) / 2
  have hopen : ∀ i, IsOpen ((e i).source ∩ e i ⁻¹' ball (c i) (r' i)) := fun i =>
    (e i).isOpen_inter_preimage isOpen_ball
  rcases exists_or_forall_not (fun y => v y = Circle.exp τ) with ⟨y₀, hy₀⟩ | hno
  swap
  · exact StableMappingClass.Moduli.isNull_of_notMem_range (c := Circle.exp τ)
      fun ⟨y, hy⟩ => hno y hy
  have hpos : ∀ i, (A i).Nonempty → 0 ≤ r i ∧ r i < r' i ∧ r' i < R i := fun i ⟨y, hy⟩ => by
    have h0 : 0 ≤ r i := dist_nonneg.trans (hAe i hy).2
    simp only [r', max_eq_left h0]
    exact ⟨h0, by linarith [hrR i], by linarith [hrR i]⟩
  -- disjoint neighbourhoods of the pieces
  have hsep : ∀ i, ∃ U, IsOpen U ∧ A i ⊆ U ∧ ∃ W, IsOpen W ∧ (⋃ j ∈ {j | j ≠ i}, A j) ⊆ W ∧
      Disjoint U W := fun i => by
    obtain ⟨U, W, hU, hW, hAU, hAW, hUW⟩ := normal_separation (hA i)
      ((Set.toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hA j)
      (disjoint_iUnion₂_right.2 fun j hj => hdisj (Ne.symm hj))
    exact ⟨U, hU, hAU, W, hW, hAW, hUW⟩
  choose U₀ hU₀ hAU₀ W₀ hW₀ hAW₀ hUW₀ using hsep
  let U : ι → Set Y := fun i => if (A i).Nonempty then
    U₀ i ∩ (⋂ j ∈ {j | j ≠ i}, W₀ j) ∩ ((e i).source ∩ e i ⁻¹' ball (c i) (r' i)) else ∅
  have hU : ∀ i, IsOpen (U i) := fun i => by
    simp only [U]
    split_ifs
    exacts [((hU₀ i).inter ((Set.toFinite _).isOpen_biInter fun j _ => hW₀ j)).inter (hopen i),
      isOpen_empty]
  have hAU : ∀ i, A i ⊆ U i := fun i y hy => by
    simp only [U, if_pos (show (A i).Nonempty from ⟨y, hy⟩)]
    exact ⟨⟨hAU₀ i hy, mem_iInter₂.2 fun j hj => hAW₀ j (mem_iUnion₂.2 ⟨i, Ne.symm hj, hy⟩)⟩,
      (hAe i hy).1, mem_ball.2 ((hAe i hy).2.trans_lt (hpos i ⟨y, hy⟩).2.1)⟩
  have hUdisj : Pairwise (Disjoint on U) := fun i j hij => disjoint_left.2 fun y hi hj => by
    simp only [U] at hi hj
    split_ifs at hi hj
    all_goals first
      | exact hi.elim
      | exact hj.elim
      | exact disjoint_left.1 (hUW₀ i) hi.1.1 (mem_iInter₂.1 hj.1.2 i hij)
  have hnhds : (v '' (⋃ i, U i)ᶜ)ᶜ ∈ 𝓝 (Circle.exp τ) := by
    refine ((isOpen_iUnion hU).isClosed_compl.isCompact.image v.continuous).isClosed.isOpen_compl
      |>.mem_nhds ?_
    rintro ⟨y, hy, hvy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hvy)
    exact hy (mem_iUnion.2 ⟨i, hAU i hi⟩)
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.1 (Circle.exp.continuous.tendsto τ hnhds)
  set ε := min (d / 2) 1
  have hε : 0 < ε := lt_min (half_pos hd) one_pos
  have hεπ : ε < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  set k : Circle → ℝ := fun z =>
    2 * Real.pi * max 0 (min 1 ((Complex.arg z + ε) / (2 * ε))) - Complex.arg z
  have hk := continuous_ramp hε hεπ
  let w : C(Y, Circle) := v * ContinuousMap.const Y (Circle.exp τ)⁻¹
  let F : C(Y, ℝ) := ⟨fun y => k (w y), hk.comp w.continuous⟩
  let E : C(Y, Circle) := ⟨fun y => Circle.exp (F y), Circle.exp.continuous.comp F.continuous⟩
  suffices hwE : IsNull (w * E) by
    have hE : IsNull E := ⟨F, fun _ => rfl⟩
    have := (hwE.mul hE.inv).mul (isNull_const (Circle.exp τ))
    rwa [mul_inv_cancel_right, show w * ContinuousMap.const Y (Circle.exp τ) = v by
      ext y; simp [w]] at this
  set u₀ := w * E
  have hband : ∀ y, u₀ y ≠ 1 → |Complex.arg (w y)| < ε := fun y hy => by
    by_contra hle
    refine hy ?_
    change w y * Circle.exp (k (w y)) = 1
    conv_lhs => arg 1; rw [← Circle.exp_arg (w y)]
    rw [← Circle.exp_add]
    simp only [k, add_sub_cancel]
    rcases le_abs'.1 (not_lt.1 hle) with h | h
    · rw [max_eq_left (le_trans (min_le_right _ _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))), mul_zero, Circle.exp_zero]
    · rw [min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one,
        mul_one, Circle.exp_two_pi]
  have hbandU : ∀ y, |Complex.arg (w y)| ≤ ε → y ∈ ⋃ i, U i := fun y hy => by
    by_contra hy'
    have hvy : v y = Circle.exp (τ + Complex.arg (w y)) := by
      rw [Circle.exp_add, Circle.exp_arg]
      simp [w]
    exact hdU (show τ + Complex.arg (w y) ∈ ball τ d by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
      linarith [min_le_left (d / 2) 1]) ⟨y, hy', hvy⟩
  have hclosed : IsClosed {y | |Complex.arg (w y)| ≤ ε} := by
    have : {y | |Complex.arg (w y)| ≤ ε} = w ⁻¹' (Circle.exp '' Icc (-ε) ε) := by
      ext y
      refine ⟨fun h => ⟨_, abs_le.1 h, Circle.exp_arg _⟩, ?_⟩
      rintro ⟨t, ht, htw⟩
      change |Complex.arg (w y)| ≤ ε
      rw [← htw, Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])]
      exact abs_le.2 ht
    rw [this]
    exact (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage w.continuous
  let u : ι → C(Y, Circle) := fun i => ⟨fun y => if y ∈ U i then u₀ y else 1,
    continuous_iff_continuousAt.2 fun y => by
      by_cases hy : y ∈ ⋃ j, U j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        rcases eq_or_ne j i with rfl | hji
        · exact u₀.continuous.continuousAt.congr
            (eventually_of_mem ((hU j).mem_nhds hj) fun z hz => (if_pos hz).symm)
        · exact continuousAt_const.congr (eventually_of_mem ((hU j).mem_nhds hj) fun z hz =>
            (if_neg (disjoint_left.1 (hUdisj hji) hz)).symm)
      · refine (continuousAt_const (y := (1 : Circle))).congr
          (eventually_of_mem (hclosed.isOpen_compl.mem_nhds fun h => hy (hbandU y h))
            fun z hz => ?_)
        change (1 : Circle) = if z ∈ U i then u₀ z else 1
        split_ifs
        · by_contra h
          exact hz (hband z (Ne.symm h)).le
        · rfl⟩
  have hu : ∀ i, IsNull (u i) := fun i => by
    by_cases hne : (A i).Nonempty
    · obtain ⟨h0, h1, h2⟩ := hpos i hne
      refine isNull_of_eq_one_off (h0.trans h1.le) h2 (he i) fun y hy => if_neg fun hyU => ?_
      simp only [U, if_pos hne] at hyU
      exact (hy hyU.2.1).not_ge hyU.2.2.le
    · rw [show u i = 1 from ContinuousMap.ext fun y => if_neg (by simp [U, hne])]
      exact isNull_one
  have hprod : u₀ = ∏ i, u i := by
    ext1 y
    rw [ContinuousMap.prod_apply]
    by_cases hy : y ∈ ⋃ j, U j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rw [Fintype.prod_eq_single j fun i hi =>
        show u i y = 1 from if_neg (disjoint_left.1 (hUdisj hi.symm) hj)]
      exact (if_pos hj).symm
    · rw [Finset.prod_eq_one fun i _ => show u i y = 1 from
        if_neg fun h => hy (mem_iUnion.2 ⟨i, h⟩)]
      by_contra h
      exact hy (hbandU y (hband y h).le)
  rw [hprod]
  exact Finset.prod_induction _ IsNull (fun _ _ => IsNull.mul) isNull_one fun i _ => hu i

end StableMappingClass.Recon
