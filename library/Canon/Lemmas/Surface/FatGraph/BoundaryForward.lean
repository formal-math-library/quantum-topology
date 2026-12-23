/-
Orientation-preserving maps keep the direction of the boundary cycles.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryImage
import Canon.Lemmas.Surface.FatGraph.ChartSign
import Canon.Lemmas.Surface.FatGraph.StripCharts

/-!
# The direction of the boundary cycles

The charts of the half-cylinders of a thickened graph which is a connected oriented surface all
have one sign against the orientation, so an orientation-preserving homeomorphism winds every end
forwards over its image.

* `Surface.FatGraph.endSign_eq`: the ends all have one sign.
* `Surface.FatGraph.winding_eq_one`: the ends of an orientation-preserving map wind forwards.
* `Surface.FatGraph.Represents.exists_boundaryPerm_forward`: the blow-up of a representative
  carries every boundary cycle to one, forwards.
-/

noncomputable section

open unitInterval NNReal Set
open scoped Manifold Topology

namespace Surface

namespace FatGraph

variable {G : FatGraph} {d e : G.Dart}

theorem hasDerivAt_discMap (n : ℕ) (w : ℂ) :
    HasDerivAt (discMap n) (discMap n w * (2 * Real.pi * Complex.I / n)) w :=
  (hasDerivAt_mul_const (2 * Real.pi * Complex.I / n : ℂ)).cexp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => by rw [discMap, mul_comm]) |>.congr_deriv (by
      rw [discMap, mul_comm w])

theorem isOrientationPreservingAt_discMap_comp {n : ℕ} (hn : 0 < n) {g : ℂ → ℂ} {c w : ℂ}
    (hc : c ≠ 0) (hg : HasDerivAt g c w) (hgc : Continuous g) :
    IsOrientationPreservingAt (discMap n ∘ g) w :=
  Complex.isOrientationPreservingAt_of_hasDerivAt ((hasDerivAt_discMap n (g w)).comp w hg)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero Complex.two_pi_I_ne_zero (Nat.cast_ne_zero.2 hn.ne'))) hc)
    (Filter.Eventually.of_forall fun _ => ((continuous_discMap n).comp hgc).continuousAt)

theorem eventually_re_mem_Ioo {w : ℂ} (h : w.re ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 w, z.re ∈ Ioo (0 : ℝ) 1 :=
  Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)

/-- Above the graph the band of an edge reads in an end forwards. -/
theorem localSign_endChart_edgeChart {j : ℤ} (hj : G.cycleDart e j = d) {w : ℂ}
    (hre : w.re ∈ Ioo (0 : ℝ) 1) (him : 0 < w.im) :
    Complex.localSign (G.endChart e ∘ (G.edgeChart d).symm) w = 1 := by
  refine if_pos ((isOrientationPreservingAt_discMap_comp (cyclePeriod_pos e) one_ne_zero
    ((hasDerivAt_id w).add_const (j : ℂ)) (by fun_prop)).congr ?_)
  filter_upwards [eventually_re_mem_Ioo hre,
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds him)] with z hz hz'
  simp only [Function.comp_apply, edgeChart_symm_apply, id_eq, endChart_apply,
    edgePoint_eq_planeStrip hj hz.1.le hz.2.le hz'.le]
  exact (endDisc_planeStrip (by simpa using hz')).symm

/-- Below the graph the band of an edge reads in the end of the reversed dart forwards. -/
theorem localSign_endChart_τ_edgeChart {w : ℂ} (hre : w.re ∈ Ioo (0 : ℝ) 1) (him : w.im < 0) :
    Complex.localSign (G.endChart (G.τ d) ∘ (G.edgeChart d).symm) w = 1 := by
  refine if_pos ((isOrientationPreservingAt_discMap_comp (cyclePeriod_pos (G.τ d))
    (neg_ne_zero.2 one_ne_zero) ((hasDerivAt_id w).const_sub 1) (by fun_prop)).congr ?_)
  filter_upwards [eventually_re_mem_Ioo hre,
    Complex.continuous_im.continuousAt.eventually (gt_mem_nhds him)] with z hz hz'
  simp only [Function.comp_apply, edgeChart_symm_apply, id_eq, endChart_apply,
    edgePoint_eq_planeStrip_τ hz.1.le hz.2.le hz']
  exact (endDisc_planeStrip (by simpa using hz')).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S}

variable (o) in
/-- The sign of the chart of an end against the orientation. -/
def endSign (θ : G.Thickening ≃ₜ S) (d : G.Dart) : ℝ :=
  chartSign o θ (G.endChart d) (G.planeStrip d Complex.I)

theorem chartSign_endChart (θ : G.Thickening ≃ₜ S) {z : G.Thickening} (hz : z ∈ G.endSet d) :
    chartSign o θ (G.endChart d) z = endSign o θ d :=
  chartSign_eq_of_isPreconnected θ _ (isPreconnected_endSet d) subset_rfl hz
    (planeStrip_mem_endSet (by simp))

/-- The sign of the band of an edge is that of the ends on both of its sides. -/
theorem endSign_eq_edge (θ : G.Thickening ≃ₜ S) (d : G.Dart) :
    (∀ e, G.OnCycle e d → endSign o θ e = endSign o θ d) ∧
      endSign o θ (G.τ d) = endSign o θ d := by
  set z₀ : G.Thickening := G.edgePoint d ⟨1 / 2, 1⟩
  have hmem : ∀ y : ℝ, G.edgePoint d ⟨1 / 2, y⟩ ∈ G.edgeSet d := fun y =>
    (G.edgeChart d).map_target (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  have hinv : ∀ y : ℝ, G.edgeChart d (G.edgePoint d ⟨1 / 2, y⟩) = ⟨1 / 2, y⟩ := fun y =>
    (G.edgeChart d).right_inv (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  have up : ∀ e, G.OnCycle e d → endSign o θ e = chartSign o θ (G.edgeChart d) z₀ := by
    rintro e ⟨j, hj⟩
    have hz : z₀ ∈ G.endSet e := by
      simp only [z₀]
      rw [edgePoint_eq_planeStrip hj (by norm_num) (by norm_num) zero_le_one]
      exact planeStrip_mem_endSet (by simp)
    rw [← chartSign_endChart θ hz, chartSign_change θ (χ := G.edgeChart d) (χ' := G.endChart e)
        (hmem 1) hz, hinv,
      localSign_endChart_edgeChart hj (by norm_num) one_pos, mul_one]
  refine ⟨fun e he => (up e he).trans (up d (onCycle_refl d)).symm, ?_⟩
  have hz : G.edgePoint d ⟨1 / 2, -1⟩ ∈ G.endSet (G.τ d) := by
    rw [edgePoint_eq_planeStrip_τ (by norm_num) (by norm_num) (by simp)]
    exact planeStrip_mem_endSet (by simp)
  rw [← chartSign_endChart θ hz, up d (onCycle_refl d),
    chartSign_eq_of_isPreconnected θ _ (isPreconnected_edgeSet d) subset_rfl (hmem 1) (hmem (-1)),
    chartSign_change θ (χ := G.edgeChart d) (χ' := G.endChart (G.τ d)) (hmem (-1)) hz, hinv,
    localSign_endChart_τ_edgeChart (by norm_num) (by norm_num), mul_one]

/-- All ends of a connected thickened graph have one sign. -/
theorem endSign_eq [PreconnectedSpace S] (θ : G.Thickening ≃ₜ S) (d e : G.Dart) :
    endSign o θ d = endSign o θ e := by
  have : PreconnectedSpace G.Thickening :=
    θ.symm.surjective.denseRange.preconnectedSpace θ.symm.continuous
  have hτ : ∀ a, endSign o θ (G.τ a) = endSign o θ a := fun a => (endSign_eq_edge θ a).2
  have hnext : ∀ a, endSign o θ (G.next a) = endSign o θ a := fun a =>
    ((endSign_eq_edge θ (G.next a)).1 a (onCycle_next_iff.2 (onCycle_refl a))).symm
  let A : Set G.Thickening := {z | Quot.lift (fun p => endSign o θ p.1 = endSign o θ d)
    (by rintro _ _ (⟨a, t⟩ | ⟨a, y⟩) <;> simp [hτ, hnext]) z}
  have hA : IsClopen A := by
    have h : IsClopen (Quot.mk G.StripGlue ⁻¹' A) :=
      (isClopen_discrete {a | endSign o θ a = endSign o θ d}).preimage continuous_fst
    exact ⟨isQuotientMap_quot_mk.isClosed_preimage.1 h.1,
      isQuotientMap_quot_mk.isOpen_preimage.1 h.2⟩
  have := (hA.eq_univ ⟨Thickening.mk d 0 0, rfl⟩).symm.subset
    (mem_univ (Thickening.mk e 0 0))
  exact (show endSign o θ e = endSign o θ d from this).symm

/-- An orientation-preserving homeomorphism winds the high circle of every end forwards. -/
theorem winding_eq_one [PreconnectedSpace S] {θ : G.Thickening ≃ₜ S} {φ : S ≃ₜ S}
    (hφ : o.HomeomorphPreserves o φ) {Φ : G.Thickening ≃ₜ G.Thickening}
    (hθ : ∀ z, θ (Φ z) = φ (θ z)) {d d' : G.Dart} {Y : ℝ≥0} {k : ℤ}
    (hmem : ∀ z ∈ G.endSet d, Y < G.height z → Φ z ∈ G.endSet d')
    (hwind : ∀ y, Y < y → ∃ F : C(ℝ, ℝ),
      (∀ x, Φ (G.stripPoint d x y) = G.stripPoint d' (F x) (G.height (Φ (G.stripPoint d x y)))) ∧
      ∀ x, F (x + G.cyclePeriod d) = F x + k * G.cyclePeriod d') : k = 1 := by
  classical
  set χ := G.endChart d
  set χ' := G.endChart d'
  set n : ℕ := G.cyclePeriod d
  set n' : ℕ := G.cyclePeriod d'
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (cyclePeriod_pos d)
  have hn' : (0 : ℝ) < n' := Nat.cast_pos.2 (cyclePeriod_pos d')
  set ρ : ℝ := Real.exp (-(2 * Real.pi / n) * ((Y : ℝ) + 1))
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2
    (by rw [neg_mul, neg_lt_zero]; exact mul_pos (div_pos Real.two_pi_pos hn) (by positivity))
  -- small points are high
  have hheight : ∀ {R : ℝ} {q : ℂ}, q ∈ Metric.ball (0 : ℂ) 1 \ {0} →
      ‖q‖ < Real.exp (-(2 * Real.pi / n) * R) → R < (G.height (χ.symm q) : ℝ) := by
    intro R q hq hlt
    have h := norm_endDisc (d := d) (χ.symm q)
    rw [← endChart_apply, χ.right_inv hq] at h
    rw [h, Real.exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff] at hlt
    exact lt_of_mul_lt_mul_left hlt (div_pos Real.two_pi_pos hn).le
  have htarget : ∀ {q : ℂ}, q ∈ Metric.ball (0 : ℂ) ρ → q ≠ 0 →
      q ∈ Metric.ball (0 : ℂ) 1 \ {0} ∧ Φ (χ.symm q) ∈ G.endSet d' := by
    intro q hq h0
    have hq' : q ∈ Metric.ball (0 : ℂ) 1 \ {0} := ⟨Metric.ball_subset_ball hρ1.le hq, h0⟩
    refine ⟨hq', hmem _ (χ.map_target hq') ?_⟩
    have := hheight hq' (mem_ball_zero_iff.1 hq)
    exact NNReal.coe_lt_coe.1 (by linarith)
  let g : ℂ → ℂ := fun q => if q = 0 then 0 else χ' (Φ (χ.symm q))
  have hg0 : g 0 = 0 := if_pos rfl
  have hgne : ∀ q ∈ Metric.ball (0 : ℂ) ρ, q ≠ 0 → g q ≠ 0 := fun q hq h0 => by
    simp only [g, if_neg h0]
    exact (χ'.map_source (htarget hq h0).2).2
  have hev : ∀ {q : ℂ}, q ≠ 0 → g =ᶠ[𝓝 q] χ' ∘ Φ ∘ χ.symm := fun {q} h0 =>
    (isOpen_compl_singleton.eventually_mem h0).mono fun x hx => if_neg hx
  have hgc : ContinuousOn g (Metric.ball 0 ρ) := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : q = 0
    · subst h0
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, Real.exp (-(2 * Real.pi / n') * R) < ε := by
        have h1 : Filter.Tendsto (fun R : ℝ => Real.exp (-(2 * Real.pi / n') * R)) Filter.atTop
            (𝓝 0) := Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
              (neg_lt_zero.2 (div_pos Real.two_pi_pos hn')))
        obtain ⟨R, hR0, hR⟩ :=
          ((Filter.eventually_ge_atTop (0 : ℝ)).and (h1.eventually (gt_mem_nhds hε))).exists
        exact ⟨⟨R, hR0⟩, hR⟩
      obtain ⟨Y₁, hY₁⟩ := exists_height_lt Φ R
      refine ⟨min ρ (Real.exp (-(2 * Real.pi / n) * Y₁)), lt_min hρ (Real.exp_pos _),
        fun {x} hx => ?_⟩
      rw [hg0, dist_zero_right]
      by_cases hx0 : x = 0
      · simp [g, hx0, hε]
      rw [dist_zero_right] at hx
      obtain ⟨hxt, -⟩ := htarget (mem_ball_zero_iff.2 (hx.trans_le (min_le_left _ _))) hx0
      have hh := hY₁ _ (NNReal.coe_lt_coe.1 (hheight hxt (hx.trans_le (min_le_right _ _))))
      simp only [g, if_neg hx0, χ', endChart_apply, norm_endDisc]
      refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) hR
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hh.le)
        (div_pos Real.two_pi_pos hn').le
    · obtain ⟨hqt, hqΦ⟩ := htarget hq h0
      exact (ContinuousAt.comp (g := χ') (f := Φ ∘ χ.symm) (χ'.continuousAt hqΦ)
        (ContinuousAt.comp (g := Φ) (f := χ.symm) Φ.continuous.continuousAt
          (χ.continuousAt_symm hqt))).congr (hev h0).symm
  have hgi : InjOn g (Metric.ball 0 ρ) := by
    intro a ha b hb hab
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · rw [ha0, hb0]
    · rw [ha0, hg0] at hab
      exact absurd hab.symm (hgne b hb hb0)
    · rw [hb0, hg0] at hab
      exact absurd hab (hgne a ha ha0)
    · simp only [g, if_neg ha0, if_neg hb0] at hab
      exact χ.symm.injOn (htarget ha ha0).1 (htarget hb hb0).1
        (Φ.injective (χ'.injOn (htarget ha ha0).2 (htarget hb hb0).2 hab))
  -- the sign of the map of discs is one
  have hop : IsOrientationPreservingAt g 0 := by
    set q₀ : ℂ := ((ρ / 2 : ℝ) : ℂ)
    have hq₀ : q₀ ∈ Metric.ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
      exact half_lt_self hρ
    have hq0 : q₀ ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hρ).ne'
    obtain ⟨hqt, hqΦ⟩ := htarget hq₀ hq0
    have h1 := chartSign_map (χ := χ) (χ' := χ') hθ hφ (χ.map_target hqt) hqΦ
    rw [χ.right_inv hqt, chartSign_endChart θ hqΦ, chartSign_endChart θ (χ.map_target hqt),
      endSign_eq θ d' d, mul_eq_left₀ (show endSign o θ d ≠ 0 from chartSign_ne_zero _ _ _),
          ← Complex.localSign_congr
      (hev hq0), Complex.localSign_eq_of_isPreconnected Metric.isOpen_ball hgc hgi
      (convex_ball (0 : ℂ) ρ).isPreconnected subset_rfl hq₀ (Metric.mem_ball_self hρ)] at h1
    by_contra h
    rw [Complex.localSign, if_neg h] at h1
    norm_num at h1
  -- its winding number on a small circle is the winding number of the end
  obtain ⟨ε₀, hε₀, -, -, hwind₀⟩ := Complex.isOrientationPreservingAt_iff.1 hop
  obtain ⟨y, hy, hyε⟩ : ∃ y : ℝ≥0, Y + 1 < y ∧
      Real.exp (-(2 * Real.pi / n) * y) < ε₀ := by
    have h1 : Filter.Tendsto (fun R : ℝ => Real.exp (-(2 * Real.pi / n) * R)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.2 (div_pos Real.two_pi_pos hn)))
    obtain ⟨R, hR0, hR⟩ := ((Filter.eventually_gt_atTop ((Y : ℝ) + 1)).and
      (h1.eventually (gt_mem_nhds hε₀))).exists
    exact ⟨⟨R, ((add_nonneg Y.coe_nonneg zero_le_one).trans hR0.le)⟩, hR0, hR⟩
  obtain ⟨F, hF, hper⟩ := hwind y ((lt_add_one Y).trans hy)
  set r : ℝ := Real.exp (-(2 * Real.pi / n) * y)
  obtain ⟨f, hf, hhom⟩ := hwind₀ r (Real.exp_pos _) hyε
  have hy0 : 0 < (y : ℝ) := NNReal.coe_pos.2 (zero_le.trans_lt hy)
  let L : ℝ → ℝ := fun t => 2 * Real.pi / n' * F ((n : ℝ) / (2 * Real.pi) * t)
  have hL : ∀ t, Circle.exp (L t) = f (Circle.exp t) := fun t => by
    set x : ℝ := (n : ℝ) / (2 * Real.pi) * t
    have hq : (r : ℂ) * Circle.exp t = discMap n ⟨x, y⟩ := by
      rw [discMap_mk, mul_comm]
      congr 3
      simp only [x]
      field_simp
    have hqne : discMap n ⟨x, y⟩ ≠ 0 := Complex.exp_ne_zero _
    have hh : G.height (Φ (G.stripPoint d x y)) ≠ 0 := by
      intro h0
      obtain ⟨w, hw, he⟩ := exists_planeStrip_eq (hmem (G.stripPoint d x y)
        (stripPoint_mem_endSet (NNReal.coe_pos.1 hy0).ne')
        (by simpa using (lt_add_one Y).trans hy))
      rw [← he] at h0
      exact (Real.toNNReal_pos.2 hw).ne' h0
    set h : ℝ≥0 := G.height (Φ (G.stripPoint d x y))
    have hg : g (0 + r * Circle.exp t) - g 0 =
        (Real.exp (-(2 * Real.pi / n') * h) : ℂ) * Circle.exp (L t) := by
      have hP : G.planeStrip d ⟨x, y⟩ = G.stripPoint d x y := by simp [planeStrip]
      rw [zero_add, hq, hg0, sub_zero]
      simp only [g, if_neg hqne]
      rw [endChart_symm_discMap hy0, hP, hF x, endChart_apply]
      have hP' : G.planeStrip d' ⟨F x, h⟩ = G.stripPoint d' (F x) h := by simp [planeStrip]
      rw [← hP', endDisc_planeStrip (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hh)), discMap_mk,
        mul_comm]
    have h1 := hf (Circle.exp t)
    rw [hg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h1)
  have hdeg : Circle.degree f = k := by
    refine Circle.degree_eq_of_lift (F := L) (by fun_prop) hL (t := 0) ?_
    have h1 : (n : ℝ) / (2 * Real.pi) * (0 + 2 * Real.pi) = 0 + n := by field_simp; ring
    simp only [L, h1, mul_zero]
    rw [hper]
    field_simp
  rw [← hdeg, Circle.degree_eq_of_homotopic hhom, Circle.degree_id]

/-- The blow-up of a representative of a mapping class of a connected surface carries every
boundary cycle forwards to a boundary cycle, up to conjugation and backtracks, permuting them. -/
theorem Represents.exists_boundaryPerm_forward [PreconnectedSpace S]
    {f : HomeoMod o (∅ : Set S)} {g : FatMap G G} (h : Represents g f)
    {gb : WalkMap G.blowUp G.blowUp} (hw : gb.word = g.blowUpWord) (hb : gb.base = g.blowUpBase) :
    ∃ π : G.blowUp.Dart → G.blowUp.Dart,
      (∀ d e, G.blowUp.OnCycle d e ↔ G.blowUp.OnCycle (π d) (π e)) ∧
      (∀ d', ∃ d, G.blowUp.OnCycle (π d) d') ∧
      ∀ d, ∃ w, G.blowUp.IsWalk (gb.base d) w (π d) ∧
        G.blowUp.PathEquiv (gb.wordImage (G.blowUp.cycleWord d))
          (w ++ G.blowUp.cycleWord (π d) ++ G.blowUp.revWalk w) := by
  obtain ⟨θ, φ, hi⟩ := h.exists_isInducedBy hw hb
  obtain ⟨π, hπ, hsurj, hend⟩ := exists_endMap (θ.trans (φ.1.trans θ.symm))
  refine ⟨π, hπ, hsurj, fun d => ?_⟩
  obtain ⟨Y, k, hk, hmem, hF⟩ := hend d
  obtain ⟨E, hE, hper⟩ := hF (Y + 1) (lt_add_one Y)
  have hk1 : k = 1 := winding_eq_one (θ := θ) φ.2.1 (fun z => θ.apply_symm_apply _) hmem hF
  obtain ⟨w, L, hL, hw'⟩ := hi.exists_conj_cycleWord hk hE hper
  rcases hL with ⟨-, rfl⟩ | ⟨h', -⟩
  · exact ⟨w, hw'⟩
  · rw [hk1] at h'
    norm_num at h'

end FatGraph

end Surface

end
