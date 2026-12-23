/-
The heat equation along a Ricci flow on a closed manifold.
-/
import Canon.Lemmas.Riemannian.Global.ConjugateHeat
import Canon.Lemmas.Riemannian.Entropy.Local.CoordinateGradient
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Surgery.Shi.Step

/-!
# The heat equation along a Ricci flow

* `Riemannian.Global.exists_heat`: solutions of `∂h = Δh` on `[0, T]` with given initial values.
* `Riemannian.Global.le_of_heat`, `le_of_le_heat`: they stay within the bounds of the initial
  values.
* `Riemannian.Global.sub_mul_gradInner_le_of_heat`, `mul_gradInner_le_of_heat`: Hamilton's
  estimate `(t - a) |dh|² ≤ -h² log h`, kept from the time `0` for `a ≤ 0` and true at all times
  for `a = 0`, with no condition on the curvature.
* `Riemannian.Global.sub_mul_le_of_heat`: `h ≥ η - A t` for a cutoff `η` with barriers that is
  below `h` at time `0`.
* `Riemannian.Global.sub_mul_le_of_heat_of_le_lap`: the same for a fixed smooth function with
  Laplacians at least `-A`.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Parabolic (IsSolutionOnManifold IsEllipticFamily)

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {T : ℝ} {h : ℝ → M → ℝ}

/-- The Laplacians of a Ricci flow form an elliptic family. -/
theorem isEllipticFamily_lap (hG : IsRicciFlowOn G I) (hsub : Icc 0 T ⊆ I) :
    IsEllipticFamily n T (fun s => lap (G s)) := by
  refine ⟨fun x => ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hF := hG.isMetricFamilyOn_chart he
  have hpr : Icc 0 T ×ˢ e.target ⊆ I ×ˢ e.target := prod_mono hsub subset_rfl
  refine ⟨fun i j p => Coord.ginv (chartMetric (G p.1).inner e) i j p.2,
    fun k p => -∑ i, ∑ j, Coord.ginv (chartMetric (G p.1).inner e) i j p.2 *
      Coord.gamma (chartMetric (G p.1).inner e) k i j p.2,
    fun _ => 0, fun i j => (hF.contDiffOn_ginv i j).mono hpr,
    fun k => ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hF.contDiffOn_ginv i j).mul (hF.contDiffOn_gamma k i j)).neg).mono hpr,
    contDiffOn_const, fun s hs y hy => ?_⟩
  have hm := isMetricOn_chartMetric (G s) he
  refine ⟨fun i j => Coord.ginv_symm hm y i j, fun ξ hξ => ?_, fun u hu => ?_⟩
  · have hp := (Matrix.posDef_iff_dotProduct_mulVec.1 (Coord.posDef_gram hm hy).inv).2 hξ
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hp
    refine lt_of_lt_of_eq hp (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [Coord.ginv]
    ring
  · rw [← Coord.lap_eq_coordOp e.open_target (contDiffOn_comp_symm he hu) hy, zero_mul, add_zero,
      lap_eq (G s) he (e.map_target hy) ((hu _).of_le (WithTop.coe_le_coe.2 le_top)),
      e.right_inv hy]

/-- In a chart a solution of the heat equation solves it in coordinates. -/
theorem hasDerivWithinAt_heat_chart (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {t : ℝ} (ht : t ∈ Icc 0 T)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ e.target) :
    HasDerivWithinAt (fun s => h s (e.symm z))
      (Coord.lap (chartMetric (G t).inner e) (h t ∘ e.symm) z) (Icc 0 T) t := by
  refine (hh.equation t ht (e.symm z)).congr_deriv ?_
  show lap (G t) (h t) (e.symm z) = _
  rw [lap_eq (G t) he (e.map_target hz)
    ((hh.contMDiff ht _).of_le (WithTop.coe_le_coe.2 le_top)), e.right_inv hz]

variable [CompactSpace M]

/-- The heat equation has a solution with any smooth initial value. -/
theorem exists_heat [T2Space M] (hG : IsRicciFlowOn G I) (hsub : Icc 0 T ⊆ I) (hT : 0 < T)
    {h₀ : M → ℝ} (h₀s : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h₀) :
    ∃ h, IsSolutionOnManifold n (fun s => lap (G s)) 0 T h ∧ h 0 = h₀ :=
  (isEllipticFamily_lap hG hsub).exists_solution hT h₀s

omit [CompactSpace M] in
/-- A solution of the heat equation is continuous in time and point together. -/
theorem continuousOn_of_heat (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h) :
    ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ univ) :=
  continuousOn_of_chart (u := h) (F := fun e s z => h s (e.symm z))
    (fun e he => (hh.contDiffOn e he).continuousOn)
    fun e _ s _ z hz => by rw [e.left_inv hz]

/-- A solution of the heat equation stays above a lower bound of its initial values. -/
theorem le_of_le_heat (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h) {c : ℝ}
    (h0 : ∀ x, c ≤ h 0 x) {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) : c ≤ h t x := by
  refine MaximumPrinciple.le_of_nonneg (continuousOn_of_heat hh)
    (u' := fun s z => lap (G s) (h s) z) (fun s hs z => (hh.equation s ⟨hs.1.le, hs.2⟩ z).mono
      (Icc_subset_Icc_right hs.2)) (fun s hs z hz => ?_) h0 ht x
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) z
  have hsl := hh.contMDiff (Ioc_subset_Icc_self hs)
  exact (pd_eq_zero_and_lap_nonneg_of_isMin (G s) he (mem_chart_source _ z) (v := h s)
    ((contDiffOn_comp_symm he hsl).of_le (WithTop.coe_le_coe.2 le_top))
    (fun w hw => by rw [Function.comp_apply, (chartAt _ z).left_inv hw]) hz).2

/-- A solution of the heat equation stays below an upper bound of its initial values. -/
theorem le_of_heat (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h) {c : ℝ}
    (h0 : ∀ x, h 0 x ≤ c) {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) : h t x ≤ c := by
  have hlap : ∀ s ∈ Icc 0 T, ∀ z, lap (G s) (fun w => -h s w) z = -lap (G s) (h s) z :=
    fun s _ z => Coord.lap_neg _ _ _
  have hneg : IsSolutionOnManifold n (fun s => lap (G s)) 0 T (fun s z => -h s z) :=
    ⟨fun e he => (hh.contDiffOn e he).neg, fun s hs z =>
      (hh.equation s hs z).neg.congr_deriv (hlap s hs z).symm⟩
  linarith [le_of_le_heat hneg (c := -c) (fun z => neg_le_neg (h0 z)) ht x]

/-- **Hamilton's estimate is kept**: if a positive solution of the heat equation along a Ricci
flow has `(t - a) |dh|² ≤ -h² log h` at `t = 0` for some `a ≤ 0`, it has it at all later times,
whatever the curvature. -/
theorem sub_mul_gradInner_le_of_heat (hG : IsRicciFlowOn G (Icc 0 T))
    (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h) (hpos : ∀ x, 0 < h 0 x) {a : ℝ}
    (ha : a ≤ 0)
    (h0 : ∀ x, -a * gradInner (G 0) (h 0) (h 0) x ≤ -(h 0 x ^ 2 * Real.log (h 0 x)))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) :
    (t - a) * gradInner (G t) (h t) (h t) x ≤ -(h t x ^ 2 * Real.log (h t x)) := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
    ((hh.contMDiff (left_mem_Icc.2 (ht.1.trans ht.2))).continuous).continuousOn
  have hp : ∀ s ∈ Icc 0 T, ∀ z, 0 < h s z := fun s hs z =>
    (hpos x₀).trans_le (le_of_le_heat hh (fun w => hx₀ (mem_univ w)) hs z)
  set u : ℝ → M → ℝ := fun s z =>
    -((s - a) * (gradInner (G s) (h s) (h s) z * (h s z)⁻¹) + h s z * Real.log (h s z))
  set F : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun e s => Coord.gradientQuantity (chartMetric (G s).inner e) (s - a) (h s ∘ e.symm)
  have hu : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ Icc 0 T, ∀ z ∈ e.source,
      u s z = -F e s (e z) := fun e he s hs z hz => by
    have hc := (hh.contMDiff hs z).of_le
      (WithTop.coe_le_coe.2 le_top : (1 : ℕ∞ω) ≤ ∞)
    simp only [u, F, Coord.gradientQuantity, Function.comp_apply, e.left_inv hz,
      gradInner_eq (G s) he hz hc hc]
  have hFs : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F e p.1 p.2) (Icc 0 T ×ˢ e.target) := fun e he => by
    have hF := hG.isMetricFamilyOn_chart he
    have hfs := hh.contDiffOn e he
    have hne : ∀ p ∈ Icc 0 T ×ˢ e.target, h p.1 (e.symm p.2) ≠ 0 := fun p hp' =>
      (hp _ hp'.1 _).ne'
    exact ((contDiffOn_fst.sub contDiffOn_const).mul
      ((hF.contDiffOn_gradInner (F := fun s z => h s (e.symm z)) (H := fun s z => h s (e.symm z))
        hfs hfs).mul (hfs.inv hne))).add (hfs.mul (hfs.log hne))
  have hder : ∀ s ∈ Icc 0 T, ∀ z, ∃ d, HasDerivWithinAt (fun r => u r z) (-d) (Icc 0 T) s ∧
      d ≤ Coord.lap (chartG (G s) z) (F (chartAt (EuclideanSpace ℝ (Fin n)) z) s)
        (chartPt z) := by
    intro s hs z
    set e := chartAt (EuclideanSpace ℝ (Fin n)) z
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ z
    have hz : z ∈ e.source := mem_chart_source _ z
    obtain ⟨d, hd, hle⟩ := (hG.isFlowOn_chart he).exists_hasDerivWithinAt_gradientQuantity
      hG.ordConnected hG.nontrivial (F := fun r w => h r (e.symm w)) (hh.contDiffOn e he)
      (fun w _ => hp s hs _) (fun w hw => hasDerivWithinAt_heat_chart hh he hs hw) hs (a := a)
      (ha.trans hs.1) (e.map_source hz)
    exact ⟨d, hd.neg.congr_of_mem (fun r hr => hu e he r hr z hz) hs, hle⟩
  choose! d hd hle using hder
  have hm := MaximumPrinciple.le_of_nonneg (u := u) (u' := fun s z => -d s z) (a := 0) (b := T)
    (m := 0) (continuousOn_of_chart (u := u) (F := fun e s z => -F e s z)
      (fun e he => (hFs e he).continuousOn.neg) hu)
    (fun s hs z => (hd s (Ioc_subset_Icc_self hs) z).mono (Icc_subset_Icc_right hs.2))
    (fun s hs z hz => ?_) (fun z => ?_) ht x
  · have hpos' : 0 < h t x := hp t ht x
    simp only [u] at hm
    have := mul_le_mul_of_nonneg_left hm hpos'.le
    field_simp at this
    nlinarith
  · have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) z
    have h2 := (pd_eq_zero_and_lap_nonneg_of_isMin (G s) he (mem_chart_source _ z) (v := u s)
      (f := fun w => -F (chartAt (EuclideanSpace ℝ (Fin n)) z) s w)
      ((Coord.contDiffOn_slice (F := fun r w => -F (chartAt (EuclideanSpace ℝ (Fin n)) z) r w)
        (hFs _ he).neg hs').of_le (WithTop.coe_le_coe.2 le_top))
      (hu _ he s hs') hz).2
    rw [Coord.lap_neg] at h2
    linarith [hle s hs' z, show Coord.lap (chartG (G s) z)
      (F (chartAt (EuclideanSpace ℝ (Fin n)) z) s) (chartPt z) ≤ 0 from neg_nonneg.1 h2]
  · have hz := hpos z
    have := h0 z
    simp only [u, zero_sub]
    rw [neg_nonneg]
    refine nonpos_of_mul_nonpos_right (a := h 0 z) ?_ hz
    rw [mul_add, show h 0 z * (-a * (gradInner (G 0) (h 0) (h 0) z * (h 0 z)⁻¹)) =
      -a * gradInner (G 0) (h 0) (h 0) z by field_simp]
    linarith

/-- **Hamilton's gradient estimate**: a solution of the heat equation along a Ricci flow with
values in `(0, 1]` has `t |dh|² ≤ -h² log h`, whatever the curvature. -/
theorem mul_gradInner_le_of_heat (hG : IsRicciFlowOn G (Icc 0 T))
    (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h) (hpos : ∀ x, 0 < h 0 x)
    (h1 : ∀ x, h 0 x ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) :
    t * gradInner (G t) (h t) (h t) x ≤ -(h t x ^ 2 * Real.log (h t x)) := by
  have h0 : ∀ z, h 0 z ^ 2 * Real.log (h 0 z) ≤ 0 := fun z =>
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Real.log_nonpos (hpos z).le (h1 z))
  simpa using sub_mul_gradInner_le_of_heat hG hh hpos (a := 0) le_rfl
    (fun z => by simpa using h0 z) ht x

/-- **A lower bound by a cutoff**: a nonnegative solution of the heat equation that is above a
cutoff with barriers at time `0` is above the cutoff less `A t` afterwards. -/
theorem sub_mul_le_of_heat (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h)
    (hnn : ∀ x, 0 ≤ h 0 x) {A : ℝ} (hA : 0 ≤ A) {η : ℝ → M → ℝ}
    (hη : Shi.IsBarrierCutoff G 0 T A η) (h0 : ∀ x, η 0 x ≤ h 0 x) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : M) : η t x - A * t ≤ h t x := by
  suffices H : ∀ ε > 0, 0 ≤ h t x - η t x + (A + ε) * t by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := H (δ / (t + 1)) (div_pos hδ (by linarith [ht.1]))
    have : δ / (t + 1) * t ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [ht.1])]
      nlinarith
    linarith
  intro ε hε
  by_contra hcon
  rw [not_le] at hcon
  set v : ℝ × M → ℝ := fun p => h p.1 p.2 - η p.1 p.2 + (A + ε) * p.1
  have hvc : ContinuousOn v (Icc 0 T ×ˢ univ) :=
    ((continuousOn_of_heat hh).sub hη.continuousOn).add
      (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨s, z⟩, ⟨hs, -⟩, hmin⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(t, x), ht, mem_univ _⟩ hvc
  have hneg : v (s, z) < 0 := (hmin (show (t, x) ∈ _ from ⟨ht, mem_univ _⟩)).trans_lt hcon
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun he => ?_
    subst he
    simp only [v] at hneg
    linarith [h0 z]
  have hsI : s ∈ Ioc 0 T := ⟨hs0, hs.2⟩
  have hηpos : 0 < η s z := by
    have := le_of_le_heat hh hnn hs z
    simp only [v] at hneg
    nlinarith
  obtain ⟨V, χ, χ', hVo, hzV, hχs, hχz, hχle, hχt, hχ', -, hheat⟩ :=
    hη.exists_barrier s hsI z hηpos
  set e := chartAt (EuclideanSpace ℝ (Fin n)) z
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ z
  have hy : chartPt z ∈ e.target := chartPt_mem z
  have hzy : e.symm (chartPt z) = z := e.left_inv (mem_chart_source _ z)
  -- backwards in time
  have htime : 0 ≤ -(lap (G s) (h s) z - χ' + (A + ε)) := by
    have hd : HasDerivWithinAt (fun r => -(h r z - χ r (chartPt z) + (A + ε) * r))
        (-(lap (G s) (h s) z - χ' + (A + ε))) (Icc 0 s) s := by
      refine ((((hh.equation s hs z).mono (Icc_subset_Icc_right hs.2)).sub hχ').add ?_).neg
      simpa using ((hasDerivAt_id s).const_mul (A + ε)).hasDerivWithinAt (s := Icc 0 s)
    refine Shi.deriv_nonneg_of_le_left hs0 hd ?_
    filter_upwards [hχt, self_mem_nhdsWithin] with r hr hrI
    have h1 : v (s, z) ≤ v (r, z) := hmin
      (show (r, z) ∈ _ from ⟨⟨hrI.1, hrI.2.trans hs.2⟩, mem_univ _⟩)
    simp only [v] at h1
    rw [hχz]
    linarith
  -- in space
  set U := e.target ∩ V
  have hUo : IsOpen U := e.open_target.inter hVo
  have hsl : ContDiffOn ℝ ∞ (h s ∘ e.symm) e.target :=
    contDiffOn_comp_symm he (hh.contMDiff hs)
  have hloc : IsLocalMin (fun w => (h s ∘ e.symm) w - χ s w) (chartPt z) := by
    filter_upwards [hχle] with w hw
    have h1 : v (s, z) ≤ v (s, e.symm w) :=
      hmin (show (s, e.symm w) ∈ _ from ⟨hs, mem_univ _⟩)
    simp only [v] at h1
    simp only [Function.comp_apply, hzy, hχz]
    linarith
  have hspace : Coord.lap (chartG (G s) z) (χ s) (chartPt z) ≤ lap (G s) (h s) z := by
    have hd : ContDiffOn ℝ ∞ (fun w => (h s ∘ e.symm) w - χ s w) U :=
      (hsl.mono inter_subset_left).sub (hχs.mono inter_subset_right)
    have h1 := Coord.lap_nonneg_of_isLocalMin ((isMetricOn_chartG (G s) z))
      hy ((hd.contDiffAt (hUo.mem_nhds ⟨hy, hzV⟩)).of_le (WithTop.coe_le_coe.2 le_top)) hloc
    rw [show (fun w => (h s ∘ e.symm) w - χ s w) = (h s ∘ e.symm) - χ s from rfl,
      Coord.lap_sub hUo (hsl.mono inter_subset_left) (hχs.mono inter_subset_right) ⟨hy, hzV⟩] at h1
    exact le_of_sub_nonneg h1
  linarith

/-- **A lower bound by a fixed function**: a solution of the heat equation that is above a smooth
function at time `0` is above it less `A t` afterwards, if the Laplacians of the function are at
least `-A`. -/
theorem sub_mul_le_of_heat_of_le_lap (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h)
    {η : M → ℝ} (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) {A : ℝ}
    (hlap : ∀ s ∈ Icc 0 T, ∀ x, -A ≤ lap (G s) η x) (h0 : ∀ x, η x ≤ h 0 x) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : M) : η x - A * t ≤ h t x := by
  have := MaximumPrinciple.le_of_nonneg (u := fun s z => h s z - η z + A * s) (a := 0) (b := T)
    (m := 0) (u' := fun s z => lap (G s) (h s) z + A)
    (((continuousOn_of_heat hh).sub (hη.continuous.comp continuous_snd).continuousOn).add
      (continuous_const.mul continuous_fst).continuousOn)
    (fun s hs z => ?_) (fun s hs z hz => ?_) (fun z => by simpa using h0 z) ht x
  · linarith
  · simpa using (((hh.equation s ⟨hs.1.le, hs.2⟩ z).mono (Icc_subset_Icc_right hs.2)).sub_const
      (η z)).fun_add ((hasDerivAt_id s).const_mul A).hasDerivWithinAt
  · set e := chartAt (EuclideanSpace ℝ (Fin n)) z
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ z
    have hsl := contDiffOn_comp_symm he (hh.contMDiff (Ioc_subset_Icc_self hs))
    have hηl := contDiffOn_comp_symm he hη
    have h2 := (pd_eq_zero_and_lap_nonneg_of_isMin (G s) he (mem_chart_source _ z)
      (v := fun w => h s w - η w) (f := (h s ∘ e.symm) - (η ∘ e.symm))
      ((hsl.sub hηl).of_le (WithTop.coe_le_coe.2 le_top))
      (fun w hw => by simp [e.left_inv hw]) fun w => by linarith [hz w]).2
    rw [Coord.lap_sub e.open_target hsl hηl (e.map_source (mem_chart_source _ z))] at h2
    linarith [show Coord.lap (chartMetric (G s).inner e) (h s ∘ e.symm) (e z) = lap (G s) (h s) z
      from rfl, show Coord.lap (chartMetric (G s).inner e) (η ∘ e.symm) (e z) = lap (G s) η z
      from rfl, hlap s (Ioc_subset_Icc_self hs) z]

end Riemannian.Global
