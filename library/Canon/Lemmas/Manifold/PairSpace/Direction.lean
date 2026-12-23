/-
The direction from the first to the second of two points close to each other or to infinity.
-/
import Canon.Lemmas.Manifold.PairSpace.PolarRegular
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Directions between points close to each other or to infinity

In a three-manifold with a point at infinity and a framing standard there, two points close to each
other or to infinity have a direction from the first to the second: near infinity that of their
difference in three-space, near a point of the diagonal that of their difference in a chart, in the
coordinates of the framing.  In polar coordinates it tends to the direction from which a propagator
is pulled back.

## Main definitions

* `Manifold.framedDifference`: the difference of the two points.

## Main results

* `Manifold.PairPolar.IsStandard.hasDirectionAt`: its limit in the standard polar coordinates.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Difference quotients with moving base points and directions converge to the strict
derivative. -/
theorem _root_.HasStrictFDerivAt.tendsto_inv_smul_sub {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {g' : E →L[ℝ] F}
    {v₀ u₀ : E}
    (hg : HasStrictFDerivAt g g' v₀) {α : Type*} {l : Filter α} {v u : α → E} {t : α → ℝ}
    (hv : Tendsto v l (𝓝 v₀)) (hu : Tendsto u l (𝓝 u₀)) (ht : Tendsto t l (𝓝 0))
    (h0 : ∀ᶠ a in l, t a ≠ 0) :
    Tendsto (fun a => (t a)⁻¹ • (g (v a + t a • u a) - g (v a))) l (𝓝 (g' u₀)) := by
  have htu : Tendsto (fun a => t a • u a) l (𝓝 0) := by simpa using ht.smul hu
  have h1 := hg.isLittleO.comp_tendsto (k := fun a => (v a + t a • u a, v a))
    ((by simpa using hv.add htu : Tendsto (fun a => v a + t a • u a) l (𝓝 v₀)).prodMk_nhds hv)
  have h2 : (fun a => t a • u a) =O[l] t := by
    simpa using (Asymptotics.isBigO_refl t l).smul (hu.isBigO_one ℝ)
  have h3 := ((h1.congr_right fun a => add_sub_cancel_left _ _).trans_isBigO
    h2).tendsto_inv_smul_nhds_zero
  have h4 := h3.add ((g'.continuous.tendsto u₀).comp hu)
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [h0] with a ha
  simp [smul_sub, smul_smul, ha]

/-- The vector of three-space that is a point near infinity: the inverse of `x ↦ e (x / ‖x‖²)`. -/
def endPosition {M : Type*} (e : E₃ → M) (x : M) : E₃ :=
  EuclideanGeometry.inversion 0 1 (endCoord e x)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

open Classical in
/-- The vector from the first to the second of two points near those of `p`, in the coordinates in
which the framing is the standard basis: near a finite point of the diagonal in the chart there,
otherwise in three-space. -/
def framedDifference (e : E₃ → M) (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p q : M × M) :
    E₃ :=
  if p.1 = p.2 ∧ p.1 ≠ e 0 then
    (τ p.1).symm (extChartAt (𝓡 3) p.1 q.2 - extChartAt (𝓡 3) p.1 q.1)
  else endPosition e q.2 - endPosition e q.1

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
theorem framedDifference_diag {x : M} (hx : x ≠ e 0) (q : M × M) :
    framedDifference e τ (x, x) q =
      (τ x).symm (extChartAt (𝓡 3) x q.2 - extChartAt (𝓡 3) x q.1) :=
  if_pos ⟨rfl, hx⟩

omit [IsManifold (𝓡 3) ∞ M] in
theorem framedDifference_of_ne {p : M × M} (hp : ¬(p.1 = p.2 ∧ p.1 ≠ e 0)) (q : M × M) :
    framedDifference e τ p q = endPosition e q.2 - endPosition e q.1 :=
  if_neg hp

omit [IsManifold (𝓡 3) ∞ M] in
theorem framedDifference_swap (p q : M × M) :
    framedDifference e τ p.swap q.swap = -framedDifference e τ p q := by
  obtain ⟨x, y⟩ := p
  by_cases h : x = y ∧ x ≠ e 0
  · obtain ⟨rfl, hx⟩ := h
    have h1 : framedDifference e τ (x, x) q.swap = _ := framedDifference_diag hx q.swap
    have h2 : (τ x).symm (extChartAt (𝓡 3) x q.1 - extChartAt (𝓡 3) x q.2) =
        -(τ x).symm (extChartAt (𝓡 3) x q.2 - extChartAt (𝓡 3) x q.1) :=
      (congrArg (τ x).symm (neg_sub _ _).symm).trans (map_neg _ _)
    exact h1.trans (h2.trans (congrArg _ (framedDifference_diag hx q).symm))
  · have h' : ¬(y = x ∧ y ≠ e 0) := fun hy => h ⟨hy.1.symm, hy.1 ▸ hy.2⟩
    have h1 : framedDifference e τ (y, x) q.swap = _ := framedDifference_of_ne h' q.swap
    exact h1.trans ((neg_sub _ _).symm.trans
      (congrArg _ (framedDifference_of_ne (p := (x, y)) h q).symm))

theorem IsEndParametrisation.endPosition_apply (he : IsEndParametrisation o e) {w : E₃}
    (hw : w ∈ ball (0 : E₃) 1) : endPosition e (e w) = (‖w‖ ^ 2)⁻¹ • w := by
  rw [endPosition, he.endCoord_apply hw, EuclideanGeometry.inversion_def]
  simp

/-- Near a finite point the position is bounded. -/
theorem IsEndParametrisation.exists_norm_endPosition_le [T2Space M] (he : IsEndParametrisation o e)
    {y : M} (hy : y ≠ e 0) : ∃ C, ∀ᶠ z in 𝓝 y, ‖endPosition e z‖ ≤ C := by
  have key : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ y ∉ e '' closedBall 0 ρ := by
    by_cases hyB : y ∈ e '' ball 0 1
    · obtain ⟨w, hw, rfl⟩ := hyB
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hy (by rw [h0])
      rw [mem_ball_zero_iff] at hw
      refine ⟨‖w‖ / 2, by positivity, by linarith, ?_⟩
      rintro ⟨v, hv, hvw⟩
      rw [mem_closedBall_zero_iff] at hv
      obtain rfl := he.2.1 (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 hw) hvw
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun h =>
        hyB (image_mono (closedBall_subset_ball (by norm_num)) h)⟩
  obtain ⟨ρ, hρ, hρ1, hy'⟩ := key
  refine ⟨max ρ⁻¹ ‖EuclideanGeometry.inversion (0 : E₃) 1 (Classical.choice inferInstance)‖, ?_⟩
  filter_upwards [(he.isClosed_image_closedBall hρ1).isOpen_compl.mem_nhds hy'] with z hz
  by_cases hzB : z ∈ e '' ball 0 1
  · obtain ⟨w, hw, rfl⟩ := hzB
    have hw' : ρ < ‖w‖ := not_le.1 fun h => hz (mem_image_of_mem e (mem_closedBall_zero_iff.2 h))
    have hw0 : 0 < ‖w‖ := hρ.trans hw'
    rw [he.endPosition_apply hw, norm_smul, norm_inv, norm_pow, norm_norm, sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hw0.ne', mul_one]
    exact le_max_of_le_left (inv_anti₀ hρ hw'.le)
  · refine le_max_of_le_right (le_of_eq ?_)
    rw [endPosition, endCoord, invFunOn_neg hzB]

/-- The unit vector depends continuously on the vector. -/
theorem _root_.NormedSpace.continuousAt_normalize {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) : ContinuousAt NormedSpace.normalize v :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul continuousAt_id

namespace PairPolar

/-- The direction of the polar coordinates `p` at `q` is the limit of the directions from the first
to the second point. -/
def HasDirectionAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (e : E₃ → M)
    (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : PairPolar M P) (q : P) : Prop :=
  p.direction q ≠ 0 ∧ Tendsto (fun q' => NormedSpace.normalize (framedDifference e τ (p.pair q)
    (p.pair q'))) (𝓝[{q' | ∀ i, 0 < p.depth i q'}] q) (𝓝 (NormedSpace.normalize (p.direction q)))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [IsManifold (𝓡 3) ∞ M] in
theorem HasDirectionAt.swap {p : PairPolar M P} {q : P} (h : p.HasDirectionAt e τ q) :
    p.swap.HasDirectionAt e τ q := by
  refine ⟨neg_ne_zero.2 h.1, ?_⟩
  have h2 := h.2.neg
  rw [← NormedSpace.normalize_neg] at h2
  refine h2.congr fun q' => ?_
  rw [← NormedSpace.normalize_neg, ← framedDifference_swap]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The criterion: near `q` the difference is a positive multiple of a function that tends to the
direction. -/
theorem hasDirectionAt_of_tendsto {p : PairPolar M P} {q : P} (h0 : p.direction q ≠ 0) {D : P → E₃}
    {c : P → ℝ} (hD : Tendsto D (𝓝[{q' | ∀ i, 0 < p.depth i q'}] q) (𝓝 (p.direction q)))
    (h : ∀ᶠ q' in 𝓝[{q' | ∀ i, 0 < p.depth i q'}] q, 0 < c q' ∧
      framedDifference e τ (p.pair q) (p.pair q') = c q' • D q') :
    p.HasDirectionAt e τ q := by
  refine ⟨h0, ((NormedSpace.continuousAt_normalize h0).tendsto.comp hD).congr' ?_⟩
  filter_upwards [h] with q' hq'
  rw [hq'.2, NormedSpace.normalize_smul_of_pos hq'.1]
  rfl

theorem hasDirectionAt_first [T2Space M] (h : IsStandardAtInfinity o e r τ) {x₀ : M}
    {q : ℝ × E₃ × E₃} (hq : q ∈ (first e r x₀).boundary) :
    (first e r x₀).HasDirectionAt e τ q := by
  obtain ⟨⟨-, h1, h2, h3, h4, h5⟩, i, h0⟩ := hq
  have h0 : q.1 = 0 := h0
  set φ := extChartAt (𝓡 3) x₀
  have hp : ¬((e (q.1 • q.2.1), φ.symm q.2.2).1 = (e (q.1 • q.2.1), φ.symm q.2.2).2 ∧
      (e (q.1 • q.2.1), φ.symm q.2.2).1 ≠ e 0) := fun h => h.2 (by rw [h0, zero_smul])
  obtain ⟨C, hC⟩ := h.1.exists_norm_endPosition_le h4
  have hφ : ContinuousAt (fun q' : ℝ × E₃ × E₃ => φ.symm q'.2.2) q :=
    ContinuousAt.comp (g := φ.symm) (f := fun q' : ℝ × E₃ × E₃ => q'.2.2)
      ((continuousOn_extChartAt_symm x₀).continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds h3)) (by fun_prop)
  refine hasDirectionAt_of_tendsto (neg_ne_zero.2 h1) (c := fun q' => (q'.1 * ‖q'.2.1‖ ^ 2)⁻¹)
    (D := fun q' => (q'.1 * ‖q'.2.1‖ ^ 2) • endPosition e (φ.symm q'.2.2) - q'.2.1) ?_ ?_
  · have e1 : Tendsto (fun q' : ℝ × E₃ × E₃ => q'.1 * ‖q'.2.1‖ ^ 2) (𝓝 q) (𝓝 0) := by
      have : Continuous fun q' : ℝ × E₃ × E₃ => q'.1 * ‖q'.2.1‖ ^ 2 := by fun_prop
      simpa [h0] using this.tendsto q
    have e2 := e1.zero_smul_isBoundedUnder_le (g := fun q' : ℝ × E₃ × E₃ =>
      endPosition e (φ.symm q'.2.2)) ⟨C, hφ.eventually hC⟩
    have e3 := e2.sub (continuous_snd.fst.tendsto q)
    rw [zero_sub] at e3
    exact e3.mono_left nhdsWithin_le_nhds
  · have e1 : ∀ᶠ q' in 𝓝 q, ‖q'.1 • q'.2.1‖ < r ∧ q'.2.1 ≠ 0 :=
      ((by fun_prop : Continuous fun q' : ℝ × E₃ × E₃ =>
        ‖q'.1 • q'.2.1‖).continuousAt.eventually (gt_mem_nhds h2)).and
      (continuous_snd.fst.continuousAt.eventually_ne h1)
    filter_upwards [nhdsWithin_le_nhds e1, self_mem_nhdsWithin] with q' hq' hpos
    have hpos : 0 < q'.1 := hpos (0 : Fin 1)
    have hn : 0 < ‖q'.2.1‖ := norm_pos_iff.2 hq'.2
    refine ⟨by positivity, (framedDifference_of_ne hp _).trans ?_⟩
    show endPosition e (φ.symm q'.2.2) - endPosition e (e (q'.1 • q'.2.1)) = _
    rw [h.1.endPosition_apply (h.mem_ball hq'.1), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    match_scalars <;> field_simp

/-- Two positions at infinity. -/
private theorem endPosition_sub {e : E₃ → M} (he : IsEndParametrisation o e) {v w : E₃}
    (hv : v ∈ ball (0 : E₃) 1) (hw : w ∈ ball (0 : E₃) 1) :
    endPosition e (e w) - endPosition e (e v) = (‖w‖ ^ 2)⁻¹ • w - (‖v‖ ^ 2)⁻¹ • v := by
  rw [he.endPosition_apply hv, he.endPosition_apply hw]

theorem hasDirectionAt_faster (h : IsStandardAtInfinity o e r τ)
    {q : ℝ × ℝ × E₃ × E₃} (hq : q ∈ (faster e r).boundary) :
    (faster e r).HasDirectionAt e τ q := by
  obtain ⟨⟨-, -, h1, h2, h3, h4, h5⟩, i, h0⟩ := hq
  have h0 : (q.1 * q.2.1) • q.2.2.1 = 0 := by
    fin_cases i
    · rw [show q.1 = 0 from h0, zero_mul, zero_smul]
    · rw [show q.2.1 = 0 from h0, mul_zero, zero_smul]
  have hp : ¬((e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2)).1 =
      (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2)).2 ∧
      (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2)).1 ≠ e 0) := fun h => h.2 (by rw [h0])
  refine hasDirectionAt_of_tendsto (fasterInfinityDirection_ne_zero h1 h2 h3)
    (c := fun x => (x.1 * x.2.1 * (‖x.2.2.1‖ ^ 2 * ‖x.2.2.2‖ ^ 2))⁻¹)
    (D := fun x => fasterInfinityDirection x.2.1 x.2.2.1 x.2.2.2) ?_ ?_
  · have : Continuous fun x : ℝ × ℝ × E₃ × E₃ =>
        fasterInfinityDirection x.2.1 x.2.2.1 x.2.2.2 := by
      unfold fasterInfinityDirection
      fun_prop
    exact (this.tendsto q).mono_left nhdsWithin_le_nhds
  · have e1 : ∀ᶠ x in 𝓝 q, (‖(x.1 * x.2.1) • x.2.2.1‖ < r ∧ ‖x.1 • x.2.2.2‖ < r) ∧
        x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0 :=
      (((by fun_prop : Continuous fun x : ℝ × ℝ × E₃ × E₃ =>
        ‖(x.1 * x.2.1) • x.2.2.1‖).continuousAt.eventually (gt_mem_nhds h4)).and
        ((by fun_prop : Continuous fun x : ℝ × ℝ × E₃ × E₃ =>
        ‖x.1 • x.2.2.2‖).continuousAt.eventually (gt_mem_nhds h5))).and
      ((continuous_snd.snd.fst.continuousAt.eventually_ne h1).and
        (continuous_snd.snd.snd.continuousAt.eventually_ne h2))
    filter_upwards [nhdsWithin_le_nhds e1, self_mem_nhdsWithin] with x ⟨⟨hx1, hx2⟩, hx3, hx4⟩ hpos
    have hs : 0 < x.1 := hpos (0 : Fin 2)
    have ht : 0 < x.2.1 := hpos (1 : Fin 2)
    have hna : 0 < ‖x.2.2.1‖ := norm_pos_iff.2 hx3
    have hnb : 0 < ‖x.2.2.2‖ := norm_pos_iff.2 hx4
    refine ⟨by positivity, (framedDifference_of_ne hp _).trans
      ((endPosition_sub h.1 (h.mem_ball hx1) (h.mem_ball hx2)).trans ?_)⟩
    simp only [fasterInfinityDirection, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, abs_mul]
    match_scalars <;> field_simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- The limit at a finite point of the diagonal. -/
theorem hasDirectionAt_of_diag {p : PairPolar M P} {q : P} (h0 : p.direction q ≠ 0) {ψ : E₃ → M}
    {v u : P → E₃} {t : P → ℝ} (hv : ContinuousAt v q) (hu : ContinuousAt u q)
    (ht : ContinuousAt t q) (ht0 : t q = 0)
    (hpos : ∀ᶠ x in 𝓝[{x | ∀ i, 0 < p.depth i x}] q, 0 < t x)
    (hψ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (v q)) (hne : ψ (v q) ≠ e 0)
    (hp : ∀ᶠ x in 𝓝 q, p.pair x = (ψ (v x), ψ (v x + t x • u x))) {c : ℝ} (hc : 0 < c)
    (hd : c • (τ (ψ (v q))).symm (mfderiv (𝓡 3) (𝓡 3) ψ (v q) (u q)) = p.direction q) :
    p.HasDirectionAt e τ q := by
  set x₀ := ψ (v q) with hx₀
  have hg : ContDiffAt ℝ ∞ (fun z => extChartAt (𝓡 3) x₀ (ψ z)) (v q) :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := x₀)).comp (v q) hψ)
  have hm : mfderiv (𝓡 3) (𝓡 3) ψ (v q) = fderiv ℝ (fun z => extChartAt (𝓡 3) x₀ (ψ z)) (v q) := by
    rw [(hψ.mdifferentiableAt (by simp)).mfderiv]
    simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  have hT : Tendsto t (𝓝[{x | ∀ i, 0 < p.depth i x}] q) (𝓝 0) := by
    rw [← ht0]
    exact ht.tendsto.mono_left nhdsWithin_le_nhds
  have h1 := (hg.hasStrictFDerivAt (by simp)).tendsto_inv_smul_sub
    (hv.tendsto.mono_left (nhdsWithin_le_nhds (s := {x | ∀ i, 0 < p.depth i x})))
    (hu.tendsto.mono_left nhdsWithin_le_nhds) hT (hpos.mono fun x hx => hx.ne')
  let T : E₃ →ₗ[ℝ] E₃ := (τ x₀).symm.toLinearMap
  have h2 := ((T.continuous_of_finiteDimensional.tendsto _).comp h1).const_smul c
  have hpq : p.pair q = (x₀, x₀) := by
    rw [hp.self_of_nhds, ht0, zero_smul, add_zero]
  refine hasDirectionAt_of_tendsto h0 (c := fun x => t x * c⁻¹) (D := fun x => c • T ((t x)⁻¹ •
    (extChartAt (𝓡 3) x₀ (ψ (v x + t x • u x)) - extChartAt (𝓡 3) x₀ (ψ (v x))))) ?_ ?_
  · rw [← hd, hm]
    exact h2
  · filter_upwards [hpos, nhdsWithin_le_nhds hp] with x hx hpx
    refine ⟨by positivity, ?_⟩
    rw [hpq, hpx]
    refine (framedDifference_diag hne _).trans ?_
    rw [map_smul, smul_smul, smul_smul, mul_assoc, mul_assoc, ← mul_assoc c⁻¹,
      inv_mul_cancel₀ hc.ne', one_mul, mul_inv_cancel₀ hx.ne', one_smul]
    rfl

theorem hasDirectionAt_diagonal (x₀ : M)
    {q : E₃ × ℝ × E₃} (hq : q ∈ (diagonal e τ x₀).boundary) :
    (diagonal e τ x₀).HasDirectionAt e τ q := by
  obtain ⟨⟨⟨h1, -, -, h4⟩, h5, -⟩, i, h0⟩ := hq
  have h0 : q.2.1 = 0 := h0
  set φ := extChartAt (𝓡 3) x₀
  have hx := φ.map_target h1
  have hd : (τ (φ.symm q.1)).symm (mfderiv (𝓡 3) (𝓡 3) φ.symm q.1 q.2.2) =
      framedDirection x₀ τ (q.1, q.2.2) := by
    have hs : φ.symm q.1 ∈ (chartAt E₃ x₀).source := by
      rwa [extChartAt_source] at hx
    have := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) hs
    rw [show extChartAt (𝓡 3) x₀ (φ.symm q.1) = q.1 from φ.right_inv h1,
      ModelWithCorners.range_eq_univ, mfderivWithin_univ] at this
    rw [this]
    rfl
  have hne : framedDirection x₀ τ (q.1, q.2.2) ≠ 0 := fun h =>
    h4 (Manifold3.KKT.eq_zero_of_framedDirection_eq_zero h1 h)
  refine hasDirectionAt_of_diag hne (ψ := φ.symm) (v := fun q => q.1) (u := fun q => q.2.2)
    (t := fun q => q.2.1) (by fun_prop) (by fun_prop) (by fun_prop) h0 ?_
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds h1)) h5
    (Eventually.of_forall fun _ => rfl) one_pos ((one_smul ℝ _).trans hd)
  filter_upwards [self_mem_nhdsWithin] with x hx using hx (0 : Fin 1)

/-- Near infinity the framing is the differential of the position. -/
theorem _root_.Manifold.IsStandardAtInfinity.symm_mfderiv (h : IsStandardAtInfinity o e r τ)
    {w : E₃} (hw : w ≠ 0) (hwr : ‖w‖ < r) (u : E₃) :
    (τ (e w)).symm (mfderiv (𝓡 3) (𝓡 3) e w u) =
      (‖w‖ ^ 2)⁻¹ • u - (2 * ⟪w, u⟫ / (‖w‖ ^ 2) ^ 2) • w := by
  set inv := EuclideanGeometry.inversion (0 : E₃) 1
  have hd1 : ∀ w : E₃, w ≠ 0 → DifferentiableAt ℝ inv w := fun w hw =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hw :
      ContDiffAt ℝ ∞ inv w).differentiableAt (by simp)
  have hiw : inv w ≠ 0 := fun h0 => hw (EuclideanGeometry.inversion_injective
    (0 : E₃) one_ne_zero (h0.trans (EuclideanGeometry.inversion_self 0 1).symm))
  have hh : inv ∘ inv = id :=
    funext fun y => EuclideanGeometry.inversion_inversion 0 one_ne_zero y
  have hc := fderiv_comp w (hd1 _ hiw) (hd1 _ hw)
  rw [hh, fderiv_id] at hc
  have hi : fderiv ℝ inv (inv w) (fderiv ℝ inv w u) = u :=
    (congrArg (fun L : E₃ →L[ℝ] E₃ => L u) hc).symm
  have hτ := h.2.2.2.2.2 w hw hwr (fderiv ℝ inv w u)
  rw [hi] at hτ
  rw [← hτ, LinearEquiv.symm_apply_apply, fderiv_unitInversion hw]

theorem hasDirectionAt_both (h : IsStandardAtInfinity o e r τ)
    {q : ℝ × ℝ × E₃ × E₃} (hq : q ∈ (both e r).boundary) :
    (both e r).HasDirectionAt e τ q := by
  obtain ⟨⟨hq0, -, h1, h2, h3, h4, h5⟩, i, h0⟩ := hq
  have hne := infinityDirection_ne_zero (t := q.2.1) h1 h2 h3
  by_cases hs : q.1 = 0
  · have hp : ¬((e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))).1 =
        (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))).2 ∧
        (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))).1 ≠ e 0) := fun h => h.2 (by
      rw [hs, zero_smul])
    refine hasDirectionAt_of_tendsto hne
      (c := fun x => x.2.1 / (x.1 * (‖x.2.2.1‖ ^ 2 * ‖x.2.2.1 + x.2.1 • x.2.2.2‖ ^ 2)))
      (D := fun x => infinityDirection x.2.1 x.2.2.1 x.2.2.2) ?_ ?_
    · have : Continuous fun x : ℝ × ℝ × E₃ × E₃ => infinityDirection x.2.1 x.2.2.1 x.2.2.2 := by
        unfold infinityDirection
        fun_prop
      exact (this.tendsto q).mono_left nhdsWithin_le_nhds
    · have e1 : ∀ᶠ x in 𝓝 q, (‖x.1 • x.2.2.1‖ < r ∧ ‖x.1 • (x.2.2.1 + x.2.1 • x.2.2.2)‖ < r) ∧
          x.2.2.1 ≠ 0 ∧ x.2.2.1 + x.2.1 • x.2.2.2 ≠ 0 :=
        (((by fun_prop : Continuous fun x : ℝ × ℝ × E₃ × E₃ =>
          ‖x.1 • x.2.2.1‖).continuousAt.eventually (gt_mem_nhds h4)).and
          ((by fun_prop : Continuous fun x : ℝ × ℝ × E₃ × E₃ =>
          ‖x.1 • (x.2.2.1 + x.2.1 • x.2.2.2)‖).continuousAt.eventually (gt_mem_nhds h5))).and
        ((continuous_snd.snd.fst.continuousAt.eventually_ne h1).and
          ((by fun_prop : Continuous fun x : ℝ × ℝ × E₃ × E₃ =>
          x.2.2.1 + x.2.1 • x.2.2.2).continuousAt.eventually_ne h3))
      filter_upwards [nhdsWithin_le_nhds e1, self_mem_nhdsWithin] with x ⟨⟨hx1, hx2⟩, hx3, hx4⟩ hpos
      have hx0 : 0 < x.1 := hpos (0 : Fin 2)
      have hxt : 0 < x.2.1 := hpos (1 : Fin 2)
      have hna : 0 < ‖x.2.2.1‖ := norm_pos_iff.2 hx3
      have hnb : 0 < ‖x.2.2.1 + x.2.1 • x.2.2.2‖ := norm_pos_iff.2 hx4
      refine ⟨by positivity, (framedDifference_of_ne hp _).trans
        ((endPosition_sub h.1 (h.mem_ball hx1) (h.mem_ball hx2)).trans ?_)⟩
      simp only [infinityDirection, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have key : ‖x.2.2.1 + x.2.1 • x.2.2.2‖ ^ 2 = ‖x.2.2.1‖ ^ 2 +
          2 * (x.2.1 * ⟪x.2.2.1, x.2.2.2⟫) + x.2.1 ^ 2 * ‖x.2.2.2‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      match_scalars <;> field_simp
      all_goals linear_combination -key
  · have ht : q.2.1 = 0 := by fin_cases i; exacts [absurd h0 hs, h0]
    have hw : q.1 • q.2.2.1 ≠ 0 := smul_ne_zero hs h1
    have hs0 : 0 < q.1 := hq0.lt_of_ne' hs
    have hna : 0 < ‖q.2.2.1‖ := norm_pos_iff.2 h1
    refine hasDirectionAt_of_diag hne (ψ := e) (v := fun q => q.1 • q.2.2.1)
      (u := fun q => q.1 • q.2.2.2) (t := fun q => q.2.1) (by fun_prop) (by fun_prop) (by fun_prop)
      ht ?_ (h.1.contMDiffAt (h.mem_ball h4))
      (fun he => hw (h.1.2.1 (h.mem_ball h4) (mem_ball_self one_pos) he))
      (Eventually.of_forall fun x => ?_) (c := q.1 * ‖q.2.2.1‖ ^ 4) (by positivity) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using hx (1 : Fin 2)
    · show (e (x.1 • x.2.2.1), e (x.1 • (x.2.2.1 + x.2.1 • x.2.2.2))) = _
      rw [smul_add, smul_comm x.1 x.2.1]
    · rw [h.symm_mfderiv hw h4]
      show _ = infinityDirection q.2.1 q.2.2.1 q.2.2.2
      simp only [infinityDirection, ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      match_scalars <;> field_simp
      ring

/-- **The direction in the standard polar coordinates.** -/
theorem IsStandard.hasDirectionAt [T2Space M] (h : IsStandardAtInfinity o e r τ)
    {p : PairPolar M P} (hp : p.IsStandard e r τ) {q : P} (hq : q ∈ p.boundary) :
    p.HasDirectionAt e τ q := by
  cases hp with
  | diagonal x₀ => exact hasDirectionAt_diagonal x₀ hq
  | first x₀ => exact hasDirectionAt_first h hq
  | second x₀ => exact (hasDirectionAt_first h hq).swap
  | both => exact hasDirectionAt_both h hq
  | faster => exact hasDirectionAt_faster h hq
  | slower => exact (hasDirectionAt_faster h hq).swap

end PairPolar

end Manifold
