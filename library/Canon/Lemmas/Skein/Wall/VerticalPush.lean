/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy
import Canon.Lemmas.Skein.Wall.Position
import Canon.Lemmas.Skein.Fibred.Push

/-!
# Vertical pushes of a thickened surface

In a fibre chart of the thickened surface `S × ℝ` in which the heights are the third coordinate,
the points over a small disc of the base are raised by `t`: the map
`q ↦ q + t f (q₀, q₁) μ (q₂) e₂` of `ℝ³`, for a bump function `f` of the shadow and a bump
function `μ` of the height, is implanted through the chart.  The resulting diffeomorphisms of
`S × ℝ` preserve the vertical lines.

## Main definitions and results

* `Skein.KRel.vertDisp`: the displacement in the chart.
* `Skein.KRel.exists_vertical_push`: the family of vertical pushes near a point of the base.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-! ## The displacement in the chart -/

/-- The displacement of the vertical push in the coordinates of a fibre chart, as a function of
the size `a` of the push and of the point `q`: the vertical vector of length
`a f (q₀, q₁) μ (q₂)`, for a function `f` of the shadow and a function `μ` of the height. -/
def vertDisp (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (z.1 * (f (shadowL z.2) * μ (z.2 2))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The displacement is smooth in the size of the push and the point. -/
theorem contDiff_vertDisp {f : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hμ : ContDiff ℝ ∞ μ) : ContDiff ℝ ∞ (vertDisp f μ) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => f (shadowL z.2) :=
    hf.comp (shadowL.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => μ (z.2 2) :=
    hμ.comp ((contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).comp contDiff_snd)
  exact (contDiff_fst.mul (h1.mul h2)).smul contDiff_const

/-- The cylinder over a set `B` of the plane with heights in the closed support of `μ`. -/
def vertCyl (B : Set (EuclideanSpace ℝ (Fin 2))) (μ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | shadowL q ∈ B ∧ q 2 ∈ tsupport μ}

/-- The cylinder over a compact set is compact when `μ` has compact support. -/
theorem isCompact_vertCyl {B : Set (EuclideanSpace ℝ (Fin 2))} {μ : ℝ → ℝ} (hB : IsCompact B)
    (hμc : HasCompactSupport μ) : IsCompact (vertCyl B μ) := by
  have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  have hcl : IsClosed (vertCyl B μ) :=
    (hB.isClosed.preimage shadowL.continuous).inter ((isClosed_tsupport μ).preimage hc2)
  have hJ : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (horizLift z.1 + z.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) :=
    (horizLift.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
  refine (hB.prod hμc).image hJ |>.of_isClosed_subset hcl ?_
  rintro q ⟨hq1, hq2⟩
  refine ⟨(shadowL q, q 2), ⟨hq1, hq2⟩, ?_⟩
  ext i
  fin_cases i <;> simp [horizLift, shadowL]

/-- The shadow of the vertical unit vector vanishes. -/
theorem shadowL_single_two (c : ℝ) :
    shadowL (EuclideanSpace.single (2 : Fin 3) c) = 0 := by
  ext i
  fin_cases i <;> simp [shadowL]

/-- The horizontal lift of a vector of the plane has height zero. -/
private theorem horizLift_apply_two (v : EuclideanSpace ℝ (Fin 2)) : horizLift v 2 = 0 := by
  simp [horizLift]

/-! ## Fibre charts with heights as third coordinate -/

/-- A fibre chart of the thickened surface in which the heights are the third coordinate is the
map `q ↦ (e⁻¹ (q₀, q₁), q₂)`. -/
theorem fibreChart_apply_eq {o : Manifold.Orientation I S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψ : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    (hheight : ∀ q, (ψ q).2 = q 2) (q : EuclideanSpace ℝ (Fin 3)) :
    ψ q = (e.symm (shadowL q), q 2) := by
  refine Prod.ext ?_ (hheight q)
  have h1 := hψ.chart_proj q
  have h2 := hψ.proj_mem_source q
  show (ψ q).1 = e.symm (shadowL q)
  rw [← h1, e.left_inv h2]

/-- A fibre chart with heights as third coordinate, after a vertical displacement of the
coordinates. -/
theorem fibreChart_add_smul_single {o : Manifold.Orientation I S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψ : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    (hheight : ∀ q, (ψ q).2 = q 2) (q : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ψ (q + c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = ((ψ q).1, (ψ q).2 + c) := by
  rw [fibreChart_apply_eq hψ hheight, fibreChart_apply_eq hψ hheight q, map_add, map_smul,
    shadowL_single_two, smul_zero, add_zero]
  simp

/-- Every point over the domain of the base chart is a value of a fibre chart with heights as
third coordinate. -/
theorem fibreChart_horizLift_add {o : Manifold.Orientation I S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψ : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    (hheight : ∀ q, (ψ q).2 = q 2) {x : S × ℝ} (hx : x.1 ∈ e.source) :
    ψ (horizLift (e x.1) + x.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = x := by
  rw [fibreChart_add_smul_single hψ hheight, fibreChart_apply_eq hψ hheight, shadowL_horizLift,
    e.left_inv hx, horizLift_apply_two, zero_add]

/-! ## The vertical push -/

/-- **One vertical push.**  Let `(e, ψ)` be a fibre chart of the thickened surface in which
heights are the third coordinate, `x₀` a point of its domain, `N` a neighbourhood of `x₀` and
`h` a real number.  There are a neighbourhood `D` of `x₀` inside `N` and `ε > 0` such that for
every `t` with `|t| < ε` there is a smooth family of diffeomorphisms `φ v` of the thickened
surface, starting at the identity, which move points along the vertical lines only, move only
points over `N`, never by more than `|t|`, and at the times `v ≥ 1` raise by `t` every point
over `D` whose height is in `[-h, h]`. -/
theorem exists_vertical_push [T2Space S] {o : Manifold.Orientation I S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψ : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    (hheight : ∀ q, (ψ q).2 = q 2) {x₀ : S} (hx₀ : x₀ ∈ e.source) {N : Set S} (hN : N ∈ 𝓝 x₀)
    (h : ℝ) :
    ∃ D ∈ 𝓝 x₀, D ⊆ N ∧ ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      ∃ φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧ (∀ x, φ 0 x = x) ∧
        (∀ v x, (φ v x).1 = x.1) ∧ (∀ v x, x.1 ∉ N ∩ e.source → φ v x = x) ∧
        (∀ v x, |(φ v x).2 - x.2| ≤ |t|) ∧
        ∀ v, 1 ≤ v → ∀ x : S × ℝ, x.1 ∈ D → x.2 ∈ Icc (-h) h → φ v x = (x.1, x.2 + t) := by
  -- a disc of the base chart around `e x₀` whose points lie over `N`
  have hsymm : Continuous e.symm := hψ.continuous_symm
  have hpre : e.symm ⁻¹' N ∈ 𝓝 (e x₀) :=
    hsymm.continuousAt.preimage_mem_nhds (by rw [e.left_inv hx₀]; exact hN)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  -- the bump functions of the shadow and of the height
  let f : ContDiffBump (e x₀) := ⟨ρ / 3, ρ / 2, by positivity, by linarith⟩
  let μ : ContDiffBump (0 : ℝ) := ⟨|h| + 1, |h| + 2, by positivity, by linarith⟩
  have hfN : ∀ y, f y ≠ 0 → e.symm y ∈ N := fun y hy => by
    have h1 : y ∈ Metric.ball (e x₀) (ρ / 2) := by
      rw [← f.support_eq]
      exact hy
    exact hball (Metric.ball_subset_ball (by linarith) h1)
  have hK : IsCompact (vertCyl (Metric.closedBall (e x₀) (ρ / 2)) μ) :=
    isCompact_vertCyl (isCompact_closedBall _ _) μ.hasCompactSupport
  have hsupp : ∀ (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)),
      q ∉ vertCyl (Metric.closedBall (e x₀) (ρ / 2)) μ → vertDisp f μ (a, q) = 0 := by
    intro a q hq
    by_cases h1 : f (shadowL q) = 0
    · simp [vertDisp, h1]
    · have h2 : shadowL q ∈ Metric.closedBall (e x₀) (ρ / 2) := by
        have h3 : shadowL q ∈ Metric.ball (e x₀) (ρ / 2) := by
          rw [← f.support_eq]
          exact h1
        exact Metric.ball_subset_closedBall h3
      have h4 : μ (q 2) = 0 := image_eq_zero_of_notMem_tsupport fun h5 => hq ⟨h2, h5⟩
      simp [vertDisp, h4]
  have h0 : ∀ q : EuclideanSpace ℝ (Fin 3), vertDisp f μ (0, q) = 0 := fun q => by
    simp [vertDisp]
  obtain ⟨ε, hε, hfam⟩ := hψ.exists_pos_forall_diffeomorph_family
    (contDiff_vertDisp f.contDiff μ.contDiff) hK hsupp h0
  -- the neighbourhood of `x₀` over which the points are raised
  have hDmem : e.symm '' Metric.ball (e x₀) (ρ / 3) ∈ 𝓝 x₀ := by
    have h1 : e.symm '' Metric.ball (e x₀) (ρ / 3) =
        e.source ∩ e ⁻¹' Metric.ball (e x₀) (ρ / 3) := by
      ext y
      exact hψ.mem_symm_image_iff
    rw [h1]
    exact (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
  refine ⟨e.symm '' Metric.ball (e x₀) (ρ / 3), hDmem, ?_, ε, hε, fun t ht => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hball (Metric.ball_subset_ball (by linarith) hy)
  obtain ⟨φ, hφsm, hφ, hφfix⟩ := hfam t (by rwa [Real.norm_eq_abs])
  -- the push in the coordinates of the chart
  have key : ∀ v (q : EuclideanSpace ℝ (Fin 3)), φ v (ψ q) =
      ((ψ q).1, (ψ q).2 + Real.smoothTransition v * t * (f (shadowL q) * μ (q 2))) := by
    intro v q
    rw [hφ v q]
    exact fibreChart_add_smul_single hψ hheight q _
  have hout : ∀ v (x : S × ℝ), x ∉ range ψ → φ v x = x := fun v x hx =>
    hφfix v x fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
  have hbound : ∀ v (q : EuclideanSpace ℝ (Fin 3)),
      |Real.smoothTransition v * t * (f (shadowL q) * μ (q 2))| ≤ |t| := by
    intro v q
    have h1 : |Real.smoothTransition v| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg v)]
      exact Real.smoothTransition.le_one v
    have h2 : |f (shadowL q) * μ (q 2)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg f.nonneg, abs_of_nonneg μ.nonneg]
      exact mul_le_one₀ f.le_one μ.nonneg μ.le_one
    rw [abs_mul, abs_mul]
    calc |Real.smoothTransition v| * |t| * |f (shadowL q) * μ (q 2)|
        ≤ 1 * |t| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg t)) h2 (abs_nonneg _)
            (by positivity)
      _ = |t| := by ring
  refine ⟨φ, hφsm, fun x => ?_, fun v x => ?_, fun v x hx => ?_, fun v x => ?_,
    fun v hv x hxD hxh => ?_⟩
  · by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [key, Real.smoothTransition.zero, zero_mul, zero_mul, add_zero]
    · exact hout 0 x hx
  · by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [key]
    · rw [hout v x hx]
  · by_cases hxr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hxr
      have h1 : f (shadowL q) = 0 := by
        by_contra h2
        refine hx ⟨?_, hψ.proj_mem_source q⟩
        have h3 := hfN _ h2
        rwa [fibreChart_apply_eq hψ hheight q]
      rw [key, h1, zero_mul, mul_zero, add_zero]
    · exact hout v x hxr
  · by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [key]
      simpa using hbound v q
    · rw [hout v x hx, sub_self, abs_zero]
      exact abs_nonneg t
  · obtain ⟨y, hy, hyx⟩ := hxD
    have hsrc : x.1 ∈ e.source := by
      rw [← hyx]
      exact e.map_target (by rw [hψ.target_eq]; exact mem_univ _)
    have hex : e x.1 = y := by
      rw [← hyx]
      exact e.right_inv (by rw [hψ.target_eq]; exact mem_univ _)
    have hxq := fibreChart_horizLift_add hψ hheight hsrc
    have hf1 : f (e x.1) = 1 :=
      f.one_of_mem_closedBall (Metric.ball_subset_closedBall (hex ▸ hy))
    have hμ1 : μ x.2 = 1 := by
      refine μ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have h1 : |x.2| ≤ |h| := by
        rw [abs_le]
        exact ⟨by linarith [hxh.1, neg_abs_le h, le_abs_self h],
          by linarith [hxh.2, le_abs_self h]⟩
      show |x.2| ≤ |h| + 1
      linarith
    have h2 := key v (horizLift (e x.1) + x.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    rw [hxq] at h2
    rw [h2, Real.smoothTransition.one_of_one_le hv, one_mul, map_add, map_smul,
      shadowL_single_two, smul_zero, add_zero, shadowL_horizLift, hf1]
    simp [horizLift_apply_two, hμ1]

end Skein.KRel
