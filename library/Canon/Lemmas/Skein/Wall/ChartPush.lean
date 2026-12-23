/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushes in a fibre chart and the straightening of a band

Let `ψ : ℝ³ → M` be a fibre chart of a three-manifold `M`.  A vector `v` of `ℝ³` and a cut-off
function `χ` with compact support give the *chart push* of `M`: the point `ψ Q` goes to
`ψ (Q + χ Q • v)`, and the points off the chart do not move.  It is jointly smooth in `v` and the
point, and it is the identity for `v = 0`.

The *straightening* of a band `f : ℝ × ℝ → M` with the coefficients `a : M → ℝ` and
`D : M → ℝ³`, which are functions of the points of `M`, replaces the transversal
`t ↦ f (s, t)` through the core point `q = f (s, 0)` by the chart push by `t • D q` of
`t ↦ f (s, t * a q)`.  The core does not change, the new transversal at a parameter depends only
on the old transversal at this parameter, and its derivative at the core, read in the chart, is
`a q` times the old one plus `χ • D q`.

## Main definitions and results

* `Skein.Fibred.chartPush ψ χ v`: the chart push.
* `Skein.Fibred.IsFibreChart.contMDiff_chartPush`: it is jointly smooth.
* `Skein.Fibred.straighten ψ χ a D f`: the straightened band.
* `Skein.Fibred.IsFibreChart.contMDiffOn_straighten`: a smooth family of bands straightened with
  a smooth family of coefficients is a smooth family.
* `Skein.Fibred.IsFibreChart.injective_mfderiv_straighten`: the differential of the straightened
  band at a point of the core is injective if, in the chart, the velocity of the core and the new
  transversal derivative are linearly independent.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {v : EuclideanSpace ℝ (Fin 3)} {x : M}

/-! ### The chart push -/

open Classical in
/-- The push of `M` by the vector `v` in the chart `ψ`, cut off by the function `χ`: the point
`ψ Q` goes to `ψ (Q + χ Q • v)`, the points off the chart do not move. -/
def chartPush (ψ : EuclideanSpace ℝ (Fin 3) → M) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (x : M) : M :=
  if x ∈ range ψ then ψ (fibreInv ψ x + χ (fibreInv ψ x) • v) else x

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The chart push of a point of the chart. -/
theorem chartPush_of_mem (hx : x ∈ range ψ) :
    chartPush ψ χ v x = ψ (fibreInv ψ x + χ (fibreInv ψ x) • v) :=
  if_pos hx

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The chart push does not move the points off the chart. -/
theorem chartPush_of_notMem (hx : x ∉ range ψ) : chartPush ψ χ v x = x :=
  if_neg hx

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The chart push keeps the chart and its complement. -/
theorem chartPush_mem_range_iff : chartPush ψ χ v x ∈ range ψ ↔ x ∈ range ψ := by
  by_cases hx : x ∈ range ψ
  · rw [chartPush_of_mem hx]
    exact ⟨fun _ => hx, fun _ => mem_range_self _⟩
  · rw [chartPush_of_notMem hx]

/-- The chart push by the zero vector is the identity. -/
theorem IsFibreChart.chartPush_zero (h : IsFibreChart o p e ψ) (x : M) :
    chartPush ψ χ 0 x = x := by
  by_cases hx : x ∈ range ψ
  · rw [chartPush_of_mem hx, smul_zero, add_zero, h.apply_fibreInv hx]
  · exact chartPush_of_notMem hx

/-- The chart push does not move the points off the image of the support of the cut-off. -/
theorem IsFibreChart.chartPush_of_notMem_image (h : IsFibreChart o p e ψ)
    (hx : x ∉ ψ '' tsupport χ) : chartPush ψ χ v x = x := by
  by_cases hx' : x ∈ range ψ
  · have h0 : χ (fibreInv ψ x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hx ⟨_, hmem, h.apply_fibreInv hx'⟩
    rw [chartPush_of_mem hx', h0, zero_smul, add_zero, h.apply_fibreInv hx']
  · exact chartPush_of_notMem hx'

/-- The chart push read in the chart. -/
theorem IsFibreChart.fibreInv_chartPush (h : IsFibreChart o p e ψ) (hx : x ∈ range ψ) :
    fibreInv ψ (chartPush ψ χ v x) = fibreInv ψ x + χ (fibreInv ψ x) • v := by
  rw [chartPush_of_mem hx, h.fibreInv_apply]

/-- The chart push keeps the interior points and the boundary points. -/
theorem IsFibreChart.isInteriorPoint_chartPush_iff (h : IsFibreChart o p e ψ) :
    I.IsInteriorPoint (chartPush ψ χ v x) ↔ I.IsInteriorPoint x := by
  by_cases hx : x ∈ range ψ
  · obtain ⟨Q, rfl⟩ := hx
    rw [chartPush_of_mem (mem_range_self Q)]
    exact ⟨fun _ => h.isInteriorPoint _, fun _ => h.isInteriorPoint _⟩
  · rw [chartPush_of_notMem hx]

/-- **The chart push is jointly smooth** in the vector and the point, for a smooth cut-off with
compact support. -/
theorem IsFibreChart.contMDiff_chartPush [T2Space M] (h : IsFibreChart o p e ψ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod I) I ∞
      fun y : EuclideanSpace ℝ (Fin 3) × M => chartPush ψ χ y.1 y.2 := by
  rintro ⟨v₀, x₀⟩
  by_cases hx₀ : x₀ ∈ range ψ
  · -- on the chart the push is a composition of smooth maps
    have hinv : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod I)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y : EuclideanSpace ℝ (Fin 3) × M => fibreInv ψ y.2) (v₀, x₀) :=
      (h.contMDiffAt_fibreInv hx₀).comp (v₀, x₀) contMDiffAt_snd
    have hin : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod I)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y : EuclideanSpace ℝ (Fin 3) × M =>
          fibreInv ψ y.2 + χ (fibreInv ψ y.2) • y.1) (v₀, x₀) :=
      hinv.add ((hχ.contMDiff.contMDiffAt.comp (v₀, x₀) hinv).smul contMDiffAt_fst)
    have hcomp : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod I) I ∞
        (fun y : EuclideanSpace ℝ (Fin 3) × M =>
          ψ (fibreInv ψ y.2 + χ (fibreInv ψ y.2) • y.1)) (v₀, x₀) :=
      h.contMDiff.contMDiffAt.comp (v₀, x₀) hin
    refine hcomp.congr_of_eventuallyEq ?_
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) × M | y.2 ∈ range ψ} :=
      h.isOpen_range.preimage continuous_snd
    filter_upwards [hopen.mem_nhds (show (v₀, x₀) ∈ _ from hx₀)] with y hy
    exact chartPush_of_mem hy
  · -- off the image of the support of the cut-off nothing moves
    have hK : IsClosed (ψ '' tsupport χ) := (hc.image h.contMDiff.continuous).isClosed
    have hx₀' : x₀ ∉ ψ '' tsupport χ := fun hx => hx₀ (image_subset_range _ _ hx)
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) × M | y.2 ∉ ψ '' tsupport χ} :=
      hK.isOpen_compl.preimage continuous_snd
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (show (v₀, x₀) ∈ _ from hx₀')] with y hy
    exact h.chartPush_of_notMem_image hy

/-! ### Bump functions in the chart -/

/-- **A bump function about a point of the chart and a cut-off.**  About a point `P` of a fibre
chart and inside any neighbourhood `U` of `P` there is a smooth function `b` on `M` with values
in `[0, 1]`, equal to `1` near `P`, whose support is closed in `M` and lies in `U` and in the
chart, and a smooth cut-off `χ` with compact support on the coordinate space which is `1` at the
coordinates of the points of the support of `b`. -/
theorem IsFibreChart.exists_bump [T2Space M] (h : IsFibreChart o p e ψ) {P : M}
    (hP : P ∈ range ψ) {U : Set M} (hU : U ∈ 𝓝 P) :
    ∃ (b : M → ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ), ContMDiff I 𝓘(ℝ) ∞ b ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ (∀ x, b x ∈ Icc (0 : ℝ) 1) ∧ tsupport b ⊆ U ∩ range ψ ∧
      (∀ x ∈ tsupport b, χ (fibreInv ψ x) = 1) ∧ ∀ᶠ x in 𝓝 P, b x = 1 := by
  classical
  set P' := fibreInv ψ P with hP'
  have hψP : ψ P' = P := h.apply_fibreInv hP
  have hpre : ψ ⁻¹' U ∈ 𝓝 P' :=
    h.contMDiff.continuous.continuousAt.preimage_mem_nhds (by rwa [hψP])
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
  let β : ContDiffBump P' := ⟨r / 2, r, by positivity, by linarith⟩
  let χ : ContDiffBump P' := ⟨r, 2 * r, hr, by linarith⟩
  set Kc : Set M := ψ '' Metric.closedBall P' r with hKc
  have hKcl : IsClosed Kc :=
    ((isCompact_closedBall P' r).image h.contMDiff.continuous).isClosed
  set b : M → ℝ := fun x => if x ∈ range ψ then β (fibreInv ψ x) else 0 with hb
  have hb0 : ∀ x, x ∉ Kc → b x = 0 := by
    intro x hx
    by_cases hx' : x ∈ range ψ
    · have hd : r ≤ dist (fibreInv ψ x) P' := by
        by_contra hlt
        exact hx ⟨fibreInv ψ x, Metric.mem_closedBall.2 (not_le.1 hlt).le, h.apply_fibreInv hx'⟩
      simp only [hb, if_pos hx']
      exact β.zero_of_le_dist hd
    · simp only [hb, if_neg hx']
  have hsupp : tsupport b ⊆ Kc :=
    closure_minimal (fun x hx => by_contra fun hx' => hx (hb0 x hx')) hKcl
  refine ⟨b, χ, fun x₀ => ?_, χ.contDiff, χ.hasCompactSupport, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · by_cases hx₀ : x₀ ∈ range ψ
    · have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => β (fibreInv ψ x)) x₀ :=
        β.contDiff.contMDiff.contMDiffAt.comp x₀ (h.contMDiffAt_fibreInv hx₀)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [h.isOpen_range.mem_nhds hx₀] with x hx
      simp only [hb, if_pos hx]
    · have hx₀' : x₀ ∉ Kc := fun hx => hx₀ (image_subset_range _ _ hx)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKcl.isOpen_compl.mem_nhds hx₀'] with x hx
      exact hb0 x hx
  · by_cases hx : x ∈ range ψ
    · simp only [hb, if_pos hx]
      exact ⟨β.nonneg, β.le_one⟩
    · simp only [hb, if_neg hx]
      exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨Q, hQ, rfl⟩ := hsupp hx
    exact ⟨hrU hQ, mem_range_self Q⟩
  · obtain ⟨Q, hQ, rfl⟩ := hsupp hx
    rw [h.fibreInv_apply]
    exact χ.one_of_mem_closedBall hQ
  · have hcont : ContinuousAt (fibreInv ψ) P := (h.contMDiffAt_fibreInv hP).continuousAt
    filter_upwards [h.isOpen_range.mem_nhds hP,
      hcont.preimage_mem_nhds (Metric.closedBall_mem_nhds P' (half_pos hr))] with x hx hx'
    simp only [hb, if_pos hx]
    exact β.one_of_mem_closedBall hx'

/-! ### The straightening of a band -/

/-- The band `f` *straightened* in the chart `ψ` with the coefficients `a` and `D`: the
transversal through the core point `q = f (s, 0)` is the chart push by `t • D q` of the
transversal `t ↦ f (s, t * a q)`. -/
def straighten (ψ : EuclideanSpace ℝ (Fin 3) → M) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (a : M → ℝ) (D : M → EuclideanSpace ℝ (Fin 3)) (f : ℝ × ℝ → M) (p : ℝ × ℝ) : M :=
  chartPush ψ χ (p.2 • D (f (p.1, 0))) (f (p.1, p.2 * a (f (p.1, 0))))

section Straighten

variable {a : M → ℝ} {D : M → EuclideanSpace ℝ (Fin 3)} {f g : ℝ × ℝ → M} {s : ℝ}

/-- The straightened band has the same core. -/
theorem IsFibreChart.straighten_apply_zero (h : IsFibreChart o p e ψ) (s : ℝ) :
    straighten ψ χ a D f (s, 0) = f (s, 0) := by
  simp only [straighten, zero_smul, zero_mul]
  exact h.chartPush_zero _

/-- Where the coefficients are `1` and `0` the transversal does not change. -/
theorem IsFibreChart.straighten_of_eq (h : IsFibreChart o p e ψ) (ha : a (f (s, 0)) = 1)
    (hD : D (f (s, 0)) = 0) (t : ℝ) : straighten ψ χ a D f (s, t) = f (s, t) := by
  simp only [straighten, ha, hD, smul_zero, mul_one]
  exact h.chartPush_zero _

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Where the coefficient `a` vanishes the new transversal is the chart push of the core
point. -/
theorem straighten_of_eq_zero (ha : a (f (s, 0)) = 0) (t : ℝ) :
    straighten ψ χ a D f (s, t) = chartPush ψ χ (t • D (f (s, 0))) (f (s, 0)) := by
  simp only [straighten, ha, mul_zero]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The new transversal at a parameter depends only on the old transversal at this parameter. -/
theorem straighten_congr (hfg : ∀ t, f (s, t) = g (s, t)) (t : ℝ) :
    straighten ψ χ a D f (s, t) = straighten ψ χ a D g (s, t) := by
  simp only [straighten, hfg]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The straightening of a band of period `1` has period `1`. -/
theorem straighten_add_one (hper : ∀ s t, f (s + 1, t) = f (s, t)) (s t : ℝ) :
    straighten ψ χ a D f (s + 1, t) = straighten ψ χ a D f (s, t) := by
  simp only [straighten, hper]

/-- A point of the straightened band is an interior point exactly if the point of the band
which is pushed is one. -/
theorem IsFibreChart.isInteriorPoint_straighten_iff (h : IsFibreChart o p e ψ) (t : ℝ) :
    I.IsInteriorPoint (straighten ψ χ a D f (s, t)) ↔
      I.IsInteriorPoint (f (s, t * a (f (s, 0)))) :=
  h.isInteriorPoint_chartPush_iff

/-- **A smooth family of bands straightened with a smooth family of coefficients is a smooth
family**, on the product of the space of parameters with a strip. -/
theorem IsFibreChart.contMDiffOn_straighten [T2Space M] (h : IsFibreChart o p e ψ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {a : P → M → ℝ} {D : P → M → EuclideanSpace ℝ (Fin 3)}
    {f : P → ℝ × ℝ → M} {D₁ : Set ℝ}
    (ha : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ fun y : P × M => a y.1 y.2)
    (hD : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun y : P × M => D y.1 y.2)
    (hf : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) I ∞ (fun x : P × ℝ × ℝ => f x.1 x.2)
      (univ ×ˢ (D₁ ×ˢ univ))) :
    ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) I ∞
      (fun x : P × ℝ × ℝ => straighten ψ χ (a x.1) (D x.1) (f x.1) x.2)
      (univ ×ˢ (D₁ ×ˢ univ)) := by
  set Ω : Set (P × ℝ × ℝ) := univ ×ˢ (D₁ ×ˢ univ) with hΩ
  have hι : ContMDiff 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ, P × ℝ × ℝ) ∞
      fun x : P × ℝ × ℝ => (x.1, x.2.1, (0 : ℝ)) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have hκ : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) I ∞ (fun x : P × ℝ × ℝ => f x.1 (x.2.1, 0)) Ω :=
    hf.comp hι.contMDiffOn fun x hx => ⟨mem_univ _, hx.2.1, mem_univ _⟩
  have hfst : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ, P) ∞ (fun x : P × ℝ × ℝ => x.1) Ω :=
    contDiff_fst.contMDiff.contMDiffOn
  have hα : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ) ∞
      (fun x : P × ℝ × ℝ => a x.1 (f x.1 (x.2.1, 0))) Ω :=
    ha.comp_contMDiffOn (hfst.prodMk hκ)
  have hΔ : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : P × ℝ × ℝ => D x.1 (f x.1 (x.2.1, 0))) Ω :=
    hD.comp_contMDiffOn (hfst.prodMk hκ)
  have ht : ContDiffOn ℝ ∞ (fun x : P × ℝ × ℝ => x.2.2) Ω := by fun_prop
  have hρ : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ, P × ℝ × ℝ) ∞
      (fun x : P × ℝ × ℝ => (x.1, x.2.1, x.2.2 * a x.1 (f x.1 (x.2.1, 0)))) Ω := by
    rw [contMDiffOn_iff_contDiffOn]
    have h1 : ContDiffOn ℝ ∞ (fun x : P × ℝ × ℝ => x.1) Ω := by fun_prop
    have h2 : ContDiffOn ℝ ∞ (fun x : P × ℝ × ℝ => x.2.1) Ω := by fun_prop
    exact h1.prodMk (h2.prodMk (ht.mul (contMDiffOn_iff_contDiffOn.1 hα)))
  have hin : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) I ∞
      (fun x : P × ℝ × ℝ => f x.1 (x.2.1, x.2.2 * a x.1 (f x.1 (x.2.1, 0)))) Ω :=
    hf.comp hρ fun x hx => ⟨mem_univ _, hx.2.1, mem_univ _⟩
  have hv : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : P × ℝ × ℝ => x.2.2 • D x.1 (f x.1 (x.2.1, 0))) Ω :=
    (contMDiffOn_iff_contDiffOn.2 ht).smul hΔ
  exact (h.contMDiff_chartPush hχ hc).comp_contMDiffOn (hv.prodMk hin)

/-- A band straightened with smooth coefficients is smooth on a strip on which the band is. -/
theorem IsFibreChart.contMDiffOn_straighten_band [T2Space M] (h : IsFibreChart o p e ψ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hD : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ D) {D₁ : Set ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (D₁ ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (straighten ψ χ a D f) (D₁ ×ˢ univ) := by
  have hfam := h.contMDiffOn_straighten hχ hc (P := ℝ) (a := fun _ => a) (D := fun _ => D)
    (f := fun _ => f) (D₁ := D₁) (ha.comp contMDiff_snd) (hD.comp contMDiff_snd)
    (hf.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2)
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ => ((0 : ℝ), q) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  exact hfam.comp hι.contMDiffOn fun q hq => ⟨mem_univ _, hq⟩

/-- Let the coefficients be `1` and `0` off a closed set.  Near the transversal through a point
of the core off this set, the straightened band is the band. -/
theorem IsFibreChart.eventually_straighten_eq (h : IsFibreChart o p e ψ) {K : Set M}
    (hK : IsClosed K) (htriv : ∀ q ∉ K, a q = 1 ∧ D q = 0) {D₁ : Set ℝ} {s₀ t₀ : ℝ}
    (hcore : ContinuousWithinAt (fun s => f (s, 0)) D₁ s₀) (hq : f (s₀, 0) ∉ K) :
    ∀ᶠ q in 𝓝[D₁ ×ˢ univ] (s₀, t₀), straighten ψ χ a D f q = f q := by
  have h1 : ∀ᶠ s in 𝓝[D₁] s₀, f (s, 0) ∉ K :=
    hcore.eventually (hK.isOpen_compl.mem_nhds hq)
  have h2 : Filter.Tendsto Prod.fst (𝓝[D₁ ×ˢ univ] ((s₀, t₀) : ℝ × ℝ)) (𝓝[D₁] s₀) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun q hq => hq.1
  filter_upwards [h2.eventually h1] with q hq'
  obtain ⟨ha1, hD0⟩ := htriv _ hq'
  exact h.straighten_of_eq ha1 hD0 q.2

/-! ### Bands read in the chart -/

/-- The differential of a band at a point whose image lies in the chart is the differential of
the chart applied to the derivative of the band read in the chart. -/
theorem IsFibreChart.mfderiv_eq_comp_fderiv_fibreInv (h : IsFibreChart o p e ψ) {x : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f x) (hx : f x ∈ range ψ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I f x v : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (fibreInv ψ (f x))
        (fderiv ℝ (fun y => fibreInv ψ (f y)) x v) := by
  have hev : f =ᶠ[𝓝 x] ψ ∘ fun y => fibreInv ψ (f y) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hx)] with y hy
    exact (h.apply_fibreInv hy).symm
  have hBc : ContDiffAt ℝ ∞ (fun y => fibreInv ψ (f y)) x :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hx).comp x hf)
  have hBd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => fibreInv ψ (f y)) x :=
    (hBc.differentiableAt (by simp)).mdifferentiableAt
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (fibreInv ψ (f x)) :=
    h.contMDiff.mdifferentiable (by simp) _
  have hcomp := mfderiv_comp x hψd hBd
  have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
  rw [mfderiv_eq_fderiv] at hcomp
  exact DFunLike.congr_fun (h1.trans hcomp) v

/-- Where the differential of a band is injective and the image lies in the chart, the
derivative of the band read in the chart is injective. -/
theorem IsFibreChart.injective_fderiv_fibreInv_comp_of_contMDiffAt (h : IsFibreChart o p e ψ)
    {x : ℝ × ℝ} (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f x) (hx : f x ∈ range ψ)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f x)) :
    Injective (fderiv ℝ (fun y => fibreInv ψ (f y)) x) := by
  intro v w hvw
  apply hinj
  have hv := h.mfderiv_eq_comp_fderiv_fibreInv hf hx v
  have hw := h.mfderiv_eq_comp_fderiv_fibreInv hf hx w
  rw [hvw] at hv
  exact hv.trans hw.symm

/-! ### The differential of the straightened band along the core -/

/-- The derivative at a point of the line `t = 0` of `(s, t) ↦ g (s, t * α s) + t • w (s, t)`. -/
theorem hasFDerivAt_reparam_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ × ℝ → V} {L : ℝ × ℝ →L[ℝ] V} {α : ℝ → ℝ} {w : ℝ × ℝ → V} {s₀ : ℝ}
    (hg : HasFDerivAt g L (s₀, 0)) (hα : DifferentiableAt ℝ α s₀)
    (hw : DifferentiableAt ℝ w (s₀, 0)) :
    HasFDerivAt (fun p : ℝ × ℝ => g (p.1, p.2 * α p.1) + p.2 • w p)
      (L.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (α s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (w (s₀, 0))) (s₀, 0) := by
  have hα' : HasFDerivAt (fun p : ℝ × ℝ => α p.1)
      ((fderiv ℝ α s₀).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s₀, 0) :=
    HasFDerivAt.comp (s₀, (0 : ℝ)) (by exact hα.hasFDerivAt) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 * α p.1)
      (α s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s₀, 0) := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s₀, (0 : ℝ)))).mul hα').congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => by simp
  have hρ : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2 * α p.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (α s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s₀, 0) :=
    hasFDerivAt_fst.prodMk h2
  have hg' : HasFDerivAt g L ((fun p : ℝ × ℝ => (p.1, p.2 * α p.1)) (s₀, 0)) := by
    simpa using hg
  have hcomp := HasFDerivAt.comp (s₀, (0 : ℝ)) hg' hρ
  have hsm : HasFDerivAt (fun p : ℝ × ℝ => p.2 • w p)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (w (s₀, 0))) (s₀, 0) := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s₀, (0 : ℝ)))).smul hw.hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => by simp
  exact hcomp.add hsm

/-- Near a point of the core which lies in the chart, the straightened band read in the chart is
the reparametrised band plus the displacement. -/
theorem IsFibreChart.eventually_fibreInv_straighten (h : IsFibreChart o p e ψ) {s₀ : ℝ}
    (hf : ContinuousAt f (s₀, 0)) (hα : ContinuousAt (fun s => a (f (s, 0))) s₀)
    (hq : f (s₀, 0) ∈ range ψ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, 0), f (q.1, q.2 * a (f (q.1, 0))) ∈ range ψ ∧
      fibreInv ψ (straighten ψ χ a D f q) = fibreInv ψ (f (q.1, q.2 * a (f (q.1, 0)))) +
        q.2 • (χ (fibreInv ψ (f (q.1, q.2 * a (f (q.1, 0))))) • D (f (q.1, 0))) := by
  have hα' : ContinuousAt (fun q : ℝ × ℝ => a (f (q.1, 0))) (s₀, 0) :=
    ContinuousAt.comp (g := fun s : ℝ => a (f (s, 0))) (f := Prod.fst) (x := (s₀, 0)) hα
      continuousAt_fst
  have hρ : ContinuousAt (fun q : ℝ × ℝ => (q.1, q.2 * a (f (q.1, 0)))) (s₀, 0) :=
    continuousAt_fst.prodMk (continuousAt_snd.mul hα')
  have hf' : ContinuousAt f ((fun q : ℝ × ℝ => (q.1, q.2 * a (f (q.1, 0)))) (s₀, 0)) := by
    simpa using hf
  have hcomp : ContinuousAt (fun q : ℝ × ℝ => f (q.1, q.2 * a (f (q.1, 0)))) (s₀, 0) :=
    ContinuousAt.comp (g := f) hf' hρ
  have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, 0), f (q.1, q.2 * a (f (q.1, 0))) ∈ range ψ :=
    hcomp.preimage_mem_nhds (h.isOpen_range.mem_nhds (by simpa using hq))
  filter_upwards [hmem] with q hq'
  refine ⟨hq', ?_⟩
  rw [straighten, h.fibreInv_chartPush hq', smul_comm]

/-- **The straightened band read in the chart, to first order along the core.**  At a point of
the core which lies in the chart, the derivative of the straightened band read in the chart is
the derivative of the band along the core, and `a` times its transversal derivative plus the
displacement `χ • D`. -/
theorem IsFibreChart.hasFDerivAt_fibreInv_straighten (h : IsFibreChart o p e ψ)
    (hχ : ContDiff ℝ ∞ χ) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hD : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ D) {s₀ : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (s₀, 0)) (hq : f (s₀, 0) ∈ range ψ) :
    HasFDerivAt (fun q : ℝ × ℝ => fibreInv ψ (straighten ψ χ a D f q))
      ((fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (f q)) (s₀, 0)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (a (f (s₀, 0)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (χ (fibreInv ψ (f (s₀, 0))) • D (f (s₀, 0)))) (s₀, 0) := by
  -- the band read in the chart
  have hg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => fibreInv ψ (f q)) (s₀, 0) :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hq).comp (s₀, 0) hf)
  have hgd : HasFDerivAt (fun q : ℝ × ℝ => fibreInv ψ (f q))
      (fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (f q)) (s₀, 0)) (s₀, 0) :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  -- the core and the coefficients along it
  have hι : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => (s, (0 : ℝ))) s₀ :=
    (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffAt
  have hcore : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => f (s, 0)) s₀ :=
    ContMDiffAt.comp (g := f) s₀ hf hι
  have hα : ContDiffAt ℝ ∞ (fun s : ℝ => a (f (s, 0))) s₀ :=
    contMDiffAt_iff_contDiffAt.1 (ha.contMDiffAt.comp s₀ hcore)
  have hΔ : ContDiffAt ℝ ∞ (fun s : ℝ => D (f (s, 0))) s₀ :=
    contMDiffAt_iff_contDiffAt.1 (hD.contMDiffAt.comp s₀ hcore)
  -- the displacement
  set α : ℝ → ℝ := fun s => a (f (s, 0)) with hαdef
  have hα2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => α q.1) (s₀, 0) :=
    ContDiffAt.comp (g := α) (f := Prod.fst) (s₀, (0 : ℝ)) hα contDiffAt_fst
  have hΔ2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => D (f (q.1, 0))) (s₀, 0) :=
    ContDiffAt.comp (g := fun s : ℝ => D (f (s, 0))) (f := Prod.fst) (s₀, (0 : ℝ)) hΔ
      contDiffAt_fst
  have hρ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, q.2 * α q.1)) (s₀, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.mul hα2)
  have hg' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => fibreInv ψ (f q))
      ((fun q : ℝ × ℝ => (q.1, q.2 * α q.1)) (s₀, 0)) := by
    simpa using hg
  have hgρ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => fibreInv ψ (f (q.1, q.2 * α q.1))) (s₀, 0) :=
    ContDiffAt.comp (g := fun q : ℝ × ℝ => fibreInv ψ (f q)) (s₀, (0 : ℝ)) hg' hρ
  have hw : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      χ (fibreInv ψ (f (q.1, q.2 * α q.1))) • D (f (q.1, 0))) (s₀, 0) :=
    ((hχ.contDiffAt.comp (s₀, (0 : ℝ)) hgρ).smul hΔ2).differentiableAt (by simp)
  have key := hasFDerivAt_reparam_add_smul hgd (hα.differentiableAt (by simp)) hw
  have hev := h.eventually_fibreInv_straighten (χ := χ) (D := D) hf.continuousAt
    hα.continuousAt hq
  refine (key.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hev] with q hq'
    exact hq'.2
  · simp [hαdef]

/-- **The differential of the straightened band along the core.**  At a point of the core which
lies in the chart, the differential of the straightened band is injective if, read in the chart,
the velocity of the core and the new transversal derivative (`a` times the old one plus the
displacement `χ • D`) are linearly independent. -/
theorem IsFibreChart.injective_mfderiv_straighten (h : IsFibreChart o p e ψ)
    (hχ : ContDiff ℝ ∞ χ) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hD : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ D) {s₀ : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (s₀, 0)) (hq : f (s₀, 0) ∈ range ψ)
    (hlin : LinearIndependent ℝ ![fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (f q)) (s₀, 0) (1, 0),
      a (f (s₀, 0)) • fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (f q)) (s₀, 0) (0, 1) +
        χ (fibreInv ψ (f (s₀, 0))) • D (f (s₀, 0))]) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (straighten ψ χ a D f) (s₀, 0)) := by
  set G := fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (f q)) (s₀, 0) with hG
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    G.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (a (f (s₀, 0)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (χ (fibreInv ψ (f (s₀, 0))) • D (f (s₀, 0))) with hL
  have hFd : HasFDerivAt (fun q : ℝ × ℝ => fibreInv ψ (straighten ψ χ a D f q)) L (s₀, 0) :=
    h.hasFDerivAt_fibreInv_straighten hχ ha hD hf hq
  -- the derivative in the chart is injective
  have hLapp : ∀ v : ℝ × ℝ, L v = v.1 • G (1, 0) +
      v.2 • (a (f (s₀, 0)) • G (0, 1) + χ (fibreInv ψ (f (s₀, 0))) • D (f (s₀, 0))) := by
    rintro ⟨x, y⟩
    have h1 : G (x, a (f (s₀, 0)) * y) = x • G (1, 0) + (a (f (s₀, 0)) * y) • G (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have h2 : L (x, y) = G (x, a (f (s₀, 0)) * y) +
        y • (χ (fibreInv ψ (f (s₀, 0))) • D (f (s₀, 0))) := by
      simp [hL]
    rw [h2, h1]
    module
  have hLinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    rw [hLapp] at hxy
    have := LinearIndependent.pair_iff.1 hlin x y hxy
    exact Prod.ext this.1 this.2
  -- the straightened band is the chart applied to its reading
  have hcont : ContinuousAt (fun s => a (f (s, 0))) s₀ := by
    have hι : ContinuousAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s₀ := by fun_prop
    exact ha.continuous.continuousAt.comp (ContinuousAt.comp (g := f) hf.continuousAt hι)
  have hev : straighten ψ χ a D f =ᶠ[𝓝 (s₀, 0)]
      ψ ∘ fun q : ℝ × ℝ => fibreInv ψ (straighten ψ χ a D f q) := by
    filter_upwards [h.eventually_fibreInv_straighten (χ := χ) (D := D) hf.continuousAt hcont hq]
      with q hq'
    have hmem : straighten ψ χ a D f q ∈ range ψ := chartPush_mem_range_iff.2 hq'.1
    exact (h.apply_fibreInv hmem).symm
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ
      (fibreInv ψ (straighten ψ χ a D f (s₀, 0))) :=
    h.contMDiff.mdifferentiable (by simp) _
  have hBd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q : ℝ × ℝ => fibreInv ψ (straighten ψ χ a D f q)) (s₀, 0) :=
    hFd.differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp (s₀, (0 : ℝ)) hψd hBd
  have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
  rw [mfderiv_eq_fderiv, hFd.fderiv] at hcomp
  rw [h1, hcomp]
  exact (injective_mfderiv_of_preservesAt (h.preserves _)).comp hLinj

end Straighten

end Skein.Fibred
