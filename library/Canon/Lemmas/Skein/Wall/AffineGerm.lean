/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.PeriodizeWindow
import Canon.Lemmas.Skein.Wall.ChartDisplace
import Canon.Lemmas.Skein.Wall.ChartJet
import Canon.Lemmas.Skein.Wall.StraightenPoint
import Canon.Lemmas.Skein.Wall.ThinWall
import Canon.Lemmas.Skein.Wall.TwistWindow

/-!
# Germs which are affine along a window of a core

Over a wall chart `ψ`, the band of a component of a germ of a tangle is read as a map `p` of the
strip into `ℝ³`; along a window of the core it may be replaced by an affine band
`(s, t) ↦ γ s + t • ξ s` over the same core `γ`, for a field `ξ` which is independent of the
velocity of the core.

## Main results

* `Skein.KRel.exists_germ_of_field`: the germ whose band along the window, for small `t`, is
  `ψ (p + λ s • (γ s + t • ξ s - p))`, for a cut-off `λ` and a field `ξ`.
* `Skein.KRel.exists_affine_germ`: a germ is made affine along the inner part of a window along
  which the shadow of the core is transverse to the lines parallel to the wall, by a field with
  vanishing first coordinate.
* `Skein.KRel.exists_affine_germ_of_field`: the field of a germ which is affine along a window
  is changed.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Cut-offs and periods -/

/-- The product of a smooth function with a map which is smooth at the points of the closed
support of the function is smooth. -/
theorem contDiff_smul_of_forall_contDiffAt {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → ℝ} {f : P → V} (hφ : ContDiff ℝ ∞ φ)
    (hf : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ f z) : ContDiff ℝ ∞ fun z => φ z • f z := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact hφ.contDiffAt.smul (hf z hz)
  · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]

/-- A smooth map of the strip which vanishes outside a window shorter than `1` in the first
variable is made periodic of period `1` in the first variable: there is a smooth map of period
`1` which coincides with it over the period around the window. -/
theorem exists_periodic_one_eq_window {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D₀ : ℝ × ℝ → V} (hD₀ : ContDiff ℝ ∞ D₀) {s₀ r : ℝ} (hr : r < 1 / 2)
    (h0 : ∀ s t, r ≤ |s - s₀| → D₀ (s, t) = 0) :
    ∃ D : ℝ × ℝ → V, ContDiff ℝ ∞ D ∧ (∀ s t, D (s + 1, t) = D (s, t)) ∧
      ∀ s t, |s - s₀| ≤ 1 / 2 → D (s, t) = D₀ (s, t) := by
  have hpi := Real.pi_pos
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨B, hB, hBper, hBeq⟩ := Analysis.exists_periodic_eq_window
    (B₀ := fun τ σ => D₀ (σ / (2 * Real.pi), τ)) (s₀ := 2 * Real.pi * s₀) (r := 2 * Real.pi * r)
    (hD₀.comp ((contDiff_snd.div_const _).prodMk contDiff_fst)) (by nlinarith)
    (fun τ σ hσ => h0 _ _ (by
      have e : σ / (2 * Real.pi) - s₀ = (σ - 2 * Real.pi * s₀) / (2 * Real.pi) := by
        field_simp
      rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), le_div_iff₀
        (by positivity)]
      linarith))
  refine ⟨fun q => B q.2 (2 * Real.pi * q.1),
    hB.comp (contDiff_snd.prodMk (contDiff_const.mul contDiff_fst)), fun s t => ?_,
    fun s t hs => ?_⟩
  · show B t (2 * Real.pi * (s + 1)) = B t (2 * Real.pi * s)
    rw [mul_add, mul_one]
    exact hBper t _
  · show B t (2 * Real.pi * s) = D₀ (s, t)
    rw [hBeq t _ (by
      rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
      nlinarith), mul_div_cancel_left₀ _ h2pi]

/-- The union of the integer translates of a closed interval is closed. -/
theorem isClosed_setOf_exists_int_abs_sub_le (s₀ r : ℝ) :
    IsClosed {s : ℝ | ∃ z : ℤ, |s - z - s₀| ≤ r} := by
  have hcl : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have heq : {s : ℝ | ∃ z : ℤ, |s - z - s₀| ≤ r} =
      (fun s : ℝ => Metric.infDist (s - s₀) (range ((↑) : ℤ → ℝ))) ⁻¹' Iic r := by
    ext s
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨z, hz⟩
      refine (Metric.infDist_le_dist_of_mem (mem_range_self z)).trans ?_
      rw [Real.dist_eq]
      have e : s - s₀ - z = s - z - s₀ := by ring
      rw [e]
      exact hz
    · intro h
      obtain ⟨y, ⟨z, rfl⟩, hy⟩ := hcl.exists_infDist_eq_dist (range_nonempty _) (s - s₀)
      refine ⟨z, ?_⟩
      rw [hy, Real.dist_eq] at h
      have e : s - s₀ - z = s - z - s₀ := by ring
      rwa [e] at h
  rw [heq]
  exact isClosed_Iic.preimage ((Metric.continuous_infDist_pt _).comp (by fun_prop))

/-! ### The germ of a field along a window -/

section Germ

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The band map of a component of a germ of a tangle is smooth at the points of the strip whose
first parameter is not an end. -/
theorem IsTangleGerm.contMDiffAt_elim_of_mem_interior (hg : IsTangleGerm I X c a)
    (k : Fin n ⊕ Fin m) {q : ℝ × ℝ} (hq : q.1 ∈ interior (coreDom (n := n) (m := m) k)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c a k) q := by
  rcases k with i | j
  · exact (hg.closed.1 i).contMDiffAt
  · rw [coreDom_inr, interior_Icc] at hq
    exact (hg.contMDiffOn j).contMDiffAt
      (prod_mem_nhds (Icc_mem_nhds hq.1 hq.2) Filter.univ_mem)

/-- The band map of a component of a germ of a tangle, read in a wall chart, is smooth at the
points of the strip which it sends over the domain of the base chart and whose first parameter
is not an end. -/
theorem IsWallChart.contDiffAt_fibreInv_elim_of_mem (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) {q : ℝ × ℝ}
    (hq : q.1 ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (Sum.elim c a k q).1 ∈ e.source) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => fibreInv ψ (Sum.elim c a k y)) q :=
  contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (g := fibreInv ψ) q
      (hψ.isFibreChart.contMDiffAt_fibreInv (hψ.mem_range_iff.2 hsrc))
      (hg.contMDiffAt_elim_of_mem_interior k hq))

/-- The velocity of the core of a component of a germ of a tangle, read in a wall chart, is the
derivative of the band map along the core. -/
theorem IsWallChart.hasDerivAt_fibreInv_core (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) (hsrc : (core c a k s).1 ∈ e.source) :
    HasDerivAt (fun s' => fibreInv ψ (core c a k s'))
      (fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (Sum.elim c a k q)) (s, 0) (1, 0)) s := by
  have hsrc' : (Sum.elim c a k (s, 0)).1 ∈ e.source := by rwa [← core_eq_elim]
  have hd := ((hψ.contDiffAt_fibreInv_elim_of_mem hg k (q := (s, 0)) hs hsrc').differentiableAt
    (by simp)).hasFDerivAt
  have h := hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => ?_)
  show fibreInv ψ (core c a k s') = fibreInv ψ (Sum.elim c a k (s', 0))
  rw [core_eq_elim]

/-- The transversal derivative of the band of a component of a germ of a tangle, read in a wall
chart, is the derivative of the band map across the core. -/
theorem IsWallChart.hasDerivAt_fibreInv_elim_snd (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) (hsrc : (core c a k s).1 ∈ e.source) :
    HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k (s, t)))
      (fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (Sum.elim c a k q)) (s, 0) (0, 1)) 0 := by
  have hsrc' : (Sum.elim c a k (s, 0)).1 ∈ e.source := by rwa [← core_eq_elim]
  have hd := ((hψ.contDiffAt_fibreInv_elim_of_mem hg k (q := (s, 0)) hs hsrc').differentiableAt
    (by simp)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)))
  exact h

/-- The velocity of the core and the transversal derivative of the band of a component of a germ
of a tangle, read in a wall chart, are linearly independent. -/
theorem IsWallChart.linearIndependent_of_hasDerivAt (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) (hsrc : (core c a k s).1 ∈ e.source)
    {v J : EuclideanSpace ℝ (Fin 3)}
    (hv : HasDerivAt (fun s' => fibreInv ψ (core c a k s')) v s)
    (hJ : HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k (s, t))) J 0) :
    LinearIndependent ℝ ![v, J] := by
  rw [hv.unique (hψ.hasDerivAt_fibreInv_core hg hs hsrc),
    hJ.unique (hψ.hasDerivAt_fibreInv_elim_snd hg hs hsrc)]
  have hinj := hψ.injective_fderiv_fibreInv_elim hg hs hsrc
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  rw [← map_smul, ← map_smul, ← map_add] at hxy
  have h0 := (injective_iff_map_eq_zero _).1 hinj _ hxy
  simpa [Prod.ext_iff] using h0

/-- The derivative of the first coordinate of the shadow of the core of a component of a germ of
a tangle in the base chart of a wall chart is the first coordinate of the velocity of the core
read in the wall chart. -/
theorem IsWallChart.deriv_chart_core_zero (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s).1 ∈ e.source)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : HasDerivAt (fun s' => fibreInv ψ (core c a k s')) v s) :
    deriv (fun s' => e (core c a k s').1 0) s = v 0 := by
  have hev : (fun s' => e (core c a k s').1 0) =ᶠ[𝓝 s]
      fun s' => EuclideanSpace.proj (0 : Fin 3) (fibreInv ψ (core c a k s')) := by
    filter_upwards [(continuous_fst.continuousAt.comp
      (hψ.contMDiffAt_core hg hs hsrc).continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds hsrc)] with s' hs'
    exact hψ.chart_fst_apply_zero hs'
  rw [hev.deriv_eq]
  have h := (EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hv
  exact h.deriv

/-- The derivative of the band map of a component of a germ of a tangle read in a wall chart,
taken along the core and applied to a fixed vector, is a smooth function of the parameter of the
core. -/
theorem IsWallChart.contDiffAt_fderiv_fibreInv_elim (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) (hsrc : (core c a k s).1 ∈ e.source)
    (w : ℝ × ℝ) :
    ContDiffAt ℝ ∞
      (fun s' : ℝ => fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (Sum.elim c a k q)) (s', 0) w) s := by
  have hsrc' : (Sum.elim c a k (s, 0)).1 ∈ e.source := by rwa [← core_eq_elim]
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (Sum.elim c a k q))) (s, 0) :=
    (hψ.contDiffAt_fibreInv_elim_of_mem hg k (q := (s, 0)) hs hsrc').fderiv_right (m := ∞)
      (by simp)
  have h3 : ContDiffAt ℝ ∞ (fun s : ℝ => (s, (0 : ℝ))) s := by fun_prop
  have h4 : ContDiffAt ℝ ∞
      (fun s' : ℝ => fderiv ℝ (fun q : ℝ × ℝ => fibreInv ψ (Sum.elim c a k q)) (s', 0)) s :=
    ContDiffAt.comp s h2 h3
  exact h4.clm_apply contDiffAt_const

/-- **The germ of a field along a window.**  Let a window of a core of a germ of a tangle lie
over a wall chart `ψ`, in which the band is read as the map `p` and the core as the curve `γ`.
Let `λ` be a smooth function which vanishes off the inner window `|s - s₀| < δ₁` and `ξ` a
smooth field such that along the inner window the vector `J + λ s • (ξ s - J)`, `J` the
transversal derivative of `p`, is independent of the velocity of `γ`.  Then there is a germ of
a tangle with the same cores, equal to the given one off the window, which along the window and
for small `t` is `ψ (p + λ s • (γ s + t • ξ s - p))`. -/
theorem exists_germ_of_field (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ δ δ₁ : ℝ} (hδ : δ₁ < δ) (hδ2 : δ < 1 / 2)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k₀ s).1 ∈ e.source)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hlam0 : ∀ s, δ₁ ≤ |s - s₀| → lam s = 0)
    {ξ : ℝ → EuclideanSpace ℝ (Fin 3)} (hξ : ContDiff ℝ ∞ ξ)
    (himm : ∀ s, |s - s₀| ≤ δ₁ → ∀ v J : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun s' => fibreInv ψ (core c a k₀ s')) v s →
      HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k₀ (s, t))) J 0 →
      LinearIndependent ℝ ![v, J + lam s • (ξ s - J)]) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (τ : ℝ), 0 < τ ∧
      IsTangleGerm I X c' a' ∧ SameCores c' c a' a ∧
      EqOffArc c' c a' a k₀ (s₀ - δ) (s₀ + δ) ∧
      ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ → Sum.elim c' a' k₀ (s, t) =
        ψ (fibreInv ψ (Sum.elim c a k₀ (s, t)) +
          lam s • (fibreInv ψ (core c a k₀ s) + t • ξ s -
            fibreInv ψ (Sum.elim c a k₀ (s, t)))) := by
  have hF := hψ.isFibreChart
  set b : ℝ × ℝ → S × ℝ := Sum.elim c a k₀ with hb
  set p : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ (b q) with hp
  have hcoreb : ∀ s, core c a k₀ s = b (s, 0) := fun s => core_eq_elim c a k₀ s
  have hIw : ∀ s, |s - s₀| ≤ δ → s ∈ Icc (s₀ - δ) (s₀ + δ) := fun s hs => by
    rw [abs_le] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- a tube around the window is over the chart
  obtain ⟨τ₀, hτ₀, htube⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t : ℝ,
      |t| ≤ τ₀ → (b (s, t)).1 ∈ e.source := by
    have hcont : ContinuousOn (fun z : ℝ × ℝ × ℝ => (b (z.2.1, z.2.2)).1)
        (univ ×ˢ (interior (coreDom (n := n) (m := m) k₀) ×ˢ univ)) := by
      intro z hz
      have h1 : ContinuousAt b (z.2.1, z.2.2) :=
        (hg.contMDiffAt_elim_of_mem_interior k₀ (q := (z.2.1, z.2.2)) hz.2.1).continuousAt
      have h2 : ContinuousAt (fun z : ℝ × ℝ × ℝ => (z.2.1, z.2.2)) z := by fun_prop
      exact (continuous_fst.continuousAt.comp (ContinuousAt.comp (g := b)
        (f := fun z : ℝ × ℝ × ℝ => (z.2.1, z.2.2)) (x := z) h1 h2)).continuousWithinAt
    obtain ⟨τ₀, hτ₀, h⟩ := exists_pos_forall_apply_mem_of_isCompact hcont e.open_source
      (Q := ({0} : Set ℝ) ×ˢ Icc (s₀ - δ) (s₀ + δ)) (isCompact_singleton.prod isCompact_Icc)
      (fun q hq => hwin hq.2) (fun q hq => by
        have := hsrc q.2 hq.2
        rwa [hcoreb] at this)
    exact ⟨τ₀, hτ₀, fun s hs t ht => h (0, s) ⟨rfl, hs⟩ t ht⟩
  have hpsm : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ₀ → ContDiffAt ℝ ∞ p (s, t) := fun s t hs ht =>
    hψ.contDiffAt_fibreInv_elim_of_mem hg k₀ (hwin (hIw s hs)) (htube s (hIw s hs) t ht)
  -- the cut-off across the band
  have hτ : 0 < τ₀ / 3 := by positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨τ₀ / 3, 2 * (τ₀ / 3), hτ, by linarith⟩
  have hχ1 : ∀ t : ℝ, |t| ≤ τ₀ / 3 → χ t = 1 := fun t ht =>
    χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using ht)
  have hχ0 : ∀ t : ℝ, 2 * (τ₀ / 3) ≤ |t| → χ t = 0 := fun t ht =>
    χ.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  -- the displacement over the window
  set φ : ℝ × ℝ → ℝ := fun q => lam q.1 * χ q.2 with hφdef
  set R : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => p (q.1, 0) + q.2 • ξ q.1 - p q with hRdef
  have hφ : ContDiff ℝ ∞ φ := (hlam.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  have hφ0 : ∀ q : ℝ × ℝ, δ₁ ≤ |q.1 - s₀| ∨ 2 * (τ₀ / 3) ≤ |q.2| → φ q = 0 := by
    rintro q (h | h)
    · simp [hφdef, hlam0 q.1 h]
    · simp [hφdef, hχ0 q.2 h]
  have hφsupp : ∀ q ∈ tsupport φ, |q.1 - s₀| ≤ δ₁ ∧ |q.2| ≤ 2 * (τ₀ / 3) := by
    have hcl : IsClosed {q : ℝ × ℝ | |q.1 - s₀| ≤ δ₁ ∧ |q.2| ≤ 2 * (τ₀ / 3)} := by
      rw [ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    refine closure_minimal (fun q hq => ?_) hcl
    by_contra hn
    refine hq (hφ0 q ?_)
    by_contra hn'
    rw [not_or, not_le, not_le] at hn'
    exact hn ⟨hn'.1.le, hn'.2.le⟩
  have hR : ∀ q : ℝ × ℝ, |q.1 - s₀| ≤ δ₁ → |q.2| ≤ 2 * (τ₀ / 3) → ContDiffAt ℝ ∞ R q :=
    fun q h1 h2 =>
      ((ContDiffAt.comp (g := p) (f := fun q : ℝ × ℝ => (q.1, (0 : ℝ))) q
          (hpsm q.1 0 (h1.trans hδ.le) (by simpa using hτ₀.le))
          (contDiffAt_fst.prodMk contDiffAt_const)).add
        (contDiffAt_snd.smul (hξ.contDiffAt.comp q contDiffAt_fst))).sub
        (hpsm q.1 q.2 (h1.trans hδ.le) (by linarith))
  have hD₀ : ContDiff ℝ ∞ fun q => φ q • R q :=
    contDiff_smul_of_forall_contDiffAt hφ fun q hq => hR q (hφsupp q hq).1 (hφsupp q hq).2
  obtain ⟨D, hD, hDper, hDeq⟩ := exists_periodic_one_eq_window hD₀ (hδ.trans hδ2)
    (fun s t h => by simp [hφ0 (s, t) (Or.inl h)])
  -- the displacement is supported over the translates of the inner window
  have hDz : ∀ s t, ∃ z : ℤ, |s - z - s₀| ≤ 1 / 2 ∧ D (s, t) = φ (s - z, t) • R (s - z, t) := by
    intro s t
    refine ⟨round (s - s₀), ?_, ?_⟩
    · have h := abs_sub_round (s - s₀)
      have e1 : s - round (s - s₀) - s₀ = s - s₀ - round (s - s₀) := by ring
      rw [e1]
      exact h
    · have h1 := apply_add_int_of_periodic hDper (round (s - s₀)) (s - round (s - s₀)) t
      rw [sub_add_cancel] at h1
      rw [h1]
      refine hDeq _ _ ?_
      have h := abs_sub_round (s - s₀)
      have e1 : s - round (s - s₀) - s₀ = s - s₀ - round (s - s₀) := by ring
      rw [e1]
      exact h
  have hDne : ∀ q : ℝ × ℝ, D q ≠ 0 → ∃ z : ℤ, |q.1 - z - s₀| < δ₁ ∧ |q.2| < 2 * (τ₀ / 3) := by
    intro q hq
    obtain ⟨z, -, hz⟩ := hDz q.1 q.2
    refine ⟨z, ?_⟩
    by_contra hn
    refine hq ?_
    rw [show q = (q.1, q.2) from rfl, hz, hφ0 (q.1 - z, q.2) ?_, zero_smul]
    by_contra hn'
    rw [not_or, not_le, not_le] at hn'
    exact hn hn'
  have hDsupp : ∀ q ∈ tsupport D, ∃ z : ℤ, |q.1 - z - s₀| ≤ δ₁ ∧ |q.2| ≤ 2 * (τ₀ / 3) := by
    have hcl : IsClosed {q : ℝ × ℝ | (∃ z : ℤ, |q.1 - z - s₀| ≤ δ₁) ∧ |q.2| ≤ 2 * (τ₀ / 3)} := by
      rw [ofPred_and]
      exact ((isClosed_setOf_exists_int_abs_sub_le s₀ δ₁).preimage continuous_fst).inter
        (isClosed_le (by fun_prop) continuous_const)
    intro q hq
    have h : q ∈ {q : ℝ × ℝ | (∃ z : ℤ, |q.1 - z - s₀| ≤ δ₁) ∧ |q.2| ≤ 2 * (τ₀ / 3)} :=
      closure_minimal (fun q hq => by
        obtain ⟨z, h1, h2⟩ := hDne q hq
        exact ⟨⟨z, h1.le⟩, h2.le⟩) hcl hq
    obtain ⟨⟨z, hz⟩, h2⟩ := h
    exact ⟨z, hz, h2⟩
  -- a translate of the window which meets the parameters of the component
  have hwz : ∀ (s : ℝ) (z : ℤ), s ∈ coreDom (n := n) (m := m) k₀ → |s - z - s₀| ≤ δ →
      s ∈ interior (coreDom (n := n) (m := m) k₀) ∧ (∀ t, b (s, t) = b (s - z, t)) ∧
        (k₀.isLeft ∨ z = 0) := by
    intro s z hs hz
    have hmem := hwin (hIw _ hz)
    rcases k₀ with i | j
    · refine ⟨by rw [coreDom_inl, interior_univ]; exact mem_univ _, fun t => ?_, Or.inl rfl⟩
      have h1 := apply_add_int_of_periodic (hg.closed.2.1 i) z (s - z) t
      rw [sub_add_cancel] at h1
      exact h1
    · rw [coreDom_inr, interior_Icc] at hmem
      rw [coreDom_inr] at hs
      have hz0 : z = 0 := by
        have h1 : (z : ℝ) < 1 := by linarith [hmem.1, hs.2]
        have h2 : (-1 : ℝ) < z := by linarith [hmem.2, hs.1]
        have h1' : z < 1 := by exact_mod_cast h1
        have h2' : -1 < z := by exact_mod_cast h2
        omega
      subst hz0
      rw [Int.cast_zero, sub_zero] at hmem
      exact ⟨by rw [coreDom_inr, interior_Icc]; exact hmem,
        fun t => by rw [Int.cast_zero, sub_zero], Or.inr rfl⟩
  have hcore : ∀ s, D (s, 0) = 0 := fun s => by
    obtain ⟨z, -, hz⟩ := hDz s 0
    rw [hz]
    simp [hRdef]
  -- the displaced band read in the chart, near the inner window
  have hDwin : ∀ s t, |s - s₀| ≤ 1 / 2 → |t| ≤ τ₀ / 3 →
      D (s, t) = lam s • (p (s, 0) + t • ξ s - p (s, t)) := fun s t hs ht => by
    rw [hDeq s t hs]
    simp [hφdef, hRdef, hχ1 t ht]
  refine ⟨fun i => displaceBand ψ D k₀ c a (Sum.inl i),
    fun j => displaceBand ψ D k₀ c a (Sum.inr j), τ₀ / 3, hτ,
    hg.displaceBand hψ hD hcore (fun _ => hDper) (fun q hq hqd => ?_) (fun s hs hsd => ?_),
    sameCores_displaceBand ψ k₀ c a hcore, fun k s hs hn t => ?_, fun s t hs ht => ?_⟩
  · -- the support is over the chart
    obtain ⟨z, hz1, hz2⟩ := hDsupp q hq
    obtain ⟨h1, h2, -⟩ := hwz q.1 z hqd (hz1.trans hδ.le)
    refine ⟨h1, ?_⟩
    rw [show q = (q.1, q.2) from rfl]
    change (b (q.1, q.2)).1 ∈ e.source
    rw [h2 q.2]
    exact htube _ (hIw _ (hz1.trans hδ.le)) _ (by linarith)
  · -- the displaced band is immersed along the core
    obtain ⟨z, hz1, -⟩ := hDsupp (s, 0) hs
    obtain ⟨-, h2, h3⟩ := hwz s z hsd (hz1.trans hδ.le)
    change Injective (fderiv ℝ (fun q => p q + D q) (s, 0))
    -- reduction to the window
    have hred : fderiv ℝ (fun q => p q + D q) (s, 0) =
        fderiv ℝ (fun q => p q + D q) (s - z, 0) := by
      rcases h3 with hl | rfl
      · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hl
        have hper : ∀ s t, (fun q => p q + D q) (s + 1, t) = (fun q => p q + D q) (s, t) :=
          fun s t => by
            show fibreInv ψ (c i (s + 1, t)) + D (s + 1, t) = fibreInv ψ (c i (s, t)) + D (s, t)
            rw [hg.closed.2.1 i s t, hDper s t]
        have := fderiv_add_int_of_periodic (g := fun q => p q + D q) hper z (s - z) 0
        rwa [sub_add_cancel] at this
      · simp
    rw [hred]
    set s' : ℝ := s - z with hs'
    -- near the window the displaced band is explicit
    set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun q => p q + lam q.1 • (p (q.1, 0) + q.2 • ξ q.1 - p q) with hG
    have hev : (fun q => p q + D q) =ᶠ[𝓝 ((s', 0) : ℝ × ℝ)] G := by
      have hopen : IsOpen {q : ℝ × ℝ | |q.1 - s₀| < 1 / 2 ∧ |q.2| < τ₀ / 3} := by
        rw [ofPred_and]
        exact (isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)
      have hmem : ((s', 0) : ℝ × ℝ) ∈ {q : ℝ × ℝ | |q.1 - s₀| < 1 / 2 ∧ |q.2| < τ₀ / 3} :=
        ⟨by linarith, by simpa using hτ⟩
      filter_upwards [hopen.mem_nhds hmem] with q hq
      rw [show q = (q.1, q.2) from rfl, hDwin q.1 q.2 hq.1.le hq.2.le]
    rw [hev.fderiv_eq]
    have hps : ContDiffAt ℝ ∞ p (s', 0) := hpsm s' 0 (hz1.trans hδ.le) (by simpa using hτ₀.le)
    have hGd : DifferentiableAt ℝ G (s', 0) := by
      have h1 : ContDiffAt ℝ ∞ G (s', 0) :=
        hps.add (((hlam.contDiffAt.comp _ contDiffAt_fst)).smul
          (((ContDiffAt.comp (g := p) (f := fun q : ℝ × ℝ => (q.1, (0 : ℝ))) (s', 0) hps
            (contDiffAt_fst.prodMk contDiffAt_const)).add
            (contDiffAt_snd.smul (hξ.contDiffAt.comp _ contDiffAt_fst))).sub hps))
      exact h1.differentiableAt (by simp)
    set A := fderiv ℝ G (s', 0) with hA
    have hAd : HasFDerivAt G A (s', 0) := hGd.hasFDerivAt
    -- the velocity of the core
    have h10 : HasDerivAt (fun σ : ℝ => G (σ, 0)) (A (1, 0)) s' := by
      have h := hAd.comp_hasDerivAt s' ((hasDerivAt_id s').prodMk (hasDerivAt_const s' (0 : ℝ)))
      exact h
    have hv : HasDerivAt (fun σ => fibreInv ψ (core c a k₀ σ)) (A (1, 0)) s' := by
      refine h10.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
      show fibreInv ψ (core c a k₀ σ) = p (σ, 0) + lam σ • (p (σ, 0) + (0 : ℝ) • ξ σ - p (σ, 0))
      rw [hcoreb]
      simp [hp]
    -- the transversal derivative
    have hJ : HasDerivAt (fun t : ℝ => p (s', t)) (fderiv ℝ p (s', 0) (0, 1)) 0 := by
      have h := (hps.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) s').prodMk (hasDerivAt_id (0 : ℝ)))
      exact h
    have h01 : HasDerivAt (fun t : ℝ => G (s', t)) (A (0, 1)) 0 := by
      have h := hAd.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) s').prodMk (hasDerivAt_id (0 : ℝ)))
      exact h
    have h01' : HasDerivAt (fun t : ℝ => G (s', t))
        (fderiv ℝ p (s', 0) (0, 1) + lam s' • (0 + (1 : ℝ) • ξ s' - fderiv ℝ p (s', 0) (0, 1)))
        0 :=
      hJ.add ((((hasDerivAt_const (0 : ℝ) (p (s', 0))).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (ξ s'))).sub hJ).const_smul (lam s'))
    have hA01 : A (0, 1) = fderiv ℝ p (s', 0) (0, 1) +
        lam s' • (ξ s' - fderiv ℝ p (s', 0) (0, 1)) := by
      rw [h01.unique h01']
      simp
    have hli := himm s' hz1 (A (1, 0)) (fderiv ℝ p (s', 0) (0, 1)) hv hJ
    rw [← hA01] at hli
    rw [LinearIndependent.pair_iff] at hli
    refine (injective_iff_map_eq_zero A).2 fun w hw => ?_
    have hw' : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hw', map_add, map_smul, map_smul] at hw
    obtain ⟨h1, h2⟩ := hli w.1 w.2 hw
    exact Prod.ext h1 h2
  · -- equality off the window
    rw [elim_displaceBand]
    by_cases hk : k = k₀
    · subst hk
      rw [displaceBand_self]
      refine chartDisplace_of_eq_zero ?_
      by_contra hne
      obtain ⟨z, hz1, -⟩ := hDne (s, t) hne
      obtain ⟨-, -, h3⟩ := hwz s z hs (hz1.le.trans hδ.le)
      refine hn ⟨s - z, hIw _ (hz1.le.trans hδ.le), rfl, ?_⟩
      rcases h3 with hl | rfl
      · exact Or.inr ⟨hl, -z, by push_cast; ring⟩
      · exact Or.inl (by simp)
    · rw [displaceBand_of_ne ψ D c a hk]
  · -- the formula along the window
    rw [elim_displaceBand, displaceBand_self,
      chartDisplace_of_mem_range hF (hψ.mem_range_iff.2 (htube s (hIw s hs) t (by linarith))),
      hDwin s t (hs.trans (by linarith)) ht, hcoreb]

/-- **A germ is made affine along a window.**  Let a window of a core of a germ of a tangle lie
over a wall chart `ψ`, and let the shadow of the core be transverse to the lines parallel to the
wall along the window.  Then there is a germ with the same cores, equal to the given one off the
window, which on the inner window `|s - s₀| ≤ δ'` and for small `t` is `ψ (γ s + t • α s)`, `γ`
the core read in the chart and `α` a smooth field with vanishing first coordinate; along the
whole window its transversal derivative is that of the given germ modulo the velocity of the
core. -/
theorem exists_affine_germ (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ δ δ' : ℝ} (hδ' : 0 < δ') (hδ : δ' < δ) (hδ2 : δ < 1 / 2)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k₀ s).1 ∈ e.source)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c a k₀ s').1 0) s ≠ 0) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (α : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ), 0 < τ ∧
      IsTangleGerm I X c' a' ∧ SameCores c' c a' a ∧
      EqOffArc c' c a' a k₀ (s₀ - δ) (s₀ + δ) ∧ ContDiff ℝ ∞ α ∧ (∀ s, α s 0 = 0) ∧
      (∀ s t, |s - s₀| ≤ δ' → |t| ≤ τ →
        Sum.elim c' a' k₀ (s, t) = ψ (fibreInv ψ (core c a k₀ s) + t • α s)) ∧
      ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ v J : EuclideanSpace ℝ (Fin 3),
        HasDerivAt (fun s' => fibreInv ψ (core c a k₀ s')) v s →
        HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k₀ (s, t))) J 0 →
        ∃ r : ℝ, HasDerivAt (fun t => fibreInv ψ (Sum.elim c' a' k₀ (s, t)))
          (J + r • v) 0 := by
  have hF := hψ.isFibreChart
  set p : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ (Sum.elim c a k₀ q) with hp
  set v₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => fderiv ℝ p (s, 0) (1, 0) with hv₀
  set J₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => fderiv ℝ p (s, 0) (0, 1) with hJ₀
  have hIw : ∀ s, |s - s₀| ≤ δ → s ∈ Icc (s₀ - δ) (s₀ + δ) := fun s hs => by
    rw [abs_le] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hwI : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), |s - s₀| ≤ δ := fun s hs => by
    rw [abs_le]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hv : ∀ s, |s - s₀| ≤ δ →
      HasDerivAt (fun s' => fibreInv ψ (core c a k₀ s')) (v₀ s) s := fun s hs =>
    hψ.hasDerivAt_fibreInv_core hg (hwin (hIw s hs)) (hsrc s (hIw s hs))
  have hJ : ∀ s, |s - s₀| ≤ δ → HasDerivAt (fun t => p (s, t)) (J₀ s) 0 := fun s hs =>
    hψ.hasDerivAt_fibreInv_elim_snd hg (hwin (hIw s hs)) (hsrc s (hIw s hs))
  have hv0 : ∀ s, |s - s₀| ≤ δ → v₀ s 0 ≠ 0 := fun s hs => by
    rw [← hψ.deriv_chart_core_zero hg (interior_subset (hwin (hIw s hs))) (hsrc s (hIw s hs))
      (hv s hs)]
    exact htr s (hIw s hs)
  -- the radii and the cut-offs
  set δ₁ : ℝ := δ' + (δ - δ') / 3 with hδ₁
  set δ₂ : ℝ := δ' + 2 * ((δ - δ') / 3) with hδ₂
  have h1 : δ' < δ₁ := by rw [hδ₁]; linarith
  have h2 : δ₁ < δ₂ := by rw [hδ₁, hδ₂]; linarith
  have h3 : δ₂ < δ := by rw [hδ₂]; linarith
  let lam : ContDiffBump s₀ := ⟨δ', δ₁, hδ', h1⟩
  let lam₂ : ContDiffBump s₀ := ⟨δ₁, δ₂, hδ'.trans h1, h2⟩
  have hlam1 : ∀ s : ℝ, |s - s₀| ≤ δ' → lam s = 1 := fun s hs =>
    lam.one_of_mem_closedBall (by simpa [Real.dist_eq] using hs)
  have hlam0 : ∀ s : ℝ, δ₁ ≤ |s - s₀| → lam s = 0 := fun s hs =>
    lam.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have hlam₂1 : ∀ s : ℝ, |s - s₀| ≤ δ₁ → lam₂ s = 1 := fun s hs =>
    lam₂.one_of_mem_closedBall (by simpa [Real.dist_eq] using hs)
  have hlam₂0 : ∀ s : ℝ, δ₂ ≤ |s - s₀| → lam₂ s = 0 := fun s hs =>
    lam₂.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  -- the field: the transversal derivative, made parallel to the wall along the core
  set α : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s => lam₂ s • (J₀ s - (J₀ s 0 / v₀ s 0) • v₀ s) with hα
  have hαsm : ContDiff ℝ ∞ α := by
    refine contDiff_smul_of_forall_contDiffAt lam₂.contDiff fun s hs => ?_
    rw [lam₂.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hs
    have hs' : |s - s₀| ≤ δ := hs.trans h3.le
    have hJs : ContDiffAt ℝ ∞ J₀ s :=
      hψ.contDiffAt_fderiv_fibreInv_elim hg (hwin (hIw s hs')) (hsrc s (hIw s hs')) (0, 1)
    have hvs : ContDiffAt ℝ ∞ v₀ s :=
      hψ.contDiffAt_fderiv_fibreInv_elim hg (hwin (hIw s hs')) (hsrc s (hIw s hs')) (1, 0)
    have hpr : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiffAt ℝ ∞ f s →
        ContDiffAt ℝ ∞ (fun s => f s 0) s := fun hf =>
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp s hf
    exact hJs.sub (((hpr hJs).div (hpr hvs) (hv0 s hs')).smul hvs)
  have hα0 : ∀ s, α s 0 = 0 := by
    intro s
    by_cases hs : |s - s₀| < δ₂
    · have := hv0 s (hs.le.trans h3.le)
      simp only [hα, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ this, sub_self, mul_zero]
    · simp [hα, hlam₂0 s (not_lt.1 hs)]
  have hαin : ∀ s, |s - s₀| ≤ δ₁ → α s = J₀ s - (J₀ s 0 / v₀ s 0) • v₀ s := fun s hs => by
    simp only [hα, hlam₂1 s hs, one_smul]
  have himm : ∀ s, |s - s₀| ≤ δ₁ → ∀ v J : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun s' => fibreInv ψ (core c a k₀ s')) v s →
      HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k₀ (s, t))) J 0 →
      LinearIndependent ℝ ![v, J + lam s • (α s - J)] := by
    intro s hs v J hv' hJ'
    have hs' : |s - s₀| ≤ δ := hs.trans (h2.trans h3).le
    have hli := hψ.linearIndependent_of_hasDerivAt hg (hwin (hIw s hs')) (hsrc s (hIw s hs'))
      hv' hJ'
    have ev := hv'.unique (hv s hs')
    have eJ := hJ'.unique (hJ s hs')
    rw [hαin s hs, ← ev, ← eJ]
    have e1 : J + lam s • (J - (J 0 / v 0) • v - J) = (-(lam s * (J 0 / v 0))) • v + J := by
      module
    rw [e1, LinearIndependent.pair_add_smul_right_iff]
    exact hli
  obtain ⟨c', a', τ, hτ, hg', hsame, hoff, hform⟩ := exists_germ_of_field hψ hg (h2.trans h3)
    hδ2 hwin hsrc lam.contDiff hlam0 hαsm himm
  refine ⟨c', a', α, τ, hτ, hg', hsame, hoff, hαsm, hα0, fun s t hs ht => ?_,
    fun s hs v J hv' hJ' => ?_⟩
  · rw [hform s t (hs.trans (h1.trans (h2.trans h3)).le) ht, hlam1 s hs, one_smul,
      add_sub_cancel]
  · have hs' := hwI s hs
    have ev := hv'.unique (hv s hs')
    have eJ := hJ'.unique (hJ s hs')
    refine ⟨-(lam s * (J 0 / v 0)), ?_⟩
    have hd : HasDerivAt
        (fun t : ℝ => p (s, t) + lam s • (fibreInv ψ (core c a k₀ s) + t • α s - p (s, t)))
        (J + lam s • (0 + (1 : ℝ) • α s - J)) 0 :=
      hJ'.add ((((hasDerivAt_const (0 : ℝ) (fibreInv ψ (core c a k₀ s))).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (α s))).sub hJ').const_smul (lam s))
    have hval : J + lam s • (0 + (1 : ℝ) • α s - J) = J + (-(lam s * (J 0 / v 0))) • v := by
      by_cases h : |s - s₀| ≤ δ₁
      · rw [hαin s h, ← ev, ← eJ]
        module
      · rw [hlam0 s (not_le.1 h).le]
        simp
    rw [← hval]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hτ] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    show fibreInv ψ (Sum.elim c' a' k₀ (s, t)) = _
    rw [hform s t hs' ht.le, hF.fibreInv_apply]

/-- **The field of an affine germ is changed.**  Let a germ of a tangle be `ψ (γ s + t • α s)`
along a window of a core over a wall chart `ψ`, for `|t| ≤ τ`, the shadow of the core being
transverse to the lines parallel to the wall along the window, and let `β` be a smooth field
with vanishing first coordinate, which does not vanish along the window and is `α` near its two
ends.  Then there is a germ with the same cores, equal to the given one off the window, which is
`ψ (γ s + t • β s)` on the whole window for small `t`. -/
theorem exists_affine_germ_of_field (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ δ δ₁ τ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ) (hδ2 : δ < 1 / 2) (hτ : 0 < τ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k₀ s).1 ∈ e.source)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c a k₀ s').1 0) s ≠ 0)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)}
    (haff : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ (fibreInv ψ (core c a k₀ s) + t • α s))
    (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ s, β s 0 = 0)
    (hβne : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), β s ≠ 0)
    (hend : ∀ s, δ₁ ≤ |s - s₀| → |s - s₀| ≤ δ → β s = α s) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (τ' : ℝ), 0 < τ' ∧
      IsTangleGerm I X c' a' ∧ SameCores c' c a' a ∧
      EqOffArc c' c a' a k₀ (s₀ - δ) (s₀ + δ) ∧
      ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ' →
        Sum.elim c' a' k₀ (s, t) = ψ (fibreInv ψ (core c a k₀ s) + t • β s) := by
  have hF := hψ.isFibreChart
  have hIw : ∀ s, |s - s₀| ≤ δ → s ∈ Icc (s₀ - δ) (s₀ + δ) := fun s hs => by
    rw [abs_le] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the given germ read in the chart
  have hpaff : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ → fibreInv ψ (Sum.elim c a k₀ (s, t)) =
      fibreInv ψ (core c a k₀ s) + t • α s := fun s t hs ht => by
    rw [haff s t hs ht, hF.fibreInv_apply]
  have hJα : ∀ s, |s - s₀| ≤ δ → ∀ J : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k₀ (s, t))) J 0 → J = α s := by
    intro s hs J hJ
    have hd : HasDerivAt (fun t : ℝ => fibreInv ψ (core c a k₀ s) + t • α s) (α s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (α s)).const_add
        (fibreInv ψ (core c a k₀ s))
    refine hJ.unique (hd.congr_of_eventuallyEq ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hτ] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact hpaff s t hs ht.le
  -- the cut-off
  set δ₃ : ℝ := (δ₁ + δ) / 2 with hδ₃
  have h1 : δ₁ < δ₃ := by rw [hδ₃]; linarith
  have h3 : δ₃ < δ := by rw [hδ₃]; linarith
  let mu : ContDiffBump s₀ := ⟨δ₁, δ₃, hδ₁, h1⟩
  have hmu1 : ∀ s : ℝ, |s - s₀| ≤ δ₁ → mu s = 1 := fun s hs =>
    mu.one_of_mem_closedBall (by simpa [Real.dist_eq] using hs)
  have hmu0 : ∀ s : ℝ, δ₃ ≤ |s - s₀| → mu s = 0 := fun s hs =>
    mu.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have himm : ∀ s, |s - s₀| ≤ δ₃ → ∀ v J : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun s' => fibreInv ψ (core c a k₀ s')) v s →
      HasDerivAt (fun t => fibreInv ψ (Sum.elim c a k₀ (s, t))) J 0 →
      LinearIndependent ℝ ![v, J + mu s • (β s - J)] := by
    intro s hs v J hv hJ
    have hs' : |s - s₀| ≤ δ := hs.trans h3.le
    by_cases h : |s - s₀| ≤ δ₁
    · rw [hmu1 s h, one_smul, add_sub_cancel]
      have hv0 : v 0 ≠ 0 := by
        rw [← hψ.deriv_chart_core_zero hg (interior_subset (hwin (hIw s hs')))
          (hsrc s (hIw s hs')) hv]
        exact htr s (hIw s hs')
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have hx : x = 0 := by
        have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hxy
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hβ0 s, mul_zero, add_zero,
          PiLp.zero_apply] at h0
        exact (mul_eq_zero.1 h0).resolve_right hv0
      rw [hx, zero_smul, zero_add] at hxy
      exact ⟨hx, (smul_eq_zero.1 hxy).resolve_right (hβne s (hIw s hs'))⟩
    · rw [hend s (not_le.1 h).le hs', ← hJα s hs' J hJ, sub_self, smul_zero, add_zero]
      exact hψ.linearIndependent_of_hasDerivAt hg (hwin (hIw s hs')) (hsrc s (hIw s hs')) hv hJ
  obtain ⟨c', a', τ₁, hτ₁, hg', hsame, hoff, hform⟩ := exists_germ_of_field hψ hg h3 hδ2 hwin
    hsrc mu.contDiff hmu0 hβ himm
  refine ⟨c', a', min τ₁ τ, lt_min hτ₁ hτ, hg', hsame, hoff, fun s t hs ht => ?_⟩
  rw [hform s t hs (ht.trans (min_le_left _ _)), hpaff s t hs (ht.trans (min_le_right _ _))]
  by_cases h : |s - s₀| ≤ δ₁
  · rw [hmu1 s h, one_smul, add_sub_cancel]
  · rw [hend s (not_le.1 h).le hs, sub_self, smul_zero, add_zero]

end Germ

end Skein.KRel
