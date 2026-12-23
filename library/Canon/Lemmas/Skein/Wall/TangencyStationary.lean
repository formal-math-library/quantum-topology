/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TangencyPencil

/-!
# The stationary strands of a pushed local family are not tangent to the wall

A family of germs of tangles which moves only over the unit disc of a wall chart and begins with
cores transverse to the wall is pushed, in the coordinates of the chart, by the displacements
`Skein.KRel.tangencyDisp χ μ`, where the damping function `χ` of the shadow vanishes off the disc
of radius `11/8`.  A strand which is not over the unit disc does not move in the given family,
so near its parameters the first coordinate of the pushed core depends on the coefficients of the
displacement and the parameter alone (`Skein.KRel.pushedCoord`).  Off the disc of radius `11/8`
the strand is not displaced at all and stays transverse; over the annulus between the radii
`5/4` and `11/8` it stays transverse for small coefficients, by compactness.

## Main definitions

* `Skein.KRel.pushedCoord χ μ ψ C A k`: the first coordinate of the displaced point of the core
  of the component `k` at the time `0`, as a function of the coefficients and the parameter.

## Main results

* `Skein.KRel.IsWallChart.eventually_forall_not_pushedCoord_tangent`: for small coefficients the
  displaced beginning of the family has no tangency with the wall off the open disc of radius
  `5/4`.
* `Skein.KRel.IsWallChart.pushedCoord_tangent_of_isTangentAt`: a tangency of a pushed family at
  a parameter which is not over the unit disc is a tangency of the displaced beginning.
* `Skein.KRel.IsWallChart.eventually_forall_not_isTangentAt_of_le_norm`: for small coefficients
  the pushed families have no tangency with the wall at the parameters whose point of the given
  family lies off the open disc of radius `5/4`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

open Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W X : Set S} {n m : ℕ}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
  {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : ℝ → ℝ}

/-! ### Tangency and the parameters of one point -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Tangency to the wall does not depend on the parameter chosen for a point of a core of a
germ of a tangle. -/
theorem SameParam.isTangentAt_iff {K : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {L : ℝ → Fin m → ℝ × ℝ → S × ℝ} {u : ℝ} (hg : IsTangleGerm I X (K u) (L u))
    {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (h : SameParam k k' s s') :
    IsTangentAt e K L u k s ↔ IsTangentAt e K L u k' s' := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · exact Iff.rfl
  · refine (isTangentAt_add_intCast (fun t => ?_) z s).symm
    exact (SameParam.core_eq hg ⟨Eq.refl k, Or.inr ⟨hk, 1, by push_cast; exact Eq.refl _⟩⟩).symm

/-- Near a parameter of a core of a germ of a tangle whose point lies over the domain of a wall
chart, the points of the core lie over this domain. -/
theorem IsWallChart.eventually_core_mem_source (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core c a k s).1 ∈ e.source) : ∀ᶠ t in 𝓝 s, (core c a k t).1 ∈ e.source :=
  (continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs hsrc)).eventually
    (e.open_source.mem_nhds hsrc)

/-! ### The first coordinate of the displaced beginning -/

/-- The first coordinate, in the wall chart `ψ`, of the point of the core of the component `k`
of the family at the time `0` and the parameter `z.2`, displaced by
`Skein.KRel.tangencyDisp χ μ` with the coefficients `z.1`. -/
def pushedCoord (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (C : ℝ → Fin n → ℝ × ℝ → S × ℝ)
    (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m)
    (z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × ℝ) : ℝ :=
  (coreCoord ψ C A k (0, z.2) + tangencyDisp χ μ (z.1, coreCoord ψ C A k (0, z.2))) 0

/-- The first coordinate of the displaced beginning is smooth in the coefficients and the
parameter, at the interior parameters whose point lies over the domain of the base chart. -/
theorem IsWallChart.contDiffAt_pushedCoord (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (hχ : ContDiff ℝ ∞ χ) (hμ : ContDiff ℝ ∞ μ)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (C 0) (A 0) k s).1 ∈ e.source) (a : (ℝ × ℝ × ℝ) × ℝ × ℝ) :
    ContDiffAt ℝ ∞ (pushedCoord χ μ ψ C A k) (a, s) := by
  have hq : ContDiffAt ℝ ∞ (fun t : ℝ => coreCoord ψ C A k (0, t)) s :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => Fibred.fibreInv ψ (core (C p.1) (A p.1) k p.2)) s
      (hψ.contDiffAt_fibreInv_core hG hs hsrc) (contDiffAt_const.prodMk contDiffAt_id)
  have hq' : ContDiffAt ℝ ∞
      (fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × ℝ => coreCoord ψ C A k (0, z.2)) (a, s) :=
    ContDiffAt.comp (g := fun t : ℝ => coreCoord ψ C A k (0, t)) (a, s) hq contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × ℝ =>
      tangencyDisp χ μ (z.1, coreCoord ψ C A k (0, z.2))) (a, s) :=
    ContDiffAt.comp (g := tangencyDisp χ μ) (a, s) (contDiff_tangencyDisp hχ hμ).contDiffAt
      (contDiffAt_fst.prodMk hq')
  exact ContDiffAt.comp (g := fun v : EuclideanSpace ℝ (Fin 3) => v 0) (a, s)
    (contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).contDiffAt (hq'.add hd)

/-- With coefficients zero, the first coordinate of the displaced beginning is, near a parameter
whose point lies over the domain of the base chart, the first coordinate of the shadow of the
core. -/
theorem IsWallChart.pushedCoord_zero_eventuallyEq (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X (C 0) (A 0)) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core (C 0) (A 0) k s).1 ∈ e.source) :
    (fun t => pushedCoord χ μ ψ C A k (0, t)) =ᶠ[𝓝 s]
      fun t => e (core (C 0) (A 0) k t).1 0 := by
  filter_upwards [hψ.eventually_core_mem_source hg hs hsrc] with t ht
  simp only [pushedCoord, tangencyDisp_zero, add_zero]
  exact hψ.fibreInv_apply_zero ht

/-- Near a parameter whose point lies over the domain of the base chart, off the disc outside
which the damping function `χ` vanishes, the first coordinate of the displaced beginning is the
first coordinate of the shadow of the core, whatever the coefficients. -/
theorem IsWallChart.pushedCoord_eventuallyEq_of_lt_norm (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X (C 0) (A 0)) {r : ℝ}
    (hχsupp : ∀ v : EuclideanSpace ℝ (Fin 2), r < ‖v‖ → χ v = 0) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core (C 0) (A 0) k s).1 ∈ e.source)
    (hr : r < ‖e (core (C 0) (A 0) k s).1‖) (a : (ℝ × ℝ × ℝ) × ℝ × ℝ) :
    (fun t => pushedCoord χ μ ψ C A k (a, t)) =ᶠ[𝓝 s]
      fun t => e (core (C 0) (A 0) k t).1 0 := by
  have hcn : ContinuousAt (fun t => e (core (C 0) (A 0) k t).1) s :=
    ContinuousAt.comp (g := e) (e.continuousAt hsrc)
      (continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs hsrc))
  filter_upwards [hψ.eventually_core_mem_source hg hs hsrc,
    hcn.norm.eventually (lt_mem_nhds hr)] with t ht htn
  have hsh : shadowL (coreCoord ψ C A k (0, t)) = e (core (C 0) (A 0) k t).1 :=
    (hψ.isFibreChart.chart_proj_fibreInv (hψ.mem_range_iff.2 ht)).symm
  have hχ0 : χ (shadowL (coreCoord ψ C A k (0, t))) = 0 := hχsupp _ (by rw [hsh]; exact htn)
  have h1 : pushedCoord χ μ ψ C A k (a, t) = coreCoord ψ C A k (0, t) 0 := by
    simp only [pushedCoord, PiLp.add_apply, tangencyDisp_apply_zero, hχ0, zero_mul, add_zero]
  rw [h1]
  exact hψ.fibreInv_apply_zero ht

/-- **The displaced beginning stays transverse off the inner disc.**  Let the family begin with
cores transverse to the wall and let `χ` vanish off the disc of radius `11/8`.  For all small
coefficients, the first coordinate of the displaced beginning and its derivative along the core
do not vanish together at a parameter of `[0, 1]` whose point lies over the domain of the chart,
outside the open disc of radius `5/4`. -/
theorem IsWallChart.eventually_forall_not_pushedCoord_tangent [T2Space S]
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (h0 : IsCoreTransverse o W (C 0) (A 0)) (hχ : ContDiff ℝ ∞ χ) (hμ : ContDiff ℝ ∞ μ)
    (hχsupp : ∀ v : EuclideanSpace ℝ (Fin 2), 11 / 8 < ‖v‖ → χ v = 0) (k : Fin n ⊕ Fin m) :
    ∀ᶠ a : (ℝ × ℝ × ℝ) × ℝ × ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
      (core (C 0) (A 0) k s).1 ∈ e.source → 5 / 4 ≤ ‖e (core (C 0) (A 0) k s).1‖ →
      ¬(pushedCoord χ μ ψ C A k (a, s) = 0 ∧
        deriv (fun t => pushedCoord χ μ ψ C A k (a, t)) s = 0) := by
  have hF := hψ.isFibreChart
  have hg0 : IsTangleGerm I X (C 0) (A 0) := hG.isTangleGerm (left_mem_Icc.2 zero_le_one)
  -- the parameters over the closed annulus form a compact set
  set Ann : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 (11 / 8) ∩ {v | 5 / 4 ≤ ‖v‖} with hAnn
  have hAnnc : IsCompact Ann :=
    (isCompact_closedBall 0 (11 / 8)).inter_right (isClosed_le continuous_const continuous_norm)
  have hDc : IsClosed (e.symm '' Ann) := (hF.isCompact_symm_image hAnnc).isClosed
  set Z : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun s => (core (C 0) (A 0) k s).1) ⁻¹' (e.symm '' Ann)
    with hZ
  have hZc : IsCompact Z := by
    have hcont : ContinuousOn (fun s => (core (C 0) (A 0) k s).1) (Icc (0 : ℝ) 1) :=
      continuous_fst.comp_continuousOn ((hg0.continuousOn_core k).mono (Icc_subset_coreDom k))
    exact isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc hDc) inter_subset_left
  -- near the coefficients zero and a parameter over the annulus there is no tangency
  have hloc : ∀ s ∈ Z, ∀ᶠ z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × ℝ in 𝓝 (0, s),
      ¬(pushedCoord χ μ ψ C A k (z.1, z.2) = 0 ∧
        deriv (fun t => pushedCoord χ μ ψ C A k (z.1, t)) z.2 = 0) := by
    rintro s ⟨hs01, hsD⟩
    have hs : s ∈ coreDom (n := n) (m := m) k := Icc_subset_coreDom k hs01
    obtain ⟨hsrc, -⟩ := hF.mem_symm_image_iff.1 hsD
    have hint := hψ.mem_interior_coreDom hg0 hs hsrc
    have hsm := hψ.contDiffAt_pushedCoord hG hχ hμ hint hsrc 0
    have hc0 : ContinuousAt (pushedCoord χ μ ψ C A k) (0, s) := hsm.continuousAt
    have hc1 := Fibred.continuousAt_deriv_snd hsm
    have heq := hψ.pushedCoord_zero_eventuallyEq (χ := χ) (μ := μ) hg0 hs hsrc
    by_cases hw : e (core (C 0) (A 0) k s).1 0 = 0
    · have hd : deriv (fun t => pushedCoord χ μ ψ C A k (0, t)) s ≠ 0 := by
        rw [heq.deriv_eq]
        exact h0 e ψ hψ k s hs hsrc hw
      filter_upwards [hc1.eventually_ne hd] with z hz hcon
      exact hz hcon.2
    · have hv : pushedCoord χ μ ψ C A k (0, s) ≠ 0 := by
        have h1 : pushedCoord χ μ ψ C A k (0, s) = e (core (C 0) (A 0) k s).1 0 :=
          heq.self_of_nhds
        rw [h1]
        exact hw
      filter_upwards [hc0.eventually_ne hv] with z hz hcon
      exact hz hcon.1
  filter_upwards [hZc.eventually_forall_of_forall_eventually
    (P := fun a s => ¬(pushedCoord χ μ ψ C A k (a, s) = 0 ∧
      deriv (fun t => pushedCoord χ μ ψ C A k (a, t)) s = 0)) hloc] with a ha s hs01 hsrc hnorm
    hcon
  have hs : s ∈ coreDom (n := n) (m := m) k := Icc_subset_coreDom k hs01
  by_cases hle : ‖e (core (C 0) (A 0) k s).1‖ ≤ 11 / 8
  · exact ha s ⟨hs01, hF.mem_symm_image_iff.2 ⟨hsrc, mem_closedBall_zero_iff.2 hle, hnorm⟩⟩ hcon
  · -- off the support of the damping function the strand is not displaced
    rw [not_le] at hle
    have heq := hψ.pushedCoord_eventuallyEq_of_lt_norm (μ := μ) hg0 hχsupp hs hsrc hle a
    have h1 : pushedCoord χ μ ψ C A k (a, s) = e (core (C 0) (A 0) k s).1 0 := heq.self_of_nhds
    have hd := h0 e ψ hψ k s hs hsrc (by rw [← h1]; exact hcon.1)
    rw [← heq.deriv_eq] at hd
    exact hd hcon.2

/-! ### Tangencies of a pushed family on the stationary strands -/

/-- **A tangency on a stationary strand is a tangency of the displaced beginning.**  Let the
family `(C, A)` move only over the unit disc of the wall chart, and let the core of the component
`k` of `(K, L)` at the time `u` be the core of `(C, A)` displaced by `tangencyDisp χ μ` with the
coefficients `b`.  At a parameter whose point of `(C, A)` lies over the domain of the chart and
not over the unit disc, the strand of `(C, A)` is at its beginning, and a tangency of `(K, L)`
with the wall is a common zero of the first coordinate of the displaced beginning and of its
derivative along the core. -/
theorem IsWallChart.pushedCoord_tangent_of_isTangentAt [T2Space S] (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (hloc : IsLocalTangleFamily e C A)
    {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    {b : (ℝ × ℝ × ℝ) × ℝ × ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : Fin n ⊕ Fin m}
    (hpush : ∀ s ∈ coreDom (n := n) (m := m) k, ∀ q, core (C u) (A u) k s = ψ q →
      core (K u) (L u) k s = ψ (q + tangencyDisp χ μ (b, q)))
    {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core (C u) (A u) k s).1 ∈ e.source) (hnorm : 1 < ‖e (core (C u) (A u) k s).1‖)
    (ht : IsTangentAt e K L u k s) :
    core (C u) (A u) k s = core (C 0) (A 0) k s ∧ pushedCoord χ μ ψ C A k (b, s) = 0 ∧
      deriv (fun t => pushedCoord χ μ ψ C A k (b, t)) s = 0 := by
  have hF := hψ.isFibreChart
  have hD : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (hF.isCompact_symm_image (isCompact_closedBall 0 1)).isClosed
  have hout : (core (C u) (A u) k s).1 ∉
      e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro hmem
    have h1 := (hF.mem_symm_image_iff.1 hmem).2
    rw [mem_closedBall_zero_iff] at h1
    linarith
  have hgu := hG.isTangleGerm hu
  have hint := hψ.mem_interior_coreDom hgu hs hsrc
  have hev := IsLocalTangleFamilyOn.eventually_core_eq hD hG hloc hint hu hout
  have hcore : core (C u) (A u) k s = core (C 0) (A 0) k s := hev.self_of_nhds u hu
  have heq : (fun t => e (core (K u) (L u) k t).1 0) =ᶠ[𝓝 s]
      fun t => pushedCoord χ μ ψ C A k (b, t) := by
    filter_upwards [hev, mem_interior_iff_mem_nhds.1 hint,
      hψ.eventually_core_mem_source hgu hs hsrc] with t ht1 ht2 ht3
    have h1 : core (C u) (A u) k t = ψ (coreCoord ψ C A k (0, t)) := by
      rw [ht1 u hu] at ht3 ⊢
      exact (hF.apply_fibreInv (hψ.mem_range_iff.2 ht3)).symm
    rw [hpush t ht2 _ h1]
    exact (hψ.chart_apply _).2.1
  have h2 : e (core (K u) (L u) k s).1 0 = pushedCoord χ μ ψ C A k (b, s) := heq.self_of_nhds
  refine ⟨hcore, ?_, ?_⟩
  · rw [← h2]
    exact ht.2.1
  · rw [← heq.deriv_eq]
    exact ht.2.2

/-- **No tangency on the strands off the inner disc, for small coefficients.**  Let the family
`(C, A)` move only over the unit disc of the wall chart and begin with cores transverse to the
wall, and let `χ` vanish off the disc of radius `11/8`.  For all small coefficients `a`, every
family `(K, L)` whose cores are the cores of `(C, A)` pushed by `tangencyDisp χ μ (β u • a, ·)`
has no tangency with the wall at the parameters whose point of `(C, A)` lies over the domain of
the chart, outside the open disc of radius `5/4`. -/
theorem IsWallChart.eventually_forall_not_isTangentAt_of_le_norm [T2Space S]
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (hloc : IsLocalTangleFamily e C A) (h0 : IsCoreTransverse o W (C 0) (A 0))
    {β : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hμ : ContDiff ℝ ∞ μ) (hβ : ContDiff ℝ ∞ β)
    (hχsupp : ∀ v : EuclideanSpace ℝ (Fin 2), 11 / 8 < ‖v‖ → χ v = 0) :
    ∀ᶠ a : (ℝ × ℝ × ℝ) × ℝ × ℝ in 𝓝 0,
      ∀ (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsTangleGermFamily I X K L →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ q,
          core (C u) (A u) k s = ψ q →
          core (K u) (L u) k s = ψ (q + tangencyDisp χ μ (β u • a, q))) →
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
          (core (C u) (A u) k s).1 ∈ e.source → 5 / 4 ≤ ‖e (core (C u) (A u) k s).1‖ →
          ¬IsTangentAt e K L u k s := by
  -- a ball of coefficients which is good for all the components
  have hall : ∀ᶠ a : (ℝ × ℝ × ℝ) × ℝ × ℝ in 𝓝 0, ∀ k : Fin n ⊕ Fin m, ∀ s ∈ Icc (0 : ℝ) 1,
      (core (C 0) (A 0) k s).1 ∈ e.source → 5 / 4 ≤ ‖e (core (C 0) (A 0) k s).1‖ →
      ¬(pushedCoord χ μ ψ C A k (a, s) = 0 ∧
        deriv (fun t => pushedCoord χ μ ψ C A k (a, t)) s = 0) :=
    eventually_all.2 fun k => hψ.eventually_forall_not_pushedCoord_tangent hG h0 hχ hμ hχsupp k
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hall
  -- the time profile is bounded on `[0, 1]`
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hβ.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hBpos : 0 < |B| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : (ℝ × ℝ × ℝ) × ℝ × ℝ) (div_pos hε hBpos)] with a ha
    K L hKL hpush u hu k s hs hsrc hnorm ht
  have hsmall : dist (β u • a) 0 < ε := by
    rw [dist_zero_right, norm_smul]
    rw [mem_ball_zero_iff] at ha
    have h1 : ‖β u‖ ≤ |B| := (hB u hu).trans (le_abs_self B)
    calc ‖β u‖ * ‖a‖ ≤ (|B| + 1) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (h1.trans (by linarith)) (norm_nonneg a)
      _ < (|B| + 1) * (ε / (|B| + 1)) := mul_lt_mul_of_pos_left ha hBpos
      _ = ε := by field_simp
  -- the parameter is brought to `[0, 1]`
  obtain ⟨s₁, hs₁, hsame⟩ := exists_mem_Icc_sameParam k hs
  have hs₁' : s₁ ∈ coreDom (n := n) (m := m) k := Icc_subset_coreDom k hs₁
  have hcs : core (C u) (A u) k s = core (C u) (A u) k s₁ := hsame.core_eq (hG.isTangleGerm hu)
  have ht₁ : IsTangentAt e K L u k s₁ := (hsame.isTangentAt_iff (hKL.isTangleGerm hu)).1 ht
  rw [hcs] at hsrc hnorm
  obtain ⟨hcore, hz, hd⟩ := hψ.pushedCoord_tangent_of_isTangentAt hG hloc hu (hpush u hu k) hs₁'
    hsrc (by linarith) ht₁
  rw [hcore] at hsrc hnorm
  exact hball hsmall k s₁ hs₁ hsrc hnorm ⟨hz, hd⟩

end Skein.KRel
