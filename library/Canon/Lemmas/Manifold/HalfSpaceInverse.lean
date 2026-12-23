/-
The inverse function theorem at a boundary point of a half-space, and its consequence for maps
between manifolds with boundary.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Sequences

/-!
# The inverse function theorem at a boundary point of a half-space

A map `φ` that is continuously differentiable within a closed half-space `{u | 0 ≤ ℓ u}` at a
point `u₀` of the boundary hyperplane, with invertible derivative there, need not map the
half-space onto a neighbourhood of `φ u₀` in a half-space of the target, even if it maps the
half-space into one: `(s, t) ↦ (s, t + s ^ 2)` maps the upper half-plane onto the region above
a parabola.  What remains true is that the image contains a one-sided cone at `φ u₀`: every
point `φ u₀ + t • v`, with `v` pointing into the target half-space and `t > 0` small, is the
image of a point of the open half-space near `u₀`.

The proof extends `φ` to the whole space by `u ↦ φ (P u) + A (u - P u)`, where `P` retracts the
space onto the half-space and `A` is the derivative at `u₀`; the extension is strictly
differentiable at `u₀`, so the inverse function theorem applies to it, and the derivative of
its local inverse carries `v` into the source half-space.

## Main results

* `Manifold.HalfSpace.exists_hasStrictFDerivAt_eqOn`: the extension.
* `Manifold.HalfSpace.eventually_exists_eq_add_smul`: the statement above.
* `Manifold.HalfSpace.eventually_mem_image_interior`: the same for a map between manifolds
  modelled on Euclidean half-spaces, at a boundary point sent to a boundary point.
* `Manifold.HalfSpace.exists_interior_ne_of_isBoundaryPoint`: a map of a Hausdorff manifold
  with boundary that sends two different boundary points, at which it is a local diffeomorphism
  to first order, to the same boundary point of the target, is not injective on the interior.
  So when two boundary arcs of a surface are glued to each other, the seam lies in the interior
  of the glued surface.
* `Manifold.HalfSpace.image_mem_nhds_of_isQuotientMap`: a quotient map onto a Hausdorff
  first-countable space maps an open set containing a fibre onto a neighbourhood of the point.
* `Manifold.HalfSpace.eventually_mem_closure_image_of_isBoundaryPoint`,
  `Manifold.HalfSpace.eventually_mem_image_of_isBoundaryPoint`: if such a map sends a boundary
  point `y` to an interior point, and the part of a neighbourhood of the image point beyond
  the image of the boundary is covered by a set `C`, then the boundary points near `y` go into
  the closure of the image of `C`, and into the image itself when `C` is compact and the target
  is Hausdorff.  For a gluing of two boundary arcs this says that the identification of the two
  arcs is continuous.
-/

open scoped Topology ContDiff Manifold
open Filter Set

namespace Manifold.HalfSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The retraction of a normed space onto the closed half-space `{u | 0 ≤ ℓ u}` along the vector
`e₀`: a point outside the half-space is moved to its boundary hyperplane along `e₀`. -/
noncomputable def retract (ℓ : E →L[ℝ] ℝ) (e₀ : E) (u : E) : E := u + max (-ℓ u) 0 • e₀

theorem retract_of_nonneg (ℓ : E →L[ℝ] ℝ) (e₀ : E) {u : E} (hu : 0 ≤ ℓ u) :
    retract ℓ e₀ u = u := by
  have h : max (-ℓ u) 0 = 0 := max_eq_right (by linarith)
  rw [retract, h, zero_smul, add_zero]

theorem apply_retract_nonneg (ℓ : E →L[ℝ] ℝ) {e₀ : E} (he₀ : ℓ e₀ = 1) (u : E) :
    0 ≤ ℓ (retract ℓ e₀ u) := by
  rw [retract, map_add, map_smul, he₀, smul_eq_mul, mul_one]
  linarith [le_max_left (-ℓ u) 0]

theorem norm_retract_sub_le (ℓ : E →L[ℝ] ℝ) (e₀ : E) (u v : E) :
    ‖retract ℓ e₀ u - retract ℓ e₀ v‖ ≤ (1 + ‖ℓ‖ * ‖e₀‖) * ‖u - v‖ := by
  have h1 : retract ℓ e₀ u - retract ℓ e₀ v =
      (u - v) + (max (-ℓ u) 0 - max (-ℓ v) 0) • e₀ := by
    simp only [retract, sub_smul]
    abel
  have h2 : |max (-ℓ u) 0 - max (-ℓ v) 0| ≤ ‖ℓ‖ * ‖u - v‖ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h3 : -ℓ u - -ℓ v = ℓ (v - u) := by rw [map_sub]; ring
    rw [h3, ← Real.norm_eq_abs, norm_sub_rev u v]
    exact ℓ.le_opNorm _
  rw [h1]
  calc ‖(u - v) + (max (-ℓ u) 0 - max (-ℓ v) 0) • e₀‖
      ≤ ‖u - v‖ + ‖(max (-ℓ u) 0 - max (-ℓ v) 0) • e₀‖ := norm_add_le _ _
    _ = ‖u - v‖ + |max (-ℓ u) 0 - max (-ℓ v) 0| * ‖e₀‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖u - v‖ + ‖ℓ‖ * ‖u - v‖ * ‖e₀‖ := by gcongr
    _ = (1 + ‖ℓ‖ * ‖e₀‖) * ‖u - v‖ := by ring

theorem continuous_retract (ℓ : E →L[ℝ] ℝ) (e₀ : E) : Continuous (retract ℓ e₀) := by
  unfold retract
  fun_prop

/-- A map that is continuously differentiable within a closed half-space at one of its points
agrees on the half-space with a map of the whole space that is strictly differentiable at the
point, with the same derivative `A`; outside the half-space the extension is affine along the
vector `e₀`, with linear part `A`. -/
theorem exists_hasStrictFDerivAt_eqOn (ℓ : E →L[ℝ] ℝ) {e₀ : E} (he₀ : ℓ e₀ = 1) {φ : E → F}
    {u₀ : E} (hu₀ : 0 ≤ ℓ u₀) (hφ : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} u₀) {A : E →L[ℝ] F}
    (hA : HasFDerivWithinAt φ A {u | 0 ≤ ℓ u} u₀) :
    ∃ ψ : E → F, HasStrictFDerivAt ψ A u₀ ∧ (∀ u, 0 ≤ ℓ u → ψ u = φ u) ∧
      ∀ u, ℓ u = 0 → ∀ τ : ℝ, 0 ≤ τ → ψ (u - τ • e₀) = φ u - τ • A e₀ := by
  set s : Set E := {u | 0 ≤ ℓ u} with hs
  have hconv : Convex ℝ s := convex_halfSpace_ge ℓ.toLinearMap.isLinear 0
  have hopen : IsOpen {u : E | 0 < ℓ u} := isOpen_lt continuous_const ℓ.continuous
  have hint : (interior s).Nonempty := by
    have hsub : {u : E | 0 < ℓ u} ⊆ s := fun u (hu : 0 < ℓ u) => hu.le
    refine ⟨u₀ + e₀, interior_maximal hsub hopen ?_⟩
    change 0 < ℓ (u₀ + e₀)
    rw [map_add, he₀]
    linarith
  have hud : UniqueDiffWithinAt ℝ s u₀ := uniqueDiffOn_convex hconv hint u₀ hu₀
  obtain ⟨u, hu, -, -, f', hf', hf'c⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0) (by simp)).1 (by simpa using hφ)
  rw [insert_eq_of_mem (show u₀ ∈ s from hu₀)] at hu
  have hf'A : f' u₀ = A := hud.eq (hf' u₀ (mem_of_mem_nhdsWithin hu₀ hu)) hA
  have hcont : ContinuousWithinAt f' s u₀ := hf'c.continuousWithinAt
  set P := retract ℓ e₀ with hP
  set K : ℝ := 1 + ‖ℓ‖ * ‖e₀‖ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨fun z => φ (P z) + A (z - P z), ?_, fun z hz => ?_, fun z hz τ hτ => ?_⟩
  · rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hε : 0 < c / K := div_pos hc hKpos
    have h1 : ∀ᶠ z in 𝓝[s] u₀, ‖f' z - A‖ ≤ c / K ∧ z ∈ u := by
      have h2 : ∀ᶠ z in 𝓝[s] u₀, f' z ∈ Metric.closedBall (f' u₀) (c / K) :=
        hcont.eventually (Metric.closedBall_mem_nhds (f' u₀) hε)
      filter_upwards [h2, hu] with z hz hzu
      rw [Metric.mem_closedBall, dist_eq_norm, hf'A] at hz
      exact ⟨hz, hzu⟩
    obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z ∈ Metric.ball u₀ δ ∩ s, ‖f' z - A‖ ≤ c / K ∧ z ∈ u := by
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
      exact ⟨δ, hδ, fun z hz => hsub hz⟩
    set s' : Set E := Metric.ball u₀ δ ∩ s with hs'
    have hs'conv : Convex ℝ s' := (convex_ball u₀ δ).inter hconv
    have hPu₀ : P u₀ = u₀ := retract_of_nonneg ℓ e₀ hu₀
    have hPs : ∀ᶠ z in 𝓝 u₀, P z ∈ s' := by
      have h3 : P ⁻¹' Metric.ball u₀ δ ∈ 𝓝 u₀ :=
        (continuous_retract ℓ e₀).continuousAt.preimage_mem_nhds
          (by rw [← hP, hPu₀]; exact Metric.ball_mem_nhds _ hδ)
      filter_upwards [h3] with z hz using ⟨hz, apply_retract_nonneg ℓ he₀ z⟩
    have hP2 : ∀ᶠ p : E × E in 𝓝 (u₀, u₀), P p.1 ∈ s' ∧ P p.2 ∈ s' := by
      rw [nhds_prod_eq]
      exact hPs.prod_mk hPs
    filter_upwards [hP2] with p hp
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := φ) (f' := f')
      (φ := A) (s := s') (C := c / K)
      (fun z hz => (hf' z (hball z hz).2).mono inter_subset_right)
      (fun z hz => (hball z hz).1) hs'conv hp.2 hp.1
    have halg : φ (P p.1) + A (p.1 - P p.1) - (φ (P p.2) + A (p.2 - P p.2)) - A (p.1 - p.2) =
        φ (P p.1) - φ (P p.2) - A (P p.1 - P p.2) := by
      simp only [map_sub]
      abel
    rw [halg]
    calc ‖φ (P p.1) - φ (P p.2) - A (P p.1 - P p.2)‖ ≤ c / K * ‖P p.1 - P p.2‖ := hmv
      _ ≤ c / K * (K * ‖p.1 - p.2‖) := by
          gcongr
          exact norm_retract_sub_le ℓ e₀ p.1 p.2
      _ = c * ‖p.1 - p.2‖ := by
          field_simp
  · change φ (P z) + A (z - P z) = φ z
    rw [hP, retract_of_nonneg ℓ e₀ hz, sub_self, map_zero, add_zero]
  · change φ (P (z - τ • e₀)) + A (z - τ • e₀ - P (z - τ • e₀)) = φ z - τ • A e₀
    have hPz : P (z - τ • e₀) = z := by
      have h1 : max (-ℓ (z - τ • e₀)) 0 = τ := by
        rw [map_sub, map_smul, hz, he₀, smul_eq_mul, mul_one, zero_sub, neg_neg]
        exact max_eq_left hτ
      rw [hP, retract, h1, sub_add_cancel]
    rw [hPz, sub_sub_cancel_left, map_neg, map_smul, ← sub_eq_add_neg]

/-- **Inverse function theorem at a boundary point of a half-space.**  Let `φ` be continuously
differentiable within the closed half-space `{u | 0 ≤ ℓ u}` at a point `u₀` of its boundary
hyperplane, with invertible derivative `A` there, and let `φ` map the half-space, near `u₀`, into
a closed half-space `{q | 0 ≤ ℓ' q}` of the target, and `u₀` to the boundary hyperplane of
that half-space.  Then the points `φ u₀ + t • v`, for `v` pointing into the target half-space and
small `t > 0`, are values of `φ` at points of the open half-space `{u | 0 < ℓ u}` as near to
`u₀` as we please. -/
theorem eventually_exists_eq_add_smul [CompleteSpace E] (ℓ : E →L[ℝ] ℝ) (ℓ' : F →L[ℝ] ℝ)
    {e₀ : E} (he₀ : ℓ e₀ = 1) {φ : E → F} {u₀ : E} (hu₀ : ℓ u₀ = 0)
    (hφ : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} u₀) (A : E ≃L[ℝ] F)
    (hA : HasFDerivWithinAt φ (A : E →L[ℝ] F) {u | 0 ≤ ℓ u} u₀)
    (hmaps : ∀ᶠ u in 𝓝[{u | 0 ≤ ℓ u}] u₀, 0 ≤ ℓ' (φ u)) (hq₀ : ℓ' (φ u₀) = 0)
    {v : F} (hv : 0 < ℓ' v) {N : Set E} (hN : N ∈ 𝓝 u₀) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ N, 0 < ℓ u ∧ φ u = φ u₀ + t • v := by
  set s : Set E := {u | 0 ≤ ℓ u} with hs
  obtain ⟨ψ, hψ, hψφ, -⟩ := exists_hasStrictFDerivAt_eqOn ℓ he₀ hu₀.ge hφ hA
  have hψu₀ : ψ u₀ = φ u₀ := hψφ u₀ hu₀.ge
  -- the derivative carries the vectors pointing into the source half-space to such vectors
  have hpos : 0 < ℓ (A.symm v) := by
    by_contra hcon
    rw [not_lt] at hcon
    set w : E := -A.symm v with hw
    have hℓw : 0 ≤ ℓ w := by
      rw [hw, map_neg]
      linarith
    have hAw : A w = -v := by
      rw [hw, map_neg, A.apply_symm_apply]
    have hline : ∀ t : ℝ, 0 ≤ t → u₀ + t • w ∈ s := by
      intro t ht
      change 0 ≤ ℓ (u₀ + t • w)
      rw [map_add, map_smul, hu₀, zero_add, smul_eq_mul]
      exact mul_nonneg ht hℓw
    have h1 : HasDerivAt (fun t : ℝ => u₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u₀
    have h2 : HasFDerivAt ψ (A : E →L[ℝ] F) (u₀ + (0 : ℝ) • w) := by
      simpa using hψ.hasFDerivAt
    have h3 : HasDerivAt (ψ ∘ fun t : ℝ => u₀ + t • w) (A w) 0 :=
      h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : HasDerivAt (ℓ' ∘ ψ ∘ fun t : ℝ => u₀ + t • w) (ℓ' (A w)) 0 :=
      ℓ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    have hlim := h4.tendsto_slope_zero_right
    have hto : Tendsto (fun t : ℝ => u₀ + t • w) (𝓝[>] 0) (𝓝[s] u₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => u₀ + t • w := by fun_prop
        have h := hc.continuousAt (x := (0 : ℝ))
        simp only [ContinuousAt, zero_smul, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using hline t (le_of_lt ht)
    have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 ≤ t⁻¹ • (ℓ' (ψ (u₀ + (0 + t) • w)) - ℓ' (ψ (u₀ + (0 : ℝ) • w))) := by
      filter_upwards [hto.eventually hmaps, self_mem_nhdsWithin] with t ht htpos
      rw [zero_add, zero_smul, add_zero, hψu₀, hq₀, sub_zero, smul_eq_mul,
        hψφ _ (hline t (le_of_lt htpos))]
      exact mul_nonneg (inv_nonneg.2 (le_of_lt htpos)) ht
    have h5 : 0 ≤ ℓ' (A w) := ge_of_tendsto hlim hnonneg
    rw [hAw, map_neg] at h5
    linarith
  set g := hψ.localInverse ψ A u₀ with hg
  have hgd : HasStrictFDerivAt g (A.symm : F →L[ℝ] E) (ψ u₀) := hψ.to_localInverse
  have hgu₀ : g (ψ u₀) = u₀ := hψ.localInverse_apply_image
  have hright : ∀ᶠ q in 𝓝 (ψ u₀), ψ (g q) = q := hψ.eventually_right_inverse
  have hpath : HasDerivAt (fun t : ℝ => ψ u₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ψ u₀)
  have hcomp : HasDerivAt (ℓ ∘ g ∘ fun t : ℝ => ψ u₀ + t • v) (ℓ (A.symm v)) 0 := by
    have h1 : HasFDerivAt g (A.symm : F →L[ℝ] E) (ψ u₀ + (0 : ℝ) • v) := by
      simpa using hgd.hasFDerivAt
    have h2 : HasDerivAt (g ∘ fun t : ℝ => ψ u₀ + t • v) (A.symm v) 0 :=
      h1.comp_hasDerivAt (0 : ℝ) hpath
    exact ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have hpos' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ℓ (g (ψ u₀ + t • v)) := by
    have hlim := hcomp.tendsto_slope_zero_right
    filter_upwards [hlim.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht htpos
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, hgu₀, hu₀, sub_zero,
      smul_eq_mul] at ht
    exact (pos_iff_pos_of_mul_pos ht).1 (inv_pos.2 htpos)
  have hcontpath : Tendsto (fun t : ℝ => ψ u₀ + t • v) (𝓝[>] 0) (𝓝 (ψ u₀)) := by
    have hc : Continuous fun t : ℝ => ψ u₀ + t • v := by fun_prop
    have h := hc.continuousAt (x := (0 : ℝ))
    simp only [ContinuousAt, zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ (g (ψ u₀ + t • v)) = ψ u₀ + t • v :=
    hcontpath.eventually hright
  have hNt : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (ψ u₀ + t • v) ∈ N := by
    have hgc : ContinuousAt g (ψ u₀) := hgd.hasFDerivAt.continuousAt
    have h : Tendsto (fun t : ℝ => g (ψ u₀ + t • v)) (𝓝[>] 0) (𝓝 u₀) := by
      have h' := hgc.tendsto.comp hcontpath
      rwa [hgu₀] at h'
    exact h.eventually hN
  filter_upwards [hpos', hr, hNt] with t h1 h2 h3
  refine ⟨g (ψ u₀ + t • v), h3, h1, ?_⟩
  rw [← hψφ _ h1.le, h2, hψu₀]

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A quotient map onto a Hausdorff first-countable space carries every open set that contains
the fibre of a point onto a neighbourhood of that point. -/
theorem image_mem_nhds_of_isQuotientMap [T2Space Y] [FirstCountableTopology Y] {f : X → Y}
    (hf : Topology.IsQuotientMap f) {p : Y} {U : Set X} (hU : IsOpen U)
    (hfib : f ⁻¹' {p} ⊆ U) : f '' U ∈ 𝓝 p := by
  by_contra hnot
  have hp : p ∈ f '' U := by
    obtain ⟨x, rfl⟩ := hf.surjective p
    exact ⟨x, hfib rfl, rfl⟩
  have hcl : p ∈ closure (f '' U)ᶜ := by
    rw [mem_closure_iff_nhds]
    intro t ht
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hnot (Filter.mem_of_superset ht fun s hs => ?_)
    by_contra hs'
    have : s ∈ t ∩ (f '' U)ᶜ := ⟨hs, hs'⟩
    rw [hemp] at this
    exact this
  obtain ⟨q, hq, hqp⟩ := mem_closure_iff_seq_limit.1 hcl
  have hcomp : IsCompact (insert p (range q)) := hqp.isCompact_insert_range
  have hQ : ¬ IsClosed (range q) := by
    intro hclosed
    have h1 : p ∈ range q :=
      hclosed.mem_of_tendsto hqp (Eventually.of_forall fun k => mem_range_self k)
    obtain ⟨k, rfl⟩ := h1
    exact hq k hp
  rw [← hf.isClosed_preimage] at hQ
  have hsub : f ⁻¹' range q ⊆ Uᶜ := by
    rintro z ⟨k, hk⟩ hz
    exact hq k ⟨z, hz, hk.symm⟩
  refine hQ (isClosed_of_closure_subset fun z hz => ?_)
  have hz1 : f z ∈ closure (f '' (f ⁻¹' range q)) :=
    hf.continuous.continuousAt.continuousWithinAt.mem_closure_image hz
  have hz2 : f z ∈ insert p (range q) :=
    closure_minimal ((image_preimage_subset f _).trans (subset_insert _ _)) hcomp.isClosed hz1
  rcases hz2 with h | h
  · exact absurd (hfib h) (closure_minimal hsub hU.isClosed_compl hz)
  · exact h

/-- A space charted over a first-countable space is first-countable. -/
theorem firstCountableTopology_of_chartedSpace (H : Type*) [TopologicalSpace H]
    [FirstCountableTopology H] (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    FirstCountableTopology M :=
  ⟨fun x => by
    rw [(chartAt H x).nhds_eq_comap_inf_principal (mem_chart_source H x)]
    infer_instance⟩

end Topology

/-- The Euclidean half-space is locally compact. -/
theorem locallyCompactSpace_euclideanHalfSpace (n : ℕ) [NeZero n] :
    LocallyCompactSpace (EuclideanHalfSpace n) :=
  (isClosed_le continuous_const
    (EuclideanSpace.proj (0 : Fin n)).continuous).isClosedEmbedding_subtypeVal.locallyCompactSpace

section Manifold

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] {k : WithTop ℕ∞} [IsManifold (𝓡∂ n) k M]

/-- Let `f` be a map between manifolds with boundary of the same dimension that is continuously
differentiable at a boundary point `x`, with bijective differential there, and let `f x` be a
boundary point.  Then the points on the inward normal segment at `f x`, read in the chart at
`f x`, are images of interior points as near to `x` as we please. -/
theorem eventually_mem_image_interior (hk : k ≠ 0) {f : M → N} {x : M}
    (hf : ContMDiffAt (𝓡∂ n) (𝓡∂ n) 1 f x)
    (hbij : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x))
    (hx : (𝓡∂ n).IsBoundaryPoint x) (hfx : (𝓡∂ n).IsBoundaryPoint (f x)) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (extChartAt (𝓡∂ n) (f x)).symm
      (extChartAt (𝓡∂ n) (f x) (f x) + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) ∈
        f '' (U ∩ (𝓡∂ n).interior M) := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ) with he₀
  have hℓe₀ : ℓ e₀ = 1 := by simp [hℓ, he₀]
  have hrange : Set.range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  have hfront : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ frontier (Set.range (𝓡∂ n)) → ℓ u = 0 := by
    intro u hu
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hu
    exact hu.symm
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    writtenInExtChartAt (𝓡∂ n) (𝓡∂ n) x f with hφ
  set u₀ : EuclideanSpace ℝ (Fin n) := extChartAt (𝓡∂ n) x x with hu₀
  have hφu₀ : φ u₀ = extChartAt (𝓡∂ n) (f x) (f x) := by
    simp only [hφ, hu₀, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hd : HasFDerivWithinAt φ (mfderiv (𝓡∂ n) (𝓡∂ n) f x) {u | 0 ≤ ℓ u} u₀ := by
    rw [← hrange]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hc : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} u₀ := by
    rw [← hrange]
    exact (contMDiffAt_iff.1 hf).2
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        mfderiv (𝓡∂ n) (𝓡∂ n) f x :=
    ⟨ContinuousLinearEquiv.ofBijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  rw [← hA] at hd
  have hmaps : ∀ᶠ u in 𝓝[{u | 0 ≤ ℓ u}] u₀, 0 ≤ ℓ (φ u) := by
    refine Filter.Eventually.of_forall fun u => ?_
    have h : φ u ∈ Set.range (𝓡∂ n) := Set.mem_range_self _
    rw [hrange] at h
    exact h
  have hq₀ : ℓ (φ u₀) = 0 := by
    rw [hφu₀]
    exact hfront _ ((𝓡∂ n).isBoundaryPoint_iff.1 hfx)
  have hu₀0 : ℓ u₀ = 0 := hfront _ ((𝓡∂ n).isBoundaryPoint_iff.1 hx)
  -- a neighbourhood of `u₀` whose points in the open half-space are good
  have hN : (extChartAt (𝓡∂ n) x).symm ⁻¹'
      (U ∩ (chartAt (EuclideanHalfSpace n) x).source ∩
        f ⁻¹' (extChartAt (𝓡∂ n) (f x)).source) ∩
      (𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∈ 𝓝 u₀ := by
    refine Filter.inter_mem ?_ ?_
    · refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      refine Filter.inter_mem (Filter.inter_mem hU
        ((chartAt (EuclideanHalfSpace n) x).open_source.mem_nhds (mem_chart_source _ x))) ?_
      exact hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
    · refine ((chartAt (EuclideanHalfSpace n) x).open_target.preimage
        (𝓡∂ n).continuous_symm).mem_nhds ?_
      have h := mem_extChartAt_target (I := 𝓡∂ n) x
      rw [extChartAt_target] at h
      exact h.1
  have hv : 0 < ℓ e₀ := by
    rw [hℓe₀]
    exact one_pos
  filter_upwards [eventually_exists_eq_add_smul ℓ ℓ hℓe₀ hu₀0 hc A hd hmaps hq₀ hv hN]
    with t ht
  obtain ⟨u, ⟨⟨⟨huU, husrc⟩, hufs⟩, hutgt⟩, hupos, hueq⟩ := ht
  have hur : u ∈ Set.range (𝓡∂ n) := by
    rw [hrange]
    exact hupos.le
  have hut : u ∈ (extChartAt (𝓡∂ n) x).target := by
    rw [extChartAt_target]
    exact ⟨hutgt, hur⟩
  set z : M := (extChartAt (𝓡∂ n) x).symm u with hz
  have hzu : extChartAt (𝓡∂ n) x z = u := (extChartAt (𝓡∂ n) x).right_inv hut
  refine ⟨z, ⟨huU, ?_⟩, ?_⟩
  · refine ((𝓡∂ n).isInteriorPoint_iff_of_mem_atlas hk
      (chart_mem_atlas (EuclideanHalfSpace n) x) husrc).2 ?_
    have hopen : IsOpen ((𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∩
        interior (Set.range (𝓡∂ n))) :=
      ((chartAt (EuclideanHalfSpace n) x).open_target.preimage
        (𝓡∂ n).continuous_symm).inter isOpen_interior
    refine mem_interior.2 ⟨_, ?_, hopen, ?_⟩
    · rw [OpenPartialHomeomorph.extend_target]
      exact Set.inter_subset_inter_right _ interior_subset
    · change extChartAt (𝓡∂ n) x z ∈ _
      rw [hzu]
      refine ⟨hutgt, ?_⟩
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hupos
  · have h1 : φ u = extChartAt (𝓡∂ n) (f x) (f z) := rfl
    rw [← hφu₀, ← hueq, h1]
    exact ((extChartAt (𝓡∂ n) (f x)).left_inv hufs).symm

/-- A map between manifolds with boundary of the same dimension, the first one Hausdorff, which
is continuously differentiable with bijective differential at two different boundary points with
the same image, a boundary point, is not injective on the interior. -/
theorem exists_interior_ne_of_isBoundaryPoint [T2Space M] (hk : k ≠ 0) {f : M → N} {x y : M}
    (hxy : x ≠ y) (hfxy : f x = f y) (hfx : ContMDiffAt (𝓡∂ n) (𝓡∂ n) 1 f x)
    (hfy : ContMDiffAt (𝓡∂ n) (𝓡∂ n) 1 f y)
    (hbx : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x))
    (hby : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f y))
    (hx : (𝓡∂ n).IsBoundaryPoint x) (hy : (𝓡∂ n).IsBoundaryPoint y)
    (hp : (𝓡∂ n).IsBoundaryPoint (f x)) :
    ∃ x' ∈ (𝓡∂ n).interior M, ∃ y' ∈ (𝓡∂ n).interior M, x' ≠ y' ∧ f x' = f y' := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  have h1 := eventually_mem_image_interior hk hfx hbx hx hp (hU.mem_nhds hxU)
  have h2 := eventually_mem_image_interior hk hfy hby hy (hfxy ▸ hp) (hV.mem_nhds hyV)
  rw [← hfxy] at h2
  obtain ⟨t, ⟨x', ⟨hx'U, hx'⟩, hx't⟩, ⟨y', ⟨hy'V, hy'⟩, hy't⟩⟩ := (h1.and h2).exists
  refine ⟨x', hx', y', hy', ?_, hx't.trans hy't.symm⟩
  rintro rfl
  exact Set.disjoint_left.1 hUV hx'U hy'V

/-- Let `f` be a continuous map between manifolds with boundary of the same dimension which is
continuously differentiable with bijective differential at a point `y` that it sends to an
interior point, and let `C` be a set such that `f` maps the union of `C` and any neighbourhood
of `y` onto a neighbourhood of `f y`.  Then `f` maps the boundary points near `y` into the
closure of the image of `C`: near `f y`, what lies beyond the image of the boundary is covered
by `C`.  The target need not be Hausdorff. -/
theorem eventually_mem_closure_image_of_isBoundaryPoint (hk : k ≠ 0) {f : M → N}
    (hfc : Continuous f) {y : M} (hf : ContMDiffAt (𝓡∂ n) (𝓡∂ n) 1 f y)
    (hbij : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f y))
    (hp : (𝓡∂ n).IsInteriorPoint (f y)) {C : Set M}
    (hN : ∀ V ∈ 𝓝 y, f '' (C ∪ V) ∈ 𝓝 (f y)) :
    ∀ᶠ y' in 𝓝 y, (𝓡∂ n).IsBoundaryPoint y' → f y' ∈ closure (f '' C) := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ) with he₀
  have hℓe₀ : ℓ e₀ = 1 := by simp [hℓ, he₀]
  have hrange : Set.range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  have hnonneg : ∀ z : M, 0 ≤ ℓ (extChartAt (𝓡∂ n) y z) := by
    intro z
    have h : extChartAt (𝓡∂ n) y z ∈ Set.range (𝓡∂ n) := Set.mem_range_self _
    rw [hrange] at h
    exact h
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    writtenInExtChartAt (𝓡∂ n) (𝓡∂ n) y f with hφ
  set u₀ : EuclideanSpace ℝ (Fin n) := extChartAt (𝓡∂ n) y y with hu₀
  set q₀ : EuclideanSpace ℝ (Fin n) := extChartAt (𝓡∂ n) (f y) (f y) with hq₀
  have hφapp : ∀ z ∈ (chartAt (EuclideanHalfSpace n) y).source,
      φ (extChartAt (𝓡∂ n) y z) = extChartAt (𝓡∂ n) (f y) (f z) := by
    intro z hz
    simp only [hφ, writtenInExtChartAt, Function.comp_apply]
    rw [(extChartAt (𝓡∂ n) y).left_inv (by rwa [extChartAt_source])]
  have hφu₀ : φ u₀ = q₀ := hφapp y (mem_chart_source _ y)
  have hd : HasFDerivWithinAt φ (mfderiv (𝓡∂ n) (𝓡∂ n) f y) {u | 0 ≤ ℓ u} u₀ := by
    rw [← hrange]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hc : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} u₀ := by
    rw [← hrange]
    exact (contMDiffAt_iff.1 hf).2
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        mfderiv (𝓡∂ n) (𝓡∂ n) f y :=
    ⟨ContinuousLinearEquiv.ofBijective (mfderiv (𝓡∂ n) (𝓡∂ n) f y)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  rw [← hA] at hd
  obtain ⟨ψ, hψ, hψφ, hψlow⟩ := exists_hasStrictFDerivAt_eqOn ℓ hℓe₀ (hnonneg y) hc hd
  have hψu₀ : ψ u₀ = q₀ := by rw [hψφ u₀ (hnonneg y), hφu₀]
  -- `ψ` is injective near `u₀`
  obtain ⟨O₁, hO₁, hO₁open, hu₀O₁⟩ := eventually_nhds_iff.1 hψ.eventually_left_inverse
  -- a neighbourhood of `y`
  set V : Set M := (chartAt (EuclideanHalfSpace n) y).source ∩
    f ⁻¹' (extChartAt (𝓡∂ n) (f y)).source ∩ extChartAt (𝓡∂ n) y ⁻¹' O₁ with hV
  have hsrc : (chartAt (EuclideanHalfSpace n) y).source ∈ 𝓝 y :=
    (chartAt (EuclideanHalfSpace n) y).open_source.mem_nhds (mem_chart_source _ y)
  have hfsrc : f ⁻¹' (extChartAt (𝓡∂ n) (f y)).source ∈ 𝓝 y :=
    hfc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f y))
  have hVy : V ∈ 𝓝 y :=
    inter_mem (inter_mem hsrc hfsrc)
      ((continuousAt_extChartAt y).preimage_mem_nhds (hO₁open.mem_nhds hu₀O₁))
  -- in the chart at `f y`, the image of `C ∪ V` is a neighbourhood of `q₀`
  set G : Set (EuclideanSpace ℝ (Fin n)) := extChartAt (𝓡∂ n) (f y) ''
    (f '' (C ∪ V) ∩ (extChartAt (𝓡∂ n) (f y)).source) with hG
  have hGq₀ : G ∈ 𝓝 q₀ := by
    have h1 : f '' (C ∪ V) ∩ (extChartAt (𝓡∂ n) (f y)).source ∈ 𝓝 (f y) :=
      inter_mem (hN V hVy) (extChartAt_source_mem_nhds (f y))
    have h2 := image_mem_map (m := extChartAt (𝓡∂ n) (f y)) h1
    rw [map_extChartAt_nhds, nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hp)] at h2
    exact h2
  have hψc : ContinuousAt ψ u₀ := hψ.hasFDerivAt.continuousAt
  have hψG : ψ ⁻¹' G ∈ 𝓝 u₀ := hψc.preimage_mem_nhds (by rw [hψu₀]; exact hGq₀)
  obtain ⟨O, hO, hOopen, hu₀O⟩ := mem_nhds_iff.1 (inter_mem (hO₁open.mem_nhds hu₀O₁) hψG)
  -- beyond the boundary hyperplane, `ψ` takes its values in the image of `C`
  have hlow : ∀ u ∈ O, ℓ u < 0 → ∃ s ∈ f '' C,
      s ∈ (extChartAt (𝓡∂ n) (f y)).source ∧ extChartAt (𝓡∂ n) (f y) s = ψ u := by
    intro u hu hneg
    obtain ⟨s, ⟨⟨z, hz, rfl⟩, hs⟩, hsu⟩ := (hO hu).2
    rcases hz with hz | hz
    · exact ⟨f z, mem_image_of_mem f hz, hs, hsu⟩
    · exfalso
      obtain ⟨⟨hz1, -⟩, hz3⟩ := hz
      have h1 : ψ (extChartAt (𝓡∂ n) y z) = extChartAt (𝓡∂ n) (f y) (f z) := by
        rw [hψφ _ (hnonneg z), hφapp z hz1]
      have h2 : u = extChartAt (𝓡∂ n) y z := by
        rw [← hO₁ u (hO hu).1, ← hO₁ _ hz3, h1, hsu]
      rw [h2] at hneg
      exact absurd (hnonneg z) (not_le.2 hneg)
  filter_upwards [hsrc, hfsrc,
    (continuousAt_extChartAt y).preimage_mem_nhds (hOopen.mem_nhds hu₀O)] with y' hy'1 hy'2 hy'3
    hbd
  set u' : EuclideanSpace ℝ (Fin n) := extChartAt (𝓡∂ n) y y' with hu'
  -- a boundary point has vanishing first coordinate in the chart at `y`
  have hℓu' : ℓ u' = 0 := by
    have h1 := ((𝓡∂ n).isBoundaryPoint_iff_of_mem_atlas hk
      (chart_mem_atlas (EuclideanHalfSpace n) y) hy'1).1 hbd
    by_contra hne
    have hpos : 0 < ℓ u' := lt_of_le_of_ne (hnonneg y') (Ne.symm hne)
    have hopen : IsOpen ((𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) y).target ∩
        interior (Set.range (𝓡∂ n))) :=
      ((chartAt (EuclideanHalfSpace n) y).open_target.preimage
        (𝓡∂ n).continuous_symm).inter isOpen_interior
    refine h1.2 (mem_interior.2 ⟨_, ?_, hopen, ?_⟩)
    · rw [OpenPartialHomeomorph.extend_target]
      exact Set.inter_subset_inter_right _ interior_subset
    · have hu't : u' ∈ (extChartAt (𝓡∂ n) y).target :=
        (extChartAt (𝓡∂ n) y).map_source (by rwa [extChartAt_source])
      rw [extChartAt_target] at hu't
      refine ⟨hu't.1, ?_⟩
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hpos
  have hφu' : φ u' = extChartAt (𝓡∂ n) (f y) (f y') := hφapp y' hy'1
  have hten : Tendsto (fun τ : ℝ => (extChartAt (𝓡∂ n) (f y)).symm (φ u' - τ • A e₀))
      (𝓝[>] 0) (𝓝 (f y')) := by
    have h1 : ContinuousAt (extChartAt (𝓡∂ n) (f y)).symm (φ u') := by
      rw [hφu']
      exact continuousAt_extChartAt_symm' hy'2
    have h2 : Tendsto (fun τ : ℝ => φ u' - τ • A e₀) (𝓝[>] 0) (𝓝 (φ u')) := by
      have hcont : Continuous fun τ : ℝ => φ u' - τ • A e₀ := by fun_prop
      have h := hcont.continuousAt (x := (0 : ℝ))
      simp only [ContinuousAt, zero_smul, sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h4 : (extChartAt (𝓡∂ n) (f y)).symm (φ u') = f y' := by
      rw [hφu']
      exact (extChartAt (𝓡∂ n) (f y)).left_inv hy'2
    have h3 := h1.tendsto.comp h2
    rw [h4] at h3
    exact h3
  have hmem : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (extChartAt (𝓡∂ n) (f y)).symm (φ u' - τ • A e₀) ∈ f '' C := by
    have hO' : ∀ᶠ τ in 𝓝[>] (0 : ℝ), u' - τ • e₀ ∈ O := by
      have hcont : Continuous fun τ : ℝ => u' - τ • e₀ := by fun_prop
      have h := (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by rw [zero_smul, sub_zero]; exact hOopen.mem_nhds hy'3)
      exact nhdsWithin_le_nhds h
    filter_upwards [hO', self_mem_nhdsWithin] with τ hτO hτpos
    have hneg : ℓ (u' - τ • e₀) < 0 := by
      rw [map_sub, map_smul, hℓu', hℓe₀, smul_eq_mul, mul_one, zero_sub]
      exact neg_lt_zero.2 hτpos
    obtain ⟨s, hsC, hss, hse⟩ := hlow _ hτO hneg
    have hcoe : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) e₀ = A e₀ := rfl
    rw [hψlow u' hℓu' τ (le_of_lt hτpos), hcoe] at hse
    rw [← hse, (extChartAt (𝓡∂ n) (f y)).left_inv hss]
    exact hsC
  exact mem_closure_of_tendsto hten hmem

/-- Let `f` be a continuous map between manifolds with boundary of the same dimension, the
target Hausdorff, which is continuously differentiable with bijective differential at a point `y`
that it sends to an interior point, and let `C` be a compact set such that `f` maps the union of
`C` and any neighbourhood of `y` onto a neighbourhood of `f y`.  Then `f` maps the boundary
points near `y` into the image of `C`: near `f y`, what lies beyond the image of the boundary is
covered by `C`. -/
theorem eventually_mem_image_of_isBoundaryPoint [T2Space N] (hk : k ≠ 0) {f : M → N}
    (hfc : Continuous f) {y : M} (hf : ContMDiffAt (𝓡∂ n) (𝓡∂ n) 1 f y)
    (hbij : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f y))
    (hp : (𝓡∂ n).IsInteriorPoint (f y)) {C : Set M} (hC : IsCompact C)
    (hN : ∀ V ∈ 𝓝 y, f '' (C ∪ V) ∈ 𝓝 (f y)) :
    ∀ᶠ y' in 𝓝 y, (𝓡∂ n).IsBoundaryPoint y' → f y' ∈ f '' C := by
  filter_upwards [eventually_mem_closure_image_of_isBoundaryPoint hk hfc hf hbij hp hN]
    with y' h hb
  exact (hC.image hfc).isClosed.closure_subset (h hb)

end Manifold

end Manifold.HalfSpace
