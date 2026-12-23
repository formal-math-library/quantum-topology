/-
A closed path that runs near each parameter along a smooth arc of a surface can be made smooth.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.SurfaceDiagram.LocalModels

/-!
# Smooth parametrisations of immersed closed curves

A continuous closed path on a surface which near each of its parameters runs injectively along a
smooth arc need not be smooth, but a change of parameter makes it a smooth immersion.  The path may
cross itself: the arcs at different parameters have nothing to do with each other.

Along a smooth arc the path has a coordinate, and the change between two coordinates of the same
stretch of the path is smooth; `Real.exists_periodic_reparam` makes them smooth in one parameter.

## Main definitions and results

* `Skein.SurfaceDiagram.IsCoordinateAt`: a smooth coordinate along a path.
* `Skein.SurfaceDiagram.exists_window`: a path along a smooth arc has an increasing coordinate.
* `Skein.SurfaceDiagram.exists_smooth_periodic_parametrisation`: the change of parameter.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {K : Set F}
  {g : ℝ → F} {r r' : ℝ → ℝ} {s : ℝ}

/-- Near the parameter `s` the function `r` is a smooth coordinate on the curve `g`: the point of
the curve depends smoothly on the coordinate, and the coordinate depends smoothly on the point. -/
def IsCoordinateAt (g : ℝ → F) (r : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ (c : ℝ → F) (φ : F → ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (r s) ∧
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ (g s) ∧ ∀ᶠ u in 𝓝 s, g u = c (r u) ∧ r u = φ (g u)

namespace IsCoordinateAt

/-- A coordinate depends only on the path and the function near the parameter. -/
theorem congr {g' : ℝ → F} (h : IsCoordinateAt g r s) (hg : g =ᶠ[𝓝 s] g')
    (hr : r =ᶠ[𝓝 s] r') : IsCoordinateAt g' r' s := by
  obtain ⟨c, φ, hc, hφ, he⟩ := h
  refine ⟨c, φ, hr.self_of_nhds ▸ hc, hg.self_of_nhds ▸ hφ, ?_⟩
  filter_upwards [he, hg, hr] with u hu hgu hru
  rwa [← hgu, ← hru]

/-- The negative of a coordinate is a coordinate. -/
theorem neg (h : IsCoordinateAt g r s) : IsCoordinateAt g (fun u => -r u) s := by
  obtain ⟨c, φ, hc, hφ, he⟩ := h
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => -x := contDiff_neg.contMDiff
  exact ⟨fun x => c (-x), fun q => -φ q, ContMDiffAt.comp (-r s) (by rwa [neg_neg]) h1.contMDiffAt,
    h1.contMDiffAt.comp (g s) hφ, he.mono fun u hu => ⟨by simpa using hu.1, congrArg _ hu.2⟩⟩

/-- The coordinate of the curve in another parameter. -/
theorem comp (h : IsCoordinateAt g r s) {σ : ℝ → ℝ} {x : ℝ} (hσ : ContinuousAt σ x)
    (hx : σ x = s) : IsCoordinateAt (fun u => g (σ u)) (fun u => r (σ u)) x := by
  subst hx
  obtain ⟨c, φ, hc, hφ, he⟩ := h
  exact ⟨c, φ, hc, hφ, hσ.eventually he⟩

/-- The change between two coordinates is smooth. -/
theorem exists_transition (h : IsCoordinateAt g r s) (h' : IsCoordinateAt g r' s) :
    ∃ f : ℝ → ℝ, ContDiffAt ℝ ∞ f (r s) ∧ ∀ᶠ u in 𝓝 s, r' u = f (r u) := by
  obtain ⟨c, φ, hc, -, he⟩ := h
  obtain ⟨c', φ', -, hφ', he'⟩ := h'
  refine ⟨φ' ∘ c, ?_, ?_⟩
  · rw [he.self_of_nhds.1] at hφ'
    exact (hφ'.comp (r s) hc).contDiffAt
  · filter_upwards [he, he'] with u hu hu'
    rw [hu'.2, hu.1]
    rfl

/-- A curve with a coordinate that is smooth in the parameter, with derivative different from
zero, is smooth, with velocity different from zero. -/
theorem contMDiffAt (h : IsCoordinateAt g r s) (hr : ContDiffAt ℝ ∞ r s) (hd : deriv r s ≠ 0)
    {D : Set ℝ} (hD : UniqueDiffWithinAt ℝ D s) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g s ∧ mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g D s ≠ 0 := by
  obtain ⟨c, φ, hc, hφ, he⟩ := h
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g s :=
    (hc.comp s hr.contMDiffAt).congr_of_eventuallyEq (he.mono fun u hu => hu.1)
  refine ⟨h1, Manifold.mfderivWithin_ne_zero_of_comp (hφ.mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp)).mdifferentiableWithinAt hD ?_ hd⟩
  exact ((hr.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq
    (he.mono fun u hu => hu.2.symm)).hasDerivWithinAt

end IsCoordinateAt

/-- The coordinate given by a chart of the plane. -/
theorem isCoordinateAt_of_chart {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) (hK : ∀ q ∈ e.source, (q ∈ K ↔ e q 1 = 0))
    (hg : ContinuousAt g s) (hs : g s ∈ e.source) (hgK : ∀ᶠ u in 𝓝 s, g u ∈ K) :
    IsCoordinateAt g (fun u => e (g u) 0) s := by
  have hax : ∀ q ∈ e.source, q ∈ K → (!₂[e q 0, 0] : EuclideanSpace ℝ (Fin 2)) = e q :=
    fun q hq hqK => by
      ext i
      fin_cases i
      exacts [rfl, ((hK q hq).1 hqK).symm]
  have h1 : ContDiff ℝ ∞ fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [contDiff_id, contDiff_const]
  refine ⟨fun x => e.symm !₂[x, 0], fun q => e q 0, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp (e (g s) 0) ?_ h1.contMDiff.contMDiffAt
    rw [hax _ hs hgK.self_of_nhds]
    exact he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hs))
  · exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff
      |>.contMDiffAt.comp _ (he.1.contMDiffAt (e.open_source.mem_nhds hs))
  · filter_upwards [hgK, hg.preimage_mem_nhds (e.open_source.mem_nhds hs)] with u hu hu'
    exact ⟨by rw [hax _ hu' hu, e.left_inv hu'], rfl⟩

/-- A path that runs injectively along a smooth arc near a parameter has there a coordinate which
increases with the parameter. -/
theorem exists_window {t : ℝ} {O : Set ℝ} (hO : O ∈ 𝓝 t) (hg : ContinuousOn g O) (hi : InjOn g O)
    (hgK : MapsTo g O K) (h : IsArcAt K (g t)) :
    ∃ (δ : ℝ) (r : ℝ → ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧ Icc (t - δ) (t + δ) ⊆ O ∧
      ContinuousOn r (Icc (t - δ) (t + δ)) ∧ StrictMonoOn r (Icc (t - δ) (t + δ)) ∧
      ∀ s ∈ Ioo (t - δ) (t + δ), IsCoordinateAt g r s := by
  obtain ⟨e, he, hte, -, hK⟩ := isArcAt_iff.1 h
  obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hO
    ((hg.continuousAt hO).preimage_mem_nhds (e.open_source.mem_nhds hte)))
  set δ := min δ₀ (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (by norm_num)
  have hI : ∀ u ∈ Icc (t - δ) (t + δ), u ∈ O ∧ g u ∈ e.source := fun u hu => hsub <| by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hu.1, hu.2, min_le_left δ₀ (1 / 4)]
  have hsub' : Icc (t - δ) (t + δ) ⊆ O := fun u hu => (hI u hu).1
  have hc : ContinuousOn (fun u => e (g u) 0) (Icc (t - δ) (t + δ)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn (e.continuousOn.comp
      (hg.mono hsub') fun u hu => (hI u hu).2)
  have hi' : InjOn (fun u => e (g u) 0) (Icc (t - δ) (t + δ)) := fun u hu v hv huv => by
    refine hi (hsub' hu) (hsub' hv) (e.injOn (hI u hu).2 (hI v hv).2 ?_)
    ext i
    fin_cases i
    exacts [huv, ((hK _ (hI u hu).2).1 (hgK (hsub' hu))).trans
      ((hK _ (hI v hv).2).1 (hgK (hsub' hv))).symm]
  have hcoord : ∀ s ∈ Ioo (t - δ) (t + δ), IsCoordinateAt g (fun u => e (g u) 0) s := fun s hs => by
    have hOs : O ∈ 𝓝 s := mem_of_superset (Icc_mem_nhds hs.1 hs.2) hsub'
    exact isCoordinateAt_of_chart he hK (hg.continuousAt hOs) (hI s (Ioo_subset_Icc_self hs)).2
      (mem_of_superset hOs hgK)
  rcases hc.strictMonoOn_of_injOn_Icc' (by linarith) hi' with hm | hm
  · exact ⟨δ, _, hδ0, min_le_right _ _, hsub', hc, hm, hcoord⟩
  · exact ⟨δ, _, hδ0, min_le_right _ _, hsub', hc.neg, fun u hu v hv huv =>
      neg_lt_neg (hm hu hv huv), fun s hs => (hcoord s hs).neg⟩

/-- **A closed path that runs along smooth arcs can be made smooth.**  Let `g` be a continuous path
of period `1` on the surface which near each of its parameters is injective and runs in a set that
is a smooth arc near the point of the path.  After an increasing change of parameter, which commutes
with the translation by `1`, the path is smooth, with nowhere vanishing velocity. -/
theorem exists_smooth_periodic_parametrisation (hg : Continuous g) (hper : ∀ u, g (u + 1) = g u)
    (harc : ∀ t, ∃ K, IsArcAt K (g t) ∧ ∃ O ∈ 𝓝 t, InjOn g O ∧ MapsTo g O K) :
    ∃ τ : ℝ ≃ₜ ℝ, StrictMono τ ∧ (∀ x, ∀ k : ℤ, τ (x + k) = τ x + k) ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => g (τ t)) ∧
      ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => g (τ t)) t ≠ 0 := by
  have hper' : ∀ (u : ℝ) (k : ℤ), g (u + k) = g u := fun u k => by
    simpa using (Function.Periodic.int_mul hper k) u
  have hwin : ∀ t, ∃ (δ : ℝ) (r : ℝ → ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧
      ContinuousOn r (Icc (t - δ) (t + δ)) ∧ StrictMonoOn r (Icc (t - δ) (t + δ)) ∧
      ∀ s ∈ Ioo (t - δ) (t + δ), IsCoordinateAt g r s := fun t => by
    obtain ⟨K, hK, O, hO, hi, hm⟩ := harc t
    obtain ⟨δ, r, h1, h2, -, h3⟩ := exists_window hO hg.continuousOn hi hm hK
    exact ⟨δ, r, h1, h2, h3⟩
  choose δ r hδ hδ' hc hm hr using hwin
  obtain ⟨τ, hτ, -, hτper, hτr⟩ := Real.exists_periodic_reparam r δ (fun t _ => ⟨hδ t, hδ' t⟩)
    (fun t _ => hc t) (fun t _ => hm t) fun t _ t' _ s hs m hsm =>
      (hr t s hs).exists_transition (((hr t' _ hsm).comp (σ := fun u => u + m) (x := s)
        (by fun_prop) rfl).congr (Eventually.of_forall fun u => hper' u m) EventuallyEq.rfl)
  have h : ∀ x, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => g (τ t)) x ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => g (τ t)) univ x ≠ 0 := fun x => by
    obtain ⟨t, -, k, hk, hsm, hd⟩ := hτr x
    exact (((hr t _ hk).comp (σ := fun y => τ y + k) (x := x) (by fun_prop) rfl).congr
      (g' := fun y => g (τ y)) (Eventually.of_forall fun y => hper' (τ y) k)
        EventuallyEq.rfl).contMDiffAt hsm hd.ne' uniqueDiffWithinAt_univ
  exact ⟨τ, hτ, hτper, fun x => (h x).1, fun x => by
    rw [← mfderivWithin_univ]
    exact (h x).2⟩

end Skein.SurfaceDiagram
