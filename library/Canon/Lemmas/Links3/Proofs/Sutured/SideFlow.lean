/-
The connecting orbits and the states of a side flow are connecting sets and multi-trajectories.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Published3.Dynamics.StableSet
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Connecting orbits and states of a side flow

A side flow lives on the part `0 < h` of a three-manifold.  The points on its orbits from a zero of
index one to a zero of index two are the connecting set of the field in that region.  Since the
discs of the two zeros meet transversely, each component of a connecting set is a single orbit; so a
state of the flow is a multi-trajectory from the zeros of index one to those of index two.

## Main results

* `Published3.Links.sideFlow_connection_eq`
* `Published3.Links.sideFlow_isState_iff`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Published3.Dynamics
open scoped Manifold ContDiff

namespace Published3.Links

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} (F : SideFlow o h s)

/-- **The points on the orbits of a side flow between two zeros are the connecting set.** -/
theorem sideFlow_connection_eq (i j : Fin F.size) :
    F.connection i j =
      connectingSet (I := 𝓡 3) (fun x => F.field x) {x | 0 < h x} (F.low i) (F.high j) :=
  congrArg₂ _
    (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => and_left_comm)
    (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => and_left_comm)

namespace SideFlowOrbits

variable {F}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The two halves of an orbit make an integral curve. -/
theorem exists_curve {v : ∀ x : N, TangentSpace (𝓡 3) x} {U : Set N} {p q x : N}
    (hx : x ∈ connectingSet v U p q) : ∃ c : ℝ → N, IsMIntegralCurve c v ∧ c 0 = x ∧
      (∀ t, c t ∈ U) ∧ Tendsto c atBot (𝓝 p) ∧ Tendsto c atTop (𝓝 q) := by
  obtain ⟨⟨a, ha, ha0, haU, hap⟩, b, hb, hb0, hbU, hbq⟩ := hx
  set c : ℝ → N := fun t => if t ≤ 0 then a t else b t with hc
  have hca : ∀ t ≤ 0, c t = a t := fun t ht => if_pos ht
  have hcb : ∀ t ≥ 0, c t = b t := fun t ht => by
    rcases ht.lt_or_eq with ht | rfl
    · exact if_neg (not_le.2 ht)
    · rw [hca 0 le_rfl, ha0, hb0]
  have hA : IsMIntegralCurveOn c v (Iic 0) := fun t ht => by
    rw [hca t ht]
    exact HasMFDerivWithinAt.congr_mono (ha t ht) (fun u hu => hca u hu) (hca t ht) subset_rfl
  have hB : IsMIntegralCurveOn c v (Ici 0) := fun t ht => by
    rw [hcb t ht]
    exact HasMFDerivWithinAt.congr_mono (hb t ht) (fun u hu => hcb u hu) (hcb t ht) subset_rfl
  refine ⟨c, fun t => ?_, (hca 0 le_rfl).trans ha0, fun t => ?_, ?_, ?_⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hA t ht.le).hasMFDerivAt (Iic_mem_nhds ht)
    · have := HasMFDerivWithinAt.union (hA 0 self_mem_Iic) (hB 0 self_mem_Ici)
      rw [Iic_union_Ici] at this
      exact hasMFDerivWithinAt_univ.1 this
    · exact (hB t ht.le).hasMFDerivAt (Ici_mem_nhds ht)
  · rcases le_total t 0 with ht | ht
    · exact hca t ht ▸ haU t ht
    · exact hcb t ht ▸ hbU t ht
  · exact hap.congr' ((eventually_le_atBot 0).mono fun t ht => (hca t ht).symm)
  · exact hbq.congr' ((eventually_ge_atTop 0).mono fun t ht => (hcb t ht).symm)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The points of a trajectory between two points are in the connecting set. -/
theorem range_subset {v : ∀ x : N, TangentSpace (𝓡 3) x} {U : Set N} {p q : N} {c : ℝ → N}
    (hc : IsMIntegralCurve c v) (hU : ∀ t, c t ∈ U) (hp : Tendsto c atBot (𝓝 p))
    (hq : Tendsto c atTop (𝓝 q)) : range c ⊆ connectingSet v U p q := by
  rintro _ ⟨t, rfl⟩
  exact ⟨⟨_, (hc.comp_add t).isMIntegralCurveOn _, congrArg c (zero_add t), fun u _ => hU _,
      hp.comp (tendsto_atBot_add_const_right _ t tendsto_id)⟩,
    ⟨_, (hc.comp_add t).isMIntegralCurveOn _, congrArg c (zero_add t), fun u _ => hU _,
      hq.comp (tendsto_atTop_add_const_right _ t tendsto_id)⟩⟩

/-- Two integral curves with a common point have the same points. -/
theorem range_eq [T2Space N] {c d : ℝ → N} (hc : IsMIntegralCurve (I := 𝓡 3) c fun x => F.field x)
    (hd : IsMIntegralCurve (I := 𝓡 3) d fun x => F.field x) {x : N} (hxc : x ∈ range c)
    (hxd : x ∈ range d) : range c = range d := by
  obtain ⟨t, rfl⟩ := hxc
  obtain ⟨u, hu⟩ := hxd
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (F.contMDiff_field.of_le (by simp)) (hc.comp_add t) (hd.comp_add u) (by simp [hu])
  have h1 : range (c ∘ (· + t)) = range c := (Equiv.addRight t).surjective.range_comp c
  have h2 : range (d ∘ (· + u)) = range d := (Equiv.addRight u).surjective.range_comp d
  rw [← h1, ← h2, h]

/-- Near a connecting point the connecting points are on one orbit. -/
theorem eventually_orbit {i j : Fin F.size} {y : N} (hy : y ∈ F.connection i j) :
    ∀ᶠ z in 𝓝[F.connection i j] y, ∃ c : ℝ → N,
      IsMIntegralCurve (I := 𝓡 3) c (fun x => F.field x) ∧ y ∈ range c ∧ z ∈ range c := by
  obtain ⟨c, hc, rfl, -⟩ := exists_curve (sideFlow_connection_eq F i j ▸ hy)
  obtain ⟨e, he, hye, he0, -, hfield, hplanes⟩ := F.transverse i j _ hy
  set w : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ) with hw
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually (e.open_source.mem_nhds hye))
  have hder : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun r => e (c r) - r • w) 0 t :=
    fun t ht => by
      have h := ((contMDiffAt_of_mem_maximalAtlas he (hball ht)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp t (hc t)
      rw [hasMFDerivAt_iff_hasFDerivAt] at h
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) e (c t)
      have h1 : HasFDerivAt (fun r => e (c r))
          (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (F.field (c t)))) t := h
      have h2 : HasDerivAt (fun r => e (c r)) (L (F.field (c t))) t := by simpa using h1.hasDerivAt
      have h3 := h2.sub ((hasDerivAt_id t).smul_const w)
      rw [show L (F.field (c t)) = w from (hfield _ (hball ht)).2, one_smul, sub_self] at h3
      exact h3
  have hline : ∀ t ∈ Metric.ball (0 : ℝ) δ, e (c t) = t • w := fun t ht => by
    have := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
      (convex_ball (0 : ℝ) δ).isPreconnected
      (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hder u hu).deriv) ht (Metric.mem_ball_self hδ)
    simpa [sub_eq_zero, he0] using this
  have hlast : ∀ᶠ z in 𝓝 (c 0), |e z 2| < δ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
      (e.continuousAt hye)).abs.eventually (eventually_lt_nhds (by simpa [he0] using hδ))
  filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hye), nhdsWithin_le_nhds hlast,
    self_mem_nhdsWithin] with z hz hz2 hzc
  have ht : e z 2 ∈ Metric.ball (0 : ℝ) δ := by simpa [Real.dist_eq] using hz2
  refine ⟨c, hc, mem_range_self 0, e z 2, e.injOn (hball ht) hz ((hline _ ht).trans ?_)⟩
  have h0 := (hplanes z hz).2.1.1 hzc.2
  have h1 := (hplanes z hz).1.1 hzc.1
  ext l
  fin_cases l <;> simp [hw, h0, h1]

/-- **A component of the connecting points is the orbit through any of its points.** -/
theorem component_eq [T2Space N] {i j : Fin F.size} {c : ℝ → N}
    (hc : IsMIntegralCurve (I := 𝓡 3) c fun x => F.field x) (hU : ∀ t, 0 < h (c t))
    (hp : Tendsto c atBot (𝓝 (F.low i))) (hq : Tendsto c atTop (𝓝 (F.high j))) (t : ℝ) :
    connectedComponentIn (F.connection i j) (c t) = range c := by
  have hsub : range c ⊆ F.connection i j :=
    sideFlow_connection_eq F i j ▸ range_subset hc hU hp hq
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  refine Subset.antisymm (fun x hx => ?_)
    ((isPreconnected_range hcont).subset_connectedComponentIn (mem_range_self t) hsub)
  obtain ⟨d, hd, hcd, hxd⟩ := isPreconnected_connectedComponentIn.induction₂
    (fun y z => ∃ d : ℝ → N,
      IsMIntegralCurve (I := 𝓡 3) d (fun x => F.field x) ∧ y ∈ range d ∧ z ∈ range d)
    (fun y hy => nhdsWithin_mono _ (connectedComponentIn_subset _ _)
      (eventually_orbit (connectedComponentIn_subset _ _ hy)))
    (fun _ _ _ _ _ _ ⟨d, hd, hxd, hyd⟩ ⟨d', hd', hyd', hzd'⟩ =>
      ⟨d, hd, hxd, range_eq hd hd' hyd hyd' ▸ hzd'⟩)
    (fun _ _ _ _ ⟨d, hd, hxd, hyd⟩ => ⟨d, hd, hyd, hxd⟩)
    (mem_connectedComponentIn (hsub (mem_range_self t))) hx
  exact range_eq hc hd (mem_range_self t) hcd ▸ hxd

end SideFlowOrbits

open SideFlowOrbits

/-- **The states of a side flow are its multi-trajectories** from the zeros of index one to those of
index two, inside the side. -/
theorem sideFlow_isState_iff [T2Space N] (X : Set N) :
    F.IsState X ↔
      IsMultiTrajectory (I := 𝓡 3) (fun x => F.field x) {x | 0 < h x} F.low F.high X := by
  constructor
  · rintro ⟨σ, p, hp, rfl⟩
    choose c hc hc0 hU hbot htop using fun i =>
      exists_curve (sideFlow_connection_eq F i (σ i) ▸ hp i)
    refine ⟨σ, c, iUnion_congr fun i => ?_, fun i => ⟨hc i, hU i, hbot i, htop i⟩⟩
    rw [← hc0 i]
    exact component_eq (hc i) (hU i) (hbot i) (htop i) 0
  · rintro ⟨σ, c, rfl, hc⟩
    refine ⟨σ, fun i => c i 0, fun i => ?_, iUnion_congr fun i => ?_⟩
    · exact sideFlow_connection_eq F i (σ i) ▸
        range_subset (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2 (mem_range_self 0)
    · exact (component_eq (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2 0).symm

end Published3.Links
