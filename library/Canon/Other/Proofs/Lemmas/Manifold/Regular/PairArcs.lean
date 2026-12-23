import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Common regular zeros of two functions on a three-manifold

Where the joint differential of two functions is onto, a third coordinate completes them to a
chart, in which their common zeros are a line. So the zeros have arcs, and when they are compact
they are finitely many circles.

## Main results

* `Canon.hasArcs_zeros_of_surjective`
* `Canon.finite_image_connectedComponentIn`
* `Canon.exists_circle_range_eq`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- About a point where a pair of functions is regular they are two of three coordinates. -/
theorem exists_chart_pair {F : N → ℝ × ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ F) {x : N}
    (hx : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F x)) :
    ∃ e : OpenPartialHomeomorph N ((ℝ × ℝ) × ℝ), x ∈ e.source ∧
      ∀ y ∈ e.source, (e y).1 = F y := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F x
  obtain ⟨k, hk, hk0⟩ : ∃ k, D k = 0 ∧ k ≠ 0 := by
    by_contra! h
    have := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap)
      ((injective_iff_map_eq_zero _).2 h)
    simp at this
  obtain ⟨l, hl⟩ : ∃ l : Fin 3, k l ≠ 0 := by
    by_contra! h
    exact hk0 (PiLp.ext h)
  let pr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj l
  let c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hU : IsOpen c.source := c.open_source
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => pr (c y)) c.source :=
    pr.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) c x (ContinuousLinearMap.id ℝ _) := by
    have h := (mdifferentiableAt_extChartAt (I := 𝓡 3) hxc).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    simpa [c] using h
  have hrd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => pr (c y)) x pr :=
    (pr.comp_id : pr.comp (ContinuousLinearMap.id ℝ _) = pr) ▸
      (pr.hasFDerivAt (x := c x)).hasMFDerivAt.comp x hc
  have hFd := ((hF x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
  have hg : HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (F y, pr (c y))) x (D.prod pr) :=
    ⟨hFd.1.prodMk hrd.1, hFd.2.prodMk hrd.2⟩
  have hsurj : Surjective (D.prod pr) := by
    rintro ⟨a, t⟩
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), D v = a := hx a
    refine ⟨v + ((t - pr v) / pr k) • k, ?_⟩
    have hl' : pr k ≠ 0 := hl
    simp [hv, hk, div_mul_cancel₀ _ hl']
  have hbij : Bijective (D.prod pr) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D.prod pr).toLinearMap) (by simp)).2 hsurj, hsurj⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hU
    (hF.contMDiffOn.prodMk_space hr) hxc (by rw [hg.mfderiv]; exact hbij)
  exact ⟨Φ.toOpenPartialHomeomorph, hxΦ, fun y hy => congrArg Prod.fst (hΦ hy).symm⟩

/-- The common zeros at which a pair of functions is regular have arcs. -/
theorem hasArcs_zeros_of_surjective {F : N → ℝ × ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ F)
    (hreg : ∀ x, F x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F x)) :
    HasArcs {x | F x = 0} := by
  rintro ⟨p, hp⟩
  obtain ⟨e, hpe, he⟩ := exists_chart_pair hF (hreg p hp)
  have hmem : ((0 : ℝ × ℝ), (e p).2) ∈ e.target := by
    rw [show ((0 : ℝ × ℝ), (e p).2) = e p from Prod.ext ((he p hpe).trans hp).symm rfl]
    exact e.map_source hpe
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.1 ((e.open_target.preimage
    (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => ((0 : ℝ × ℝ), t))).mem_nhds
      hmem)
  let φ := OpenPartialHomeomorph.univBall (e p).2 ε
  have hφs : ∀ s, s ∈ φ.source := fun s => by simp [φ]
  have hφJ : ∀ s, ((0 : ℝ × ℝ), φ s) ∈ e.target := fun s => hεJ (by
    simpa [φ, OpenPartialHomeomorph.univBall_target _ hε] using φ.map_source (hφs s))
  let pt : ℝ → N := fun s => e.symm (0, φ s)
  have hpt : ∀ s, pt s ∈ e.source ∧ e (pt s) = (0, φ s) := fun s =>
    ⟨e.map_target (hφJ s), e.right_inv (hφJ s)⟩
  have hptC : ∀ s, F (pt s) = 0 := fun s => by rw [← he _ (hpt s).1, (hpt s).2]
  refine ⟨fun s => ⟨pt s, hptC s⟩, .of_continuous_injective_isOpenMap ?_ (fun s t h => ?_)
    fun A hA => ?_, 0, Subtype.ext ?_⟩
  · exact (e.continuousOn_symm.comp_continuous (continuous_const.prodMk
      (φ.continuousOn.comp_continuous continuous_id hφs)) hφJ).subtype_mk _
  · refine φ.injOn (hφs s) (hφs t) ?_
    have := congrArg (fun q : {x | F x = 0} => (e q.1).2) h
    simpa [(hpt s).2, (hpt t).2] using this
  · rw [show (fun s => (⟨pt s, hptC s⟩ : {x | F x = 0})) '' A =
      Subtype.val ⁻¹' (e.source ∩ (fun y => (e y).2) ⁻¹' (φ '' A)) from ?_]
    · exact ((continuous_snd.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source
        (φ.isOpen_image_of_subset_source hA fun s _ => hφs s)).preimage continuous_subtype_val
    ext ⟨y, hyC⟩
    refine ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨hy, s, hs, h⟩ => ⟨s, hs, Subtype.ext ?_⟩⟩
    · obtain rfl : pt s = y := congrArg Subtype.val h
      exact ⟨(hpt s).1, s, hs, show φ s = (e (pt s)).2 by rw [(hpt s).2]⟩
    · refine e.injOn (hpt s).1 hy ?_
      rw [(hpt s).2]
      exact Prod.ext ((he y hy).trans hyC).symm h
  · refine e.injOn (hpt 0).1 hpe ?_
    rw [(hpt 0).2, show φ 0 = (e p).2 from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact Prod.ext ((he p hpe).trans hp).symm rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A compact set with arcs has finitely many components. -/
theorem finite_image_connectedComponentIn [T2Space N] {C : Set N} (hC : IsCompact C)
    (h : HasArcs C) : (connectedComponentIn C '' C).Finite := by
  have := isCompact_iff_compactSpace.1 hC
  have := h.locallyConnectedSpace
  have : DiscreteTopology (ConnectedComponents C) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isClopen_connectedComponent.isOpen
  have : Finite (ConnectedComponents C) := finite_of_compact_of_discrete
  refine (finite_range fun q : ConnectedComponents C => Subtype.val '' (ConnectedComponents.mk ⁻¹' {q})).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨ConnectedComponents.mk (⟨x, hx⟩ : C), ?_⟩
  simp only [connectedComponentIn_eq_image hx, connectedComponents_preimage_singleton]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A component of a compact set with arcs is an embedded circle. -/
theorem exists_circle_range_eq [T2Space N] {C : Set N} (hC : IsCompact C) (h : HasArcs C) {x : N}
    (hx : x ∈ C) : ∃ γ : C(Circle, N), Injective γ ∧ range γ = connectedComponentIn C x := by
  have := isCompact_iff_compactSpace.1 hC
  obtain ⟨e⟩ := (h.connectedComponent_circle (⟨x, hx⟩ : C)).2
  refine ⟨⟨fun t => ((e.symm t : C) : N), by fun_prop⟩,
    Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective), ?_⟩
  rw [connectedComponentIn_eq_image hx]
  show range (Subtype.val ∘ Subtype.val ∘ e.symm) = _
  rw [range_comp, e.symm.surjective.range_comp, Subtype.range_coe]

end Canon

end
