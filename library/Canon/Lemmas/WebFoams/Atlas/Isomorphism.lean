/-
Isomorphisms of bifolds through their charts.
-/
import Canon.Lemmas.WebFoams.Atlas.Stabilizer
import Canon.Lemmas.WebFoams.Iso

/-!
# Isomorphisms of bifolds and charts

A homeomorphism is an isomorphism of bifolds over a set if at each point of the set a chart of one
bifold, followed by the homeomorphism, agrees with a chart of the other up to coordinates.

## Main results

* `WebFoams.eventually_notMem_tetrahedralPoints`: tetrahedral points are isolated.
* `WebFoams.isBifoldIsoOn_iff`: isomorphisms of bifolds in charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' : Set M}

/-- Tetrahedral points are isolated. -/
theorem eventually_notMem_tetrahedralPoints (A : BifoldAtlas 4 I M S) (p : M) :
    ∀ᶠ q in 𝓝[≠] p, q ∉ tetrahedralPoints A := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have h0 : ∀ r ∈ A.domain i, A.chart i r ∈ tetrahedralPoints A → r = 0 := by
    rintro r hr ⟨j, hj, e, hJ⟩
    have hu : ({k ∈ A.axes j | (0 : Coord 4) k = 0} : Finset (Fin 4)) = Finset.univ := by simp [hJ]
    have h1 := card_vanishing_eq hj hr e (by rw [hu]; decide)
    rw [hu, Finset.card_univ, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall] at h1
    exact PiLp.ext fun k => (Finset.mem_filter.1 (h1 k)).2
  have hV : IsOpen (A.domain i \ ({0} \ {x})) :=
    (A.isOpen_domain i).sdiff ((finite_singleton 0).subset sdiff_subset).isClosed
  filter_upwards [nhdsWithin_le_nhds ((A.isOpen_image i _ hV sdiff_subset).mem_nhds
    ⟨x, ⟨hx, fun h => h.2 rfl⟩, rfl⟩), self_mem_nhdsWithin]
  rintro _ ⟨r, hr, rfl⟩ hne ht
  exact hr.2 ⟨h0 r hr.1 ht, fun h => hne (congrArg _ h)⟩

omit [TopologicalSpace M] in
/-- Maps that agree up to coordinates do so after a map. -/
private theorem SameChart.map {f g : Coord n → M} {x y : Coord n} (h : SameChart f g x y)
    (k : M → M) : SameChart (k ∘ f) (k ∘ g) x y := by
  obtain ⟨φ, hφ, hφx, he⟩ := h
  exact ⟨φ, hφ, hφx, he.mono fun r hr => congrArg k hr⟩

variable {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I M S'} {U : Set M}

/-- A map is one of bifolds if at each point it matches two charts. -/
private theorem isBifoldMapOn_of_sameChart {h : M → M}
    (H : ∀ p ∈ U, ∃ i, ∃ x ∈ A.domain i, ∃ j, ∃ y ∈ A'.domain j,
      A.chart i x = p ∧ SameChart (h ∘ A.chart i) (A'.chart j) x y) : IsBifoldMapOn A A' U h := by
  intro i j x hx y hy hp e
  obtain ⟨i', x', hx', j', y', hy', e', hs⟩ := H _ hp
  obtain ⟨φ, hφ, rfl, he⟩ := (((sameChart_chart hx hx' e'.symm).map h).trans hs).trans
    (sameChart_chart hy' hy (hs.apply_eq.symm.trans ((congrArg h e').trans e)))
  have hd : ∀ᶠ r in 𝓝 x, ContDiffAt ℝ ∞ φ r := by
    obtain ⟨Φ, hx, hΦ⟩ := hφ
    filter_upwards [Φ.open_source.mem_nhds hx] with r hr
    exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hr, hΦ⟩).contDiffAt
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (((A.isOpen_domain i).eventually_mem hx).and
    ((hφ.contMDiffAt.continuousAt.eventually ((A'.isOpen_domain j).eventually_mem hy)).and
      (hd.and he)))
  exact ⟨V, φ, hVo, hxV, fun r hr => (hV r hr).1, rfl, fun r hr => (hV r hr).2.1,
    fun r hr => (hV r hr).2.2.1.contDiffWithinAt, fun r hr => (hV r hr).2.2.2⟩

/-- An isomorphism of bifolds is a homeomorphism under which their charts agree. -/
theorem isBifoldIsoOn_iff {h : M ≃ₜ M} :
    IsBifoldIsoOn A A' U h ↔ ∀ p ∈ U, ∃ i, ∃ x ∈ A.domain i, ∃ j, ∃ y ∈ A'.domain j,
      A.chart i x = p ∧ SameChart (h ∘ A.chart i) (A'.chart j) x y := by
  refine ⟨fun hh p hp => ?_, fun H => ⟨isBifoldMapOn_of_sameChart H,
    isBifoldMapOn_of_sameChart ?_⟩⟩
  · obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
    obtain ⟨j, y, hy, e⟩ := A'.exists_chart (h (A.chart i x))
    obtain ⟨V, ψ, hV, hxV, hVd, rfl, hm, hψ, hc⟩ := hh.1 i j x hx y hy hp e.symm
    obtain ⟨V', χ, hV', hyV', -, -, hm', hχ, hc'⟩ := hh.2 j i (ψ x) hy x hx ⟨_, hp, e.symm⟩
      (by rw [e, h.symm_apply_apply])
    refine ⟨i, x, hx, j, ψ x, hy, rfl, ψ, ?_, rfl, eventually_of_mem (hV.mem_nhds hxV) hc⟩
    have hs {z : Coord n} (hz : z ∈ V) : ContDiffAt ℝ ∞ ψ z := hψ.contDiffAt (hV.mem_nhds hz)
    have hd := (hs hxV).differentiableAt (by simp)
    have h1 := GaugeAnalysis.det_fderiv_lift_ne_zero (A := A) (i := i) (j := i) (ψ := χ ∘ ψ)
      ⟨hψ.continuousOn.isOpen_inter_preimage hV hV', fun r hr => hVd hr.1, fun r hr => hm' hr.2,
        hχ.comp (hψ.mono inter_subset_left) fun r hr => hr.2,
        fun r hr => (hc' _ hr.2).trans (by rw [hc r hr.1, h.symm_apply_apply])⟩ ⟨hxV, hyV'⟩
    rw [fderiv_comp x ((hχ.contDiffAt (hV'.mem_nhds hyV')).differentiableAt (by simp)) hd,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h1
    exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (eventually_of_mem (hV.mem_nhds hxV) fun _ => hs) hd.hasFDerivAt
      ((fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero (right_ne_zero_of_mul h1)).bijective
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, x, hx, j, y, hy, rfl, hs⟩ := H p hp
    refine ⟨j, y, hy, i, x, hx, hs.apply_eq.symm, ?_⟩
    have h1 := hs.symm.map h.symm
    rwa [← Function.comp_assoc, h.symm_comp_self, Function.id_comp] at h1

end WebFoams
