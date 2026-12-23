/-
Manifolds identified with open parts of a region of another manifold.
-/
import Canon.Lemmas.Manifold.RegionChart
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen

/-!
# Open parts of a region which are manifolds

Let `N` be a region of a manifold `W`, which may have boundary or corners.  The points near which
`N` has smooth coordinates with values in a model `J` form a manifold `M` with this model, which is
an open part of `N`.  If `M` and `W` have the same dimension, then a point of `M` is interior
exactly when it lies in the topological interior of `N` and in the interior of `W`.

## Main definitions

* `Manifold.IsRegionPart J I N ι`: the map `ι` identifies a manifold with an open part of `N`.

## Main results

* `Manifold.RegionChart.exists_of_mem_interior`: smooth coordinates near interior points.
* `Manifold.exists_isRegionPart`: the part of a region with smooth coordinates.
* `Manifold.IsRegionPart.contMDiffWithinAt_of_comp`: maps into the manifold.
* `Manifold.IsRegionPart.bijective_mfderiv`, `Manifold.IsRegionPart.isInteriorPoint_iff`: the
  differential of the inclusion, and interior points.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] {M : Type*} [TopologicalSpace M]
  [ChartedSpace G M]

/-- The map `ι` identifies the manifold `M` with an open part of the region `N` of the manifold `W`:
it is injective and smooth with a smooth inverse, and its image is a relatively open subset
of `N`. -/
structure IsRegionPart (J : ModelWithCorners ℝ F G) (I : ModelWithCorners ℝ E H) (N : Set W)
    (ι : M → W) : Prop where
  injective : Injective ι
  contMDiff : ContMDiff J I ∞ ι
  contMDiffOn_invFun : ∀ [Nonempty M], ContMDiffOn I J ∞ (invFun ι) (range ι)
  mem : ∀ x, ι x ∈ N
  range_mem : ∀ x, range ι ∈ 𝓝[N] ι x

variable {J : ModelWithCorners ℝ F G} {I : ModelWithCorners ℝ E H} {N : Set W}

/-- A region has smooth coordinates, for every model of its dimension, near its interior points. -/
theorem RegionChart.exists_of_mem_interior [IsManifold I ∞ W] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (J : ModelWithCorners ℝ F G) (hd : finrank ℝ F = finrank ℝ E) {x : W}
    (hx : x ∈ interior N) (hxI : I.IsInteriorPoint x) :
    ∃ c : RegionChart J I N, x ∈ c.source := by
  obtain ⟨p, hp⟩ := J.nonempty_interior
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hd.symm
  set φ := extChartAt I x
  set b : F := p - L (φ x) with hb
  set O : Set E := (interior φ.target ∩ φ.symm ⁻¹' interior N) ∩ {z | L z + b ∈ interior (range J)}
    with hO
  have hOo : IsOpen O := (((continuousOn_extChartAt_symm x).mono
    interior_subset).isOpen_inter_preimage isOpen_interior isOpen_interior).inter
      (isOpen_interior.preimage (by fun_prop))
  have h1 : ∀ y ∈ φ.source ∩ φ ⁻¹' O, J (J.symm (L (φ y) + b)) = L (φ y) + b := fun y hy =>
    J.right_inv (interior_subset hy.2.2)
  have h2 : ∀ z : G, L (L.symm (J z - b)) + b = J z := fun z => by simp
  refine ⟨⟨φ.source ∩ φ ⁻¹' O, {z | L.symm (J z - b) ∈ O}, fun y => J.symm (L (φ y) + b),
    fun z => φ.symm (L.symm (J z - b)), isOpen_extChartAt_preimage' x hOo,
    hOo.preimage (L.symm.continuous.comp (J.continuous.sub continuous_const)), ?_, ?_, ?_, ?_, ?_,
    ?_⟩, mem_extChartAt_source x, ⟨?_, ?_⟩, ?_⟩
  · refine J.contMDiffOn_symm.comp ((L.contDiff.add contDiff_const).contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (x := x)).mono fun y hy => ?_)) fun y hy =>
        (interior_subset : _ ⊆ range J) hy.2.2.2
    rw [← extChartAt_source (I := I)]
    exact hy.2.1
  · exact (contMDiffOn_extChartAt_symm x).comp
      ((L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp
        J.contMDiff).contMDiffOn fun z hz => (interior_subset : _ ⊆ φ.target) hz.1.1
  · intro y hy
    show L.symm (J (J.symm (L (φ y) + b)) - b) ∈ O
    rw [h1 y hy.2, add_sub_cancel_right, L.symm_apply_apply]
    exact hy.2.2
  · intro z hz
    have hz' := interior_subset hz.1.1
    refine ⟨interior_subset hz.1.2, φ.map_target hz', ?_⟩
    rw [mem_preimage, φ.right_inv hz']
    exact hz
  · intro y hy
    show φ.symm (L.symm (J (J.symm (L (φ y) + b)) - b)) = y
    rw [h1 y hy.2, add_sub_cancel_right, L.symm_apply_apply, φ.left_inv hy.2.1]
  · intro z hz
    show J.symm (L (φ (φ.symm (L.symm (J z - b)))) + b) = z
    rw [φ.right_inv (interior_subset hz.1.1), h2, J.left_inv]
  · exact ModelWithCorners.isInteriorPoint_iff.1 hxI
  · rw [mem_preimage, φ.left_inv (mem_extChartAt_source x)]
    exact hx
  · show L (φ x) + b ∈ interior (range J)
    rwa [hb, add_sub_cancel]

/-- A relatively open subset of a region, with smooth coordinates near all its points, is an open
part of the region. -/
theorem RegionChart.isRegionPart_val [Nonempty G] {K : Set W}
    (h : ∀ x : K, ∃ c : RegionChart J I K, (x : W) ∈ c.source) (hK : K ⊆ N)
    (hKN : ∀ x ∈ K, K ∈ 𝓝[N] x) :
    letI := RegionChart.chartedSpace h
    IsRegionPart J I N (Subtype.val : K → W) := by
  let _ := RegionChart.chartedSpace h
  exact ⟨Subtype.val_injective, RegionChart.contMDiff_val h, fun x hx =>
    RegionChart.contMDiffWithinAt_of_comp_val h (contMDiffWithinAt_id.congr
      (fun y hy => invFun_eq hy) (invFun_eq hx)), fun x => hK x.2,
    fun x => Subtype.range_val ▸ hKN x x.2⟩

/-- **The points near which a region has smooth coordinates form a manifold.** -/
theorem exists_isRegionPart [Nonempty G] [T2Space W] (J : ModelWithCorners ℝ F G)
    (I : ModelWithCorners ℝ E H) (N : Set W) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace G M) (_ : IsManifold J ∞ M)
      (_ : T2Space M) (ι : M → W), IsRegionPart J I N ι ∧
        range ι = {x ∈ N | ∃ c : RegionChart J I N, x ∈ c.source} := by
  set K : Set W := {x ∈ N | ∃ c : RegionChart J I N, x ∈ c.source}
  have hK : ∀ c : RegionChart J I N, K ∩ c.source = N ∩ c.source := fun c =>
    Subset.antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ⟨⟨hx.1, c, hx.2⟩, hx.2⟩
  have h : ∀ x : K, ∃ c : RegionChart J I K, (x : W) ∈ c.source := fun x => by
    obtain ⟨c, hc⟩ := x.2.2
    exact ⟨{ c with
      contMDiffOn_coord := hK c ▸ c.contMDiffOn_coord
      coord_mem := hK c ▸ c.coord_mem
      param_mem := hK c ▸ c.param_mem
      param_coord := hK c ▸ c.param_coord }, hc⟩
  let _ := RegionChart.chartedSpace h
  refine ⟨K, inferInstance, inferInstance, RegionChart.isManifold h, inferInstance, Subtype.val,
    RegionChart.isRegionPart_val h (fun x hx => hx.1) fun x hx => ?_, Subtype.range_val⟩
  obtain ⟨c, hc⟩ := hx.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (c.isOpen_source.mem_nhds hc)]
    with y hy hyc
  exact ⟨hy, c, hyc⟩

namespace IsRegionPart

variable {ι : M → W} (h : IsRegionPart J I N ι)
include h

/-- **A map into the manifold is smooth** as soon as it is so as a map into `W`. -/
theorem contMDiffWithinAt_of_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {f : P → M} {s : Set P} {p : P}
    (hf : ContMDiffWithinAt I' I ∞ (ι ∘ f) s p) : ContMDiffWithinAt I' J ∞ f s p := by
  have : Nonempty M := ⟨f p⟩
  refine ((h.contMDiffOn_invFun (ι (f p)) (mem_range_self _)).comp (f := ι ∘ f) p hf
    fun q _ => mem_range_self _).congr (fun q _ => ?_) ?_ <;>
  exact (leftInverse_invFun h.injective _).symm

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv (x : M) : Injective (mfderiv J I ι x) := by
  have : Nonempty M := ⟨x⟩
  have h1 := ((h.contMDiffOn_invFun (ι x) (mem_range_self x)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp x ((h.contMDiff x).mdifferentiableAt
      (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := univ) fun y _ => mem_range_self y
  rw [hasMFDerivWithinAt_univ, (leftInverse_invFun h.injective).comp_eq_id] at h1
  have h2 := hasMFDerivAt_unique h1 (hasMFDerivAt_id x)
  exact (LeftInverse.injective fun v => DFunLike.congr_fun h2 v)

/-- The differential of the inclusion of an open part of the same dimension is bijective. -/
theorem bijective_mfderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : finrank ℝ F = finrank ℝ E) (x : M) : Bijective (mfderiv J I ι x) :=
  ⟨h.injective_mfderiv x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv J I ι x).toLinearMap) hd).1 (h.injective_mfderiv x)⟩

/-- **The interior points of an open part of a region of the same dimension.** -/
theorem isInteriorPoint_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : finrank ℝ F = finrank ℝ E) {x : M} :
    J.IsInteriorPoint x ↔ ι x ∈ interior N ∧ I.IsInteriorPoint (ι x) := by
  have : Nonempty M := ⟨x⟩
  have hι := (h.contMDiff x).mdifferentiableAt (by simp)
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hs := (h.bijective_mfderiv hd x).2
    refine ⟨?_, hι.isInteriorPoint_of_surjective_mfderiv hs hx⟩
    rw [mem_interior_iff_mem_nhds,
      ← map_nhds_eq_of_surjective_mfderiv ((h.contMDiff x).of_le (by simp)) hs hx]
    exact mem_map.2 (univ_mem' h.mem)
  · have hr : MDifferentiableAt I J (invFun ι) (ι x) :=
      ((h.contMDiffOn_invFun _ (mem_range_self x)).contMDiffAt (by
        have := h.range_mem x
        rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx.1)] at this)).mdifferentiableAt
        (by simp)
    have h1 := mfderiv_comp x hr hι
    rw [(leftInverse_invFun h.injective).comp_eq_id, mfderiv_id] at h1
    have h2 := hr.isInteriorPoint_of_surjective_mfderiv
      (fun v => ⟨mfderiv J I ι x v, (DFunLike.congr_fun h1 v).symm⟩) hx.2
    rwa [leftInverse_invFun h.injective] at h2

end IsRegionPart

end Manifold
