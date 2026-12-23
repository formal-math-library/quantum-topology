/-
Oriented coordinate balls exist around every interior point of an oriented 3-manifold.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Embedding
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Canon.Lemmas.Skein.BallExistence.Basic

/-!
# Existence of oriented coordinate balls

The skein relations of an oriented 3-manifold are drawn in oriented coordinate balls.  This file
shows that such balls exist around every interior point of every oriented manifold of dimension
three, as small as one wishes, and away from any given framed link.  Hence the skein relations
are present in every such manifold: every framed link has a union with a trivial framed knot,
and every skein triple of `ℝ³` can be placed beside any framed link.

The ball is a chart of the manifold precomposed with the smooth compression
`p ↦ p / √(1 + ‖p‖²)` of `ℝ³` onto the unit ball; if this map reverses the orientation, it is
precomposed with a reflection.  A framed link leaves room for a ball because its image in a chart
has measure zero.

## Main results

* `Skein.exists_contMDiff_injective_preserves`: around every interior point of an oriented
  manifold of dimension three, inside any neighbourhood, there is a smooth injective
  orientation-preserving map of `ℝ³` sending the origin to the point.
* `Skein.exists_isOrientedBall`: oriented coordinate balls exist around every interior point.
* `Skein.FramedLink.isCompact_coe`, `Skein.FramedLink.isClosed_coe`: a framed link is compact,
  and closed in a Hausdorff manifold.
* `Skein.FramedLink.exists_isInteriorPoint_notMem`: a framed link in a manifold of dimension three
  has no interior.
* `Skein.exists_contMDiff_injective_preserves_disjoint`, `Skein.exists_isOrientedBall_disjoint`:
  the balls can be chosen away from a given framed link.
* `Skein.exists_isTrivialUnion`: every framed link has a union with a trivial framed knot;
  `Skein.SkeinModule.exists_isTrivialUnion_mk`: its class is `-(A² + A⁻²)` times the class of
  the link.
* `Skein.exists_isSkeinTriple_image_union`: a skein triple of `ℝ³` can be placed beside any
  framed link.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

section Linear

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V']

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Oriented coordinate balls exist.**  Around every interior point `x` of an oriented manifold
of dimension three, and inside every neighbourhood `U` of `x`, there is an oriented coordinate
ball centred at `x`. -/
theorem exists_isOrientedBall (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {x : M} (hx : I.IsInteriorPoint x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧ φ 0 = x ∧ Set.range φ ⊆ U := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_contMDiff_injective_preserves o hE hx hU
  exact ⟨φ, ⟨h1, h3, h2.injOn⟩, h4, h5⟩

/-! ### Framed links are thin -/

omit [IsManifold I ∞ M] in
/-- A framed link is compact. -/
theorem FramedLink.isCompact_coe (L : FramedLink I M) : IsCompact (L : Set M) := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  rw [hLb, bandSet_eq_iUnion]
  exact isCompact_iUnion fun i => hb.isCompact_band i

omit [IsManifold I ∞ M] in
/-- A framed link in a Hausdorff manifold is closed. -/
theorem FramedLink.isClosed_coe [T2Space M] (L : FramedLink I M) : IsClosed (L : Set M) :=
  L.isCompact_coe.isClosed

/-- The image of a differentiable map of the plane into a real vector space of dimension three
has measure zero. -/
theorem addHaar_image_plane_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hV : Module.finrank ℝ V = 3)
    (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] {F : ℝ × ℝ → V} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hF : DifferentiableOn ℝ F s) : μ (F '' s) = 0 := by
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] V) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, hV])
  -- the projection onto the first two coordinates and the third coordinate
  let ρ : V →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
      (EuclideanSpace.proj (1 : Fin 3))).comp (L.symm : V →L[ℝ] EuclideanSpace ℝ (Fin 3))
  let ζ : V →L[ℝ] ℝ :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      (L.symm : V →L[ℝ] EuclideanSpace ℝ (Fin 3))
  have hρ : ∀ v, ρ v = ((L.symm v) 0, (L.symm v) 1) := fun v => rfl
  have hζ : ∀ v, ζ v = (L.symm v) 2 := fun v => rfl
  -- the plane `ζ = 0` has measure zero
  have hker : μ (LinearMap.ker (ζ : V →ₗ[ℝ] ℝ) : Set V) = 0 := by
    apply MeasureTheory.Measure.addHaar_submodule
    intro htop
    have h1 : L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ LinearMap.ker (ζ : V →ₗ[ℝ] ℝ) := by
      rw [htop]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker] at h1
    have h2 : ζ (L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 1 := by
      rw [hζ, ContinuousLinearEquiv.symm_apply_apply]
      simp
    rw [ContinuousLinearMap.coe_coe, h2] at h1
    exact one_ne_zero h1
  have hG : DifferentiableOn ℝ (F ∘ ρ) ((LinearMap.ker (ζ : V →ₗ[ℝ] ℝ) : Set V) ∩ ρ ⁻¹' s) := by
    intro v hv
    exact ((hF.differentiableAt (hs.mem_nhds hv.2)).comp v
      ρ.differentiableAt).differentiableWithinAt
  have h0 := MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hG
    (MeasureTheory.measure_mono_null Set.inter_subset_left hker)
  refine MeasureTheory.measure_mono_null ?_ h0
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨L !₂[q.1, q.2, 0], ⟨?_, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hζ,
      ContinuousLinearEquiv.symm_apply_apply]
    simp
  · rw [Set.mem_preimage, hρ, ContinuousLinearEquiv.symm_apply_apply]
    simpa using hq
  · rw [Function.comp_apply, hρ, ContinuousLinearEquiv.symm_apply_apply]
    simp

/-- **A framed link in a 3-manifold has no interior.**  Every neighbourhood of an interior point
of a manifold of dimension three contains an interior point of the manifold which is not on a
given framed link. -/
theorem FramedLink.exists_isInteriorPoint_notMem (hE : Module.finrank ℝ E = 3)
    (L : FramedLink I M) {x : M} (hx : I.IsInteriorPoint x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, I.IsInteriorPoint y ∧ y ∉ L := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  borelize E
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  have hxt : extChartAt I x x ∈ interior (extChartAt I x).target :=
    ModelWithCorners.isInteriorPoint_iff.1 hx
  have hint : IsOpen (I.interior M) := I.isOpen_interior (n := ∞) (by simp)
  have hU' : U ∩ I.interior M ∈ 𝓝 x := Filter.inter_mem hU (hint.mem_nhds hx)
  have hW : interior (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (U ∩ I.interior M) ∈
      𝓝 (extChartAt I x x) :=
    Filter.inter_mem (isOpen_interior.mem_nhds hxt)
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  -- the chart image of the link has measure zero
  have hZ : μ (extChartAt I x '' ((L : Set M) ∩ (extChartAt I x).source)) = 0 := by
    have hsub : extChartAt I x '' ((L : Set M) ∩ (extChartAt I x).source) ⊆
        ⋃ i, (extChartAt I x ∘ b i) '' (b i ⁻¹' (extChartAt I x).source) := by
      rintro _ ⟨y, ⟨hyL, hys⟩, rfl⟩
      rw [hLb] at hyL
      obtain ⟨i, s, t, -, rfl⟩ := hyL
      exact Set.mem_iUnion.2 ⟨i, (s, t), hys, rfl⟩
    refine MeasureTheory.measure_mono_null hsub ((MeasureTheory.measure_iUnion_null_iff).2
      fun i => ?_)
    have hopen : IsOpen (b i ⁻¹' (extChartAt I x).source) :=
      (isOpen_extChartAt_source x).preimage (hb.1 i).continuous
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (extChartAt I x ∘ b i)
        (b i ⁻¹' (extChartAt I x).source) := by
      refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x)).comp (hb.1 i).contMDiffOn ?_
      intro q hq
      rw [← extChartAt_source I]
      exact hq
    exact addHaar_image_plane_eq_zero hE μ hopen
      ((contMDiffOn_iff_contDiffOn.1 hsm).differentiableOn (by simp))
  -- so the neighbourhood is not contained in it
  have hnot : ¬ (interior (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (U ∩ I.interior M) ⊆
      extChartAt I x '' ((L : Set M) ∩ (extChartAt I x).source)) := by
    intro hcon
    have hle : μ (interior (extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (U ∩ I.interior M)) = 0 :=
      MeasureTheory.measure_mono_null hcon hZ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
    have hpos : 0 < μ (Metric.ball (extChartAt I x x) r) := Metric.measure_ball_pos μ _ hr
    exact hpos.ne' (MeasureTheory.measure_mono_null hball hle)
  obtain ⟨w, hwW, hwZ⟩ := Set.not_subset.1 hnot
  have hwt : w ∈ (extChartAt I x).target := interior_subset hwW.1
  refine ⟨(extChartAt I x).symm w, hwW.2.1, hwW.2.2, fun hyL => hwZ ?_⟩
  exact ⟨(extChartAt I x).symm w, ⟨hyL, (extChartAt I x).map_target hwt⟩,
    (extChartAt I x).right_inv hwt⟩

/-! ### The skein relations are present in every oriented 3-manifold -/

/-- In a Hausdorff oriented manifold of dimension three, every neighbourhood of an interior point
contains the image of a smooth injective orientation-preserving map of `ℝ³` which misses a given
framed link. -/
theorem exists_contMDiff_injective_preserves_disjoint [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) {x : M} (hx : I.IsInteriorPoint x)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
      Function.Injective φ ∧ (Manifold.Orientation.euclidean 3).Preserves o φ ∧
      Set.range φ ⊆ U ∧ Disjoint (Set.range φ) (L : Set M) := by
  obtain ⟨y, hyU, hy, hyL⟩ := L.exists_isInteriorPoint_notMem hE hx (interior_mem_nhds.2 hU)
  have hnhds : interior U ∩ (L : Set M)ᶜ ∈ 𝓝 y :=
    Filter.inter_mem (isOpen_interior.mem_nhds hyU) (L.isClosed_coe.isOpen_compl.mem_nhds hyL)
  obtain ⟨φ, h1, h2, h3, -, h5⟩ := exists_contMDiff_injective_preserves o hE hy hnhds
  exact ⟨φ, h1, h2, h3, fun z hz => interior_subset (h5 hz).1,
    Set.disjoint_left.2 fun z hz => (h5 hz).2⟩

/-- In a Hausdorff oriented manifold of dimension three, every neighbourhood of an interior point
contains an oriented coordinate ball which misses a given framed link. -/
theorem exists_isOrientedBall_disjoint [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) {x : M} (hx : I.IsInteriorPoint x)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧ Set.range φ ⊆ U ∧
      Disjoint (Set.range φ) (L : Set M) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_contMDiff_injective_preserves_disjoint o hE L hx hU
  exact ⟨φ, ⟨h1, h3, h2.injOn⟩, h4, h5⟩

/-- **Every framed link has a union with a trivial framed knot.**  In a Hausdorff oriented
manifold of dimension three with an interior point, every framed link `L` has a union `L'` with a
trivial framed knot. -/
theorem exists_isTrivialUnion [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ L' : FramedLink I M, IsTrivialUnion o L L' := by
  obtain ⟨φ, h1, h2, h3, -, h5⟩ :=
    exists_contMDiff_injective_preserves_disjoint o hE L hx Filter.univ_mem
  obtain ⟨T, hT, hTriv⟩ := exists_isTrivialUnion_empty isOrientedBall_id
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  have hdisj : Disjoint (Set.range φ) (bandSet b) := hLb ▸ h5
  obtain ⟨m, c, hc, hTc⟩ := T.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  refine ⟨⟨φ '' (T : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b, m, c, hc, hTc⟩, ?_⟩
  refine hTriv.of_image_union h1 h2 h3 h5 ?_ ?_
  · rw [FramedLink.coe_empty, Set.image_empty, Set.empty_union]
  · show φ '' (T : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = φ '' (T : Set _) ∪ (L : Set M)
    rw [hLb]

/-- In the skein module of a Hausdorff oriented manifold of dimension three with an interior
point, every framed link `L` has a union `L'` with a trivial framed knot, and
`[L'] = -(A² + A⁻²) [L]`. -/
theorem SkeinModule.exists_isTrivialUnion_mk [T2Space M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (A : Rˣ) (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) {x : M}
    (hx : I.IsInteriorPoint x) :
    ∃ L' : FramedLink I M, IsTrivialUnion o L L' ∧ SkeinModule.mk o R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A L) := by
  obtain ⟨L', h⟩ := exists_isTrivialUnion o hE L hx
  exact ⟨L', h, SkeinModule.mk_trivialUnion o R A h⟩

/-- **Skein triples of `ℝ³` occur in every oriented 3-manifold.**  In a Hausdorff oriented
manifold of dimension three with an interior point, a skein triple of `ℝ³` can be placed beside
any framed link `L`: there are a smooth injective orientation-preserving map `φ` of `ℝ³` whose
range misses `L`, and a skein triple of the manifold whose three links are the images of the
three given links together with `L`. -/
theorem exists_isSkeinTriple_image_union [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) {x : M} (hx : I.IsInteriorPoint x)
    {Kp K0 Ki : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp K0 Ki) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (Lp L0 Li : FramedLink I M),
      Function.Injective φ ∧ Disjoint (Set.range φ) (L : Set M) ∧ IsSkeinTriple o Lp L0 Li ∧
      (Lp : Set M) = φ '' (Kp : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) ∧
      (L0 : Set M) = φ '' (K0 : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) ∧
      (Li : Set M) = φ '' (Ki : Set (EuclideanSpace ℝ (Fin 3))) ∪ (L : Set M) := by
  obtain ⟨φ, h1, h2, h3, -, h5⟩ :=
    exists_contMDiff_injective_preserves_disjoint o hE L hx Filter.univ_mem
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  have hdisj : Disjoint (Set.range φ) (bandSet b) := hLb ▸ h5
  obtain ⟨mp, cp, hcp, hp⟩ := Kp.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  obtain ⟨m0, c0, hc0, h0⟩ := K0.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  obtain ⟨mi, ci, hci, hi⟩ := Ki.exists_coe_eq_image_union h1 h2 h3 hb hdisj
  refine ⟨φ, ⟨_, mp, cp, hcp, hp⟩, ⟨_, m0, c0, hc0, h0⟩, ⟨_, mi, ci, hci, hi⟩, h2, h5,
    h.of_image_union h1 h2 h3 hb hdisj rfl rfl rfl, ?_, ?_, ?_⟩
  · show φ '' (Kp : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]
  · show φ '' (K0 : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]
  · show φ '' (Ki : Set (EuclideanSpace ℝ (Fin 3))) ∪ bandSet b = _
    rw [hLb]

end Skein
