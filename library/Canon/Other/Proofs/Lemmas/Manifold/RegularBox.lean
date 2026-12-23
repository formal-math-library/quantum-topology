import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Topology.SlabComponents
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit

/-!
# A function near a regular point

Near an interior point which is not critical a smooth function is the first coordinate of a chart,
so it is open there and small neighbourhoods meet its levels in connected pieces.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x : M}

/-- An interior regular point of a `C²` function is a box point. -/
theorem isBoxPoint_of_not_isCriticalPoint (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hreg : ¬ IsCriticalPoint I f x) : IsBoxPoint f x := by
  set c := extChartAt I x
  set p := c x
  set g := f ∘ c.symm
  have hg : ContDiffAt ℝ 2 g p := contDiffAt_comp_extChartAt_symm hx hf
  have hne : fderiv ℝ g p ≠ 0 := fun h0 => hreg
    ((isCriticalPoint_iff_fderiv_eq_zero hx (hf.mdifferentiableAt (by simp))).2 h0)
  have hsurj : (fderiv ℝ g p).range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective_iff_ne_zero.2 fun h => hne (ContinuousLinearMap.coe_injective h))
  have hs : HasStrictFDerivAt g (fderiv ℝ g p) p := hg.hasStrictFDerivAt (by simp)
  let φ := hs.implicitToOpenPartialHomeomorph g (fderiv ℝ g p) hsurj
  intro V hV
  have hcx : x ∈ c.source := mem_extChartAt_source x
  have hint : c.target ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)
  -- the part of the chart over which `φ` is a product chart of `f`
  let O : Set M := interior V ∩ (c.source ∩ c ⁻¹' (interior c.target ∩ φ.source))
  have hO : IsOpen O := isOpen_interior.inter
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      (isOpen_interior.inter φ.open_source))
  have hxO : x ∈ O := ⟨mem_interior_iff_mem_nhds.2 hV, hcx, mem_interior_iff_mem_nhds.2 hint,
    hs.mem_implicitToOpenPartialHomeomorph_source hsurj⟩
  -- its image in the product
  let D : Set (ℝ × (fderiv ℝ g p).ker) :=
    φ.target ∩ φ.symm ⁻¹' (interior c.target ∩ c.symm ⁻¹' interior V)
  have hD : IsOpen D := φ.isOpen_inter_preimage_symm
    (((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage
      isOpen_interior isOpen_interior)
  have hpD : (g p, (0 : (fderiv ℝ g p).ker)) ∈ D := by
    refine ⟨hs.mem_implicitToOpenPartialHomeomorph_target hsurj, ?_⟩
    rw [← hs.implicitToOpenPartialHomeomorph_self hsurj, mem_preimage,
      φ.left_inv (hs.mem_implicitToOpenPartialHomeomorph_source hsurj)]
    exact ⟨hxO.2.2.1, show c.symm (c x) ∈ interior V by rw [c.left_inv hcx]; exact hxO.1⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD _ hpD
  let ψ : ℝ × (fderiv ℝ g p).ker → M := c.symm ∘ φ.symm
  let B := Metric.ball (g p, (0 : (fderiv ℝ g p).ker)) r
  have hψc : ContinuousOn ψ B := (continuousOn_extChartAt_symm x).comp
    (φ.continuousOn_symm.mono fun q hq => (hball hq).1) fun q hq => interior_subset (hball hq).2.1
  have hfψ : ∀ q ∈ B, f (ψ q) = q.1 := fun q hq => by
    have := congrArg Prod.fst (φ.right_inv (hball hq).1)
    rwa [hs.implicitToOpenPartialHomeomorph_fst hsurj] at this
  have hgp : g p = f x := congrArg f (c.left_inv hcx)
  have hψx : ψ (g p, 0) = x := by
    show c.symm (φ.symm _) = x
    rw [← hs.implicitToOpenPartialHomeomorph_self hsurj,
      φ.left_inv (hs.mem_implicitToOpenPartialHomeomorph_source hsurj)]
    exact c.left_inv hcx
  let U : Set M := O ∩ c ⁻¹' (φ.source ∩ φ ⁻¹' B)
  have hUψ : U = ψ '' B := by
    ext z
    constructor
    · rintro ⟨hzO, hzs, hzB⟩
      refine ⟨φ (c z), hzB, ?_⟩
      show c.symm (φ.symm (φ (c z))) = z
      rw [φ.left_inv hzs, c.left_inv hzO.2.1]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hqt, hqi, hqV⟩ := hball hq
      have e : c (ψ q) = φ.symm q := c.right_inv (interior_subset hqi)
      refine ⟨⟨hqV, c.map_target (interior_subset hqi), ?_⟩, ?_⟩
      · rw [mem_preimage, e]
        exact ⟨hqi, φ.map_target hqt⟩
      · rw [mem_preimage, e]
        exact ⟨φ.map_target hqt, by rw [mem_preimage, φ.right_inv hqt]; exact hq⟩
  constructor
  · have h1 : Prod.fst '' B ∈ 𝓝 (f x) := by
      rw [← hgp]
      exact (isOpenMap_fst B Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hr, rfl⟩
    refine mem_of_superset h1 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨ψ q, interior_subset (hball hq).2.2, hfψ q hq⟩
  · refine ⟨U, fun z hz => interior_subset hz.1.1, ?_, ?_, fun y => ?_⟩
    · have : U = O ∩ (c.source ∩ c ⁻¹' (φ.source ∩ φ ⁻¹' B)) := by
        ext z
        exact ⟨fun h => ⟨h.1, h.1.2.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [this]
      exact hO.inter ((continuousOn_extChartAt x).isOpen_inter_preimage
        (isOpen_extChartAt_source x) (φ.isOpen_inter_preimage Metric.isOpen_ball))
    · rw [hUψ]
      exact ⟨_, Metric.mem_ball_self hr, hψx⟩
    · have hlev : U ∩ f ⁻¹' {y} = ψ '' (B ∩ Prod.fst ⁻¹' {y}) := by
        rw [hUψ]
        ext z
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, hz⟩
          exact ⟨q, ⟨hq, (hfψ q hq).symm.trans hz⟩, rfl⟩
        · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
          exact ⟨⟨q, hq, rfl⟩, (hfψ q hq).trans hq1⟩
      rw [hlev]
      refine IsPreconnected.image ?_ _ (hψc.mono inter_subset_left)
      exact ((convex_ball _ r).inter ((convex_singleton y).linear_preimage
        (LinearMap.fst ℝ ℝ (fderiv ℝ g p).ker))).isPreconnected

end Canon
