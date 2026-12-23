import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LocalDefining
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Relabel
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Capping a surface along a disc in the boundary

A smooth two-sided surface that meets the boundary in a circle bounding a disc there, whose inside
misses the surface, is changed in a collar of the boundary: the band above the circle is replaced
by a disc hanging over the disc in the boundary. The new surface is again smooth and two-sided,
and labellings of the surface and of its complement pass on to it.

## Main definitions

* `CapData`: the functions that describe the hanging disc.
* `CapData.capped`: the new surface.

## Main results

* `IsBoundaryDisc.nonempty_capData`: the functions exist.
* `CapData.isSmoothTwoSidedSurface`: the new surface is smooth and two-sided.
* `CapData.nonempty_labelling`, `CapData.nonempty_labelling_compl`: labellings pass on.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

namespace IsSurfaceCollar

variable {S : Set M} {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}

/-- The projection maps the collar into the boundary. -/
theorem proj_mem (hc : IsSurfaceCollar S c ρ τ) {z : M} (hz : z ∈ range c) :
    ρ z ∈ manifoldBoundary 3 M := by
  obtain ⟨p, rfl⟩ := hz
  rw [hc.proj_apply]
  exact p.1.2

/-- A point of the collar lies on the boundary only at height zero. -/
theorem eq_zero_of_mem_boundary (hc : IsSurfaceCollar S c ρ τ) {p : manifoldBoundary 3 M × Ico
    (0 : ℝ) 1}
    (hp : c p ∈ manifoldBoundary 3 M) : (p.2 : ℝ) = 0 := by
  have h := hc.apply_zero ⟨c p, hp⟩
  exact congrArg (fun q => (q.2 : ℝ)) (hc.isOpenEmbedding.injective h).symm

/-- The differentials of projection and height take any tangent vector of the boundary and any
number together. -/
theorem exists_vector (hc : IsSurfaceCollar S c ρ τ) {z : M} (hz : z ∈ range c)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w 0 = 0) (s : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ z v = w ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ z v = s := by
  have hN := hc.isOpenEmbedding.isOpen_range.mem_nhds hz
  have hρ : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) ρ z :=
    (hc.smooth_proj.contMDiffAt hN).mdifferentiableAt (by simp)
  obtain ⟨D, hD, hDe⟩ : ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 3) (𝓡∂ 3) z ρ) D (range (𝓡∂ 3))
        (extChartAt (𝓡∂ 3) z z) ∧ ∀ v, mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ z v = D v :=
    ⟨_, hρ.hasMFDerivAt.2, fun _ => rfl⟩
  obtain ⟨T, hTe⟩ : ∃ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ z v = T v := ⟨_, fun _ => rfl⟩
  have hD0 : ∀ v, D v 0 = 0 := by
    have hev : ∀ᶠ q in 𝓝[range (𝓡∂ 3)] extChartAt (𝓡∂ 3) z z,
        (extChartAt (𝓡∂ 3) z).symm q ∈ range c ∩ ρ ⁻¹' (extChartAt (𝓡∂ 3) (ρ z)).source := by
      have h := continuousAt_extChartAt_symm (I := 𝓡∂ 3) z
      refine (h.continuousWithinAt).preimage_mem_nhdsWithin ?_
      rw [extChartAt_to_inv]
      exact Filter.inter_mem hN
        (hρ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (ρ z)))
    have h0 : (fun q => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
        (writtenInExtChartAt (𝓡∂ 3) (𝓡∂ 3) z ρ q)) =ᶠ[𝓝[range (𝓡∂ 3)] extChartAt (𝓡∂ 3) z z]
        fun _ => (0 : ℝ) := by
      filter_upwards [hev] with q hq
      have hb := hc.proj_mem hq.1
      rw [manifoldBoundary_eq_boundary] at hb
      exact (mem_boundary_iff_chart_zero (chartAt _ (ρ z))
        (extChartAt_source (I := 𝓡∂ 3) (ρ z) ▸ hq.2)).1 hb
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasFDerivWithinAt _ hD)
    have h2 : HasFDerivWithinAt (fun q => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
        (writtenInExtChartAt (𝓡∂ 3) (𝓡∂ 3) z ρ q)) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (range (𝓡∂ 3)) (extChartAt (𝓡∂ 3) z z) :=
      (hasFDerivWithinAt_const (0 : ℝ) _ _).congr_of_eventuallyEq h0
        (h0.eq_of_nhdsWithin (mem_range_self _))
    exact fun v => DFunLike.congr_fun
      (((𝓡∂ 3).uniqueDiffWithinAt_image).eq h1 h2) v
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let Φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (D + T.smulRight u).toLinearMap
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hv' : D v + T v • u = 0 := hv
    have hT : T v = 0 := by
      simpa [u, hD0] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hv'
    have hDv : D v = 0 := by simpa [hT] using hv'
    exact hc.injective_mfderiv z hz v ((hDe v).trans hDv) ((hTe v).trans hT)
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hΦ (w + s • u)
  have hv' : D v + T v • u = w + s • u := hv
  have hT : T v = s := by
    simpa [u, hD0, hw] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hv'
  have hDv : D v = w := by simpa [hT] using hv'
  exact ⟨v, (hDe v).trans hDv, (hTe v).trans hT⟩

end IsSurfaceCollar

/-- The part of a collar over a disc up to height `t`. -/
def collarBox (g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M)
    (c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) (t : ℝ) : Set M :=
  c '' {p | (p.1 : M) ∈ range g ∧ (p.2 : ℝ) ≤ t}

/-- Functions describing the disc hung in a collar of the boundary over a disc of the boundary
that meets the surface in its rim: a height `height` as a function of the level, and a function
`level` on the boundary, which near the rim is the function cutting out the surface. -/
structure CapData (S : Set M) (g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M)
    (c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) (ρ : M → M) (τ : M → ℝ) where
  isBoundaryDisc : IsBoundaryDisc S g
  isSurfaceCollar : IsSurfaceCollar S c ρ τ
  isClosed_surface : IsClosed S
  /-- Where the surface is cut out. -/
  domain : Set M
  /-- The function cutting out the surface, positive next to the rim inside the disc. -/
  defining : M → ℝ
  isOpen_domain : IsOpen domain
  smooth_defining : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ defining domain
  eq_zeroSet : S = {x ∈ domain | defining x = 0}
  regular : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) defining x v ≠ (0 : ℝ)
  /-- A collar of the rim in the boundary. -/
  side : Set (manifoldBoundary 3 M)
  isOpen_side : IsOpen side
  rim_subset_side : Subtype.val ⁻¹' discRim g ⊆ side
  mem_side : ∀ a ∈ side, ((a : M) ∈ S → (a : M) ∈ discRim g) ∧
    (0 < defining a ↔ (a : M) ∈ range g \ S)
  contractible : ContractibleSpace ↥(Subtype.val ⁻¹' range g ∪ side : Set (manifoldBoundary 3 M))
  isPathConnected_outside : IsPathConnected (side \ Subtype.val ⁻¹' range g)
  /-- A smaller neighbourhood of the rim. -/
  rimNhd : Set M
  isOpen_rimNhd : IsOpen rimNhd
  rim_subset : discRim g ⊆ rimNhd
  rimNhd_subset : ∀ a : manifoldBoundary 3 M, (a : M) ∈ rimNhd → a ∈ side
  /-- The depth of the change. -/
  depth : ℝ
  depth_pos : 0 < depth
  depth_lt : depth < 1
  mem_domain : ∀ a : manifoldBoundary 3 M, (a : M) ∈ rimNhd → ∀ t : Ico (0 : ℝ) 1,
    (t : ℝ) ≤ depth → c (a, t) ∈ domain
  /-- The level on the boundary. -/
  level : M → ℝ
  smooth_level : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ level
  level_eq : ∀ x ∈ rimNhd, level x = defining x
  level_pos : ∀ x ∈ range g, x ∉ S → 0 < level x
  /-- The level of each height. -/
  height : ℝ → ℝ
  smooth_height : ContDiff ℝ ∞ height
  height_eq_zero : ∀ t, depth / 2 ≤ t → height t = 0
  height_pos : ∀ t, t < depth / 2 → 0 < height t
  deriv_height_neg : ∀ t, t < depth / 2 → deriv height t < 0
  level_lt : ∀ x ∈ range g, level x < height 0

/-- A disc in the boundary that meets a surface in its rim gives cap data in every collar. -/
theorem IsBoundaryDisc.nonempty_capData [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S
    : Set M}
    {g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hg : IsBoundaryDisc S g)
    (hS : IsSmoothTwoSidedSurface S) {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M}
    {τ : M → ℝ} (hc : IsSurfaceCollar S c ρ τ) : Nonempty (CapData S g c ρ τ) := by
  obtain ⟨U, f, A, hU, hf, hSf, hreg, hAo, hrimA, hA, hcon, hpc⟩ := hg.exists_collar hS hc
  have hrim : IsCompact (discRim g) := by
    rw [hg.rim_eq]
    exact (isCompact_range hg.isEmbedding.continuous).inter_right hS.1
  have hb : ∀ z ∈ discRim g, z ∈ manifoldBoundary 3 M := fun z hz =>
    hg.range_subset (hg.rim_eq ▸ hz : z ∈ range g ∩ S).1
  set B : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' discRim g
  have hB : IsCompact B := IsEmbedding.subtypeVal.isInducing.isCompact_iff.2 (by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hb]
    exact hrim)
  -- a product region over a neighbourhood of the rim inside the domain
  obtain ⟨B₁, B₂, hB₁, hB₂, hBB₁, h0B₂, hsub⟩ := generalized_tube_lemma hB
    (isCompact_singleton (x := (⟨0, by simp⟩ : Ico (0 : ℝ) 1)))
    (hU.preimage hc.isOpenEmbedding.continuous) (by
      rintro ⟨a, t⟩ ⟨ha, rfl : t = _⟩
      show c (a, _) ∈ U
      rw [hc.apply_zero]
      exact (hA a (hrimA ha)).1)
  obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB₂ _ (h0B₂ rfl)
  set δ := min (η / 2) (1 / 2)
  obtain ⟨V₁, hV₁, hV₁e⟩ := isOpen_induced_iff.1 (hAo.inter hB₁)
  set V₀ := V₁ ∩ U
  have hrimV₀ : discRim g ⊆ V₀ := fun z hz => by
    refine ⟨?_, (hA ⟨z, hb z hz⟩ (hrimA hz)).1⟩
    have h : (⟨z, hb z hz⟩ : manifoldBoundary 3 M) ∈ A ∩ B₁ := ⟨hrimA hz, hBB₁ hz⟩
    rw [← hV₁e] at h
    exact h
  -- the weight that is one near the rim
  have : NormalSpace M := inferInstance
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡∂ 3)
    (hV₁.inter hU).isClosed_compl hrim.isClosed
    (disjoint_left.2 fun z hz hz' => hz (hrimV₀ hz'))
  set q : M → ℝ := fun z => φ z * f z + (1 - φ z)
  have hq : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ q := fun z => by
    by_cases hz : z ∈ V₀
    · exact (φ.contMDiff.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds hz.2))).add
        (contMDiffAt_const.sub φ.contMDiff.contMDiffAt)
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [mem_nhdsSet_iff_forall.1 hφ0 z hz] with y hy
      simp [q, hy]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ x ∈ range g, q x < L := by
    obtain ⟨L, hL⟩ := ((isCompact_range hg.isEmbedding.continuous).image hq.continuous).bddAbove
    exact ⟨L + 1, fun x hx => lt_add_of_le_of_pos (hL (mem_image_of_mem q hx)) one_pos⟩
  have hδ : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have he : 0 < expNegInvGlue (δ / 2) := expNegInvGlue.pos_of_pos (half_pos hδ)
  set C := max L 1 / expNegInvGlue (δ / 2)
  have hC : 0 < C := div_pos (lt_max_of_lt_right one_pos) he
  refine ⟨{
    isBoundaryDisc := hg
    isSurfaceCollar := hc
    isClosed_surface := hS.1
    domain := U
    defining := f
    isOpen_domain := hU
    smooth_defining := hf
    eq_zeroSet := hSf
    regular := hreg
    side := A
    isOpen_side := hAo
    rim_subset_side := hrimA
    mem_side := fun a ha => (hA a ha).2
    contractible := hcon
    isPathConnected_outside := hpc
    rimNhd := V₀ ∩ interior {z | φ z = 1}
    isOpen_rimNhd := (hV₁.inter hU).inter isOpen_interior
    rim_subset := fun z hz => ⟨hrimV₀ hz,
      mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hφ1 z hz)⟩
    rimNhd_subset := fun a ha => ((Set.ext_iff.1 hV₁e a).1 ha.1.1).1
    depth := δ
    depth_pos := hδ
    depth_lt := (min_le_right _ _).trans_lt (by norm_num)
    mem_domain := fun a ha t ht => hsub (a := (a, t)) ⟨((Set.ext_iff.1 hV₁e a).1 ha.1.1).2,
      hηB (by
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
        linarith [min_le_left (η / 2) (1 / 2 : ℝ)])⟩
    level := q
    smooth_level := hq
    level_eq := fun x hx => by
      have h : φ x = 1 := (interior_subset hx.2 : x ∈ {z | φ z = 1})
      simp [q, h]
    level_pos := fun x hx hxS => ?_
    height := fun t => C * expNegInvGlue (δ / 2 - t)
    smooth_height := contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub
        contDiff_id))
    height_eq_zero := fun t ht => by
      rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht), mul_zero]
    height_pos := fun t ht => mul_pos hC (expNegInvGlue.pos_of_pos (sub_pos.2 ht))
    deriv_height_neg := fun t ht => ?_
    level_lt := fun x hx => by
      simp only [sub_zero, C, div_mul_cancel₀ _ he.ne']
      exact (hL x hx).trans_le (le_max_left _ _) }⟩
  · rcases eq_or_lt_of_le (hφ x).1 with h0 | h0
    · simp [q, ← h0]
    · have hxV : x ∈ V₀ := by_contra fun h => h0.ne'
        (mem_of_mem_nhds (mem_nhdsSet_iff_forall.1 hφ0 x h) : x ∈ {y | φ y = 0})
      have hb' := hg.range_subset hx
      have hA' : (⟨x, hb'⟩ : manifoldBoundary 3 M) ∈ A :=
        ((Set.ext_iff.1 hV₁e ⟨x, hb'⟩).1 hxV.1).1
      exact add_pos_of_pos_of_nonneg (mul_pos h0 ((hA _ hA').2.2.2 ⟨hx, hxS⟩))
        (sub_nonneg.2 (hφ x).2)
  · have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (δ / 2 - t)).comp t
      ((hasDerivAt_id t).const_sub (δ / 2))
    simp only [Polynomial.eval_one, one_mul, Function.comp_def,
      Polynomial.derivative_one, sub_zero, mul_one, Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [(h.const_mul C).deriv]
    have h1 : 0 < ((δ / 2 - t)⁻¹) ^ 2 * expNegInvGlue (δ / 2 - t) :=
      mul_pos (pow_pos (inv_pos.2 (sub_pos.2 ht)) 2) (expNegInvGlue.pos_of_pos (sub_pos.2 ht))
    nlinarith

namespace CapData

variable {S : Set M} {g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
  {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}

/-- The surface with the band over the rim replaced by the hanging disc. -/
def capped (d : CapData S g c ρ τ) : Set M :=
  (S \ collarBox g c (d.depth / 2)) ∪ {z ∈ collarBox g c (d.depth / 2) | d.level (ρ z) =
      d.height (τ z)}

variable (d : CapData S g c ρ τ)

/-- The surface is the zero set of its defining function on the domain. -/
theorem mem_surface_iff (x : M) : x ∈ S ↔ x ∈ d.domain ∧ d.defining x = 0 :=
  Set.ext_iff.1 d.eq_zeroSet x

include d in
/-- A collar point is in a box exactly when its base is in the disc and its height at most the
bound. -/
theorem mem_box_iff {t : ℝ} (p : manifoldBoundary 3 M × Ico (0 : ℝ) 1) :
    c p ∈ collarBox g c t ↔ (p.1 : M) ∈ range g ∧ (p.2 : ℝ) ≤ t :=
  d.isSurfaceCollar.isOpenEmbedding.injective.mem_set_image

include d in
/-- The boxes over the disc are closed. -/
theorem isClosed_box [T2Space M] [CompactSpace M] {t : ℝ} (ht : t < 1) : IsClosed (collarBox g c
    t) := by
  refine ((IsCompact.image ?_ d.isSurfaceCollar.isOpenEmbedding.continuous)).isClosed
  have h1 : IsCompact {a : manifoldBoundary 3 M | (a : M) ∈ range g} :=
    IsEmbedding.subtypeVal.isInducing.isCompact_iff.2 (by
      rw [show Subtype.val '' {a : manifoldBoundary 3 M | (a : M) ∈ range g} = range g from
        Subtype.image_preimage_coe _ _ |>.trans
          (inter_eq_self_of_subset_right d.isBoundaryDisc.range_subset)]
      exact isCompact_range d.isBoundaryDisc.isEmbedding.continuous)
  have h2 : IsCompact {s : Ico (0 : ℝ) 1 | (s : ℝ) ≤ t} := by
    refine IsEmbedding.subtypeVal.isInducing.isCompact_iff.2 ?_
    convert isCompact_Icc (a := (0 : ℝ)) (b := t)
    ext s
    exact ⟨fun ⟨r, hr, hrs⟩ => hrs ▸ ⟨r.2.1, hr⟩,
      fun hs => ⟨⟨s, hs.1, hs.2.trans_lt ht⟩, hs.2, rfl⟩⟩
  exact h1.prod h2

include d in
/-- A disc point on the surface is on the rim. -/
theorem mem_rim_of_mem (a : manifoldBoundary 3 M) (ha : (a : M) ∈ range g) (haS : (a : M) ∈ S) :
    (a : M) ∈ discRim g := by
  rw [d.isBoundaryDisc.rim_eq]
  exact ⟨ha, haS⟩

/-- The level vanishes on the rim. -/
theorem level_eq_zero {a : manifoldBoundary 3 M} (ha : (a : M) ∈ discRim g) : d.level a = 0 := by
  rw [d.level_eq _ (d.rim_subset ha)]
  have hS : (a : M) ∈ S := (d.isBoundaryDisc.rim_eq ▸ ha : (a : M) ∈ range g ∩ S).2
  rw [d.mem_surface_iff] at hS
  exact hS.2

/-- Off the disc but near the rim the level is negative. -/
theorem level_neg {a : manifoldBoundary 3 M} (hV : (a : M) ∈ d.rimNhd) (hE : (a : M) ∉ range g) :
    d.level a < 0 := by
  rw [d.level_eq _ hV]
  have hA := d.mem_side a (d.rimNhd_subset a hV)
  refine lt_of_le_of_ne (not_lt.1 fun h => hE (hA.2.1 h).1) fun h0 => hE ?_
  have hU : (a : M) ∈ d.domain := by
    have := d.mem_domain a hV ⟨0, by simp⟩ d.depth_pos.le
    rwa [d.isSurfaceCollar.apply_zero] at this
  exact (d.isBoundaryDisc.rim_eq ▸ hA.1 ((d.mem_surface_iff _).2 ⟨hU, h0⟩) :
    (a : M) ∈ range g ∩ S).1

/-- Over the rim neighbourhood the function cutting out the surface keeps its sign along the
collar. -/
theorem sign_eq {a : manifoldBoundary 3 M} (hV : (a : M) ∈ d.rimNhd) (t : Ico (0 : ℝ) 1)
    (ht : (t : ℝ) ≤ d.depth) : 0 < d.defining (c (a, t)) ↔ 0 < d.defining a := by
  by_cases haS : (a : M) ∈ S
  · have h1 : c (a, t) ∈ S := (d.isSurfaceCollar.mem_iff _).2 haS
    rw [d.mem_surface_iff] at h1 haS
    rw [h1.2, haS.2]
  let P : Set M := (fun s => c (a, s)) '' {s : Ico (0 : ℝ) 1 | (s : ℝ) ≤ d.depth}
  have hPU : P ⊆ d.domain := by
    rintro _ ⟨s, hs, rfl⟩
    exact d.mem_domain a hV s hs
  have hne : ∀ y ∈ P, d.defining y ≠ 0 := by
    rintro _ ⟨s, hs, rfl⟩ h0
    refine haS ((d.isSurfaceCollar.mem_iff (a, s)).1 ?_)
    rw [d.eq_zeroSet]
    exact ⟨d.mem_domain a hV s hs, h0⟩
  have hP : IsPreconnected P := by
    refine IsPreconnected.image ?_ _
      (d.isSurfaceCollar.isOpenEmbedding.continuous.comp (Continuous.prodMk_right a)).continuousOn
    refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
    convert isPreconnected_Icc (a := (0 : ℝ)) (b := d.depth)
    ext s
    exact ⟨fun ⟨r, hr, hrs⟩ => hrs ▸ ⟨r.2.1, hr⟩,
      fun hs => ⟨⟨s, hs.1, hs.2.trans_lt d.depth_lt⟩, hs.2, rfl⟩⟩
  have ha : (a : M) ∈ P := ⟨⟨0, by simp⟩, d.depth_pos.le, d.isSurfaceCollar.apply_zero a⟩
  have hat : c (a, t) ∈ P := ⟨t, ht, rfl⟩
  have hfc := d.smooth_defining.continuousOn.mono hPU
  constructor <;> intro h <;> refine lt_of_not_ge fun h' => ?_
  · obtain ⟨y, hy, hy0⟩ := hP.intermediate_value ha hat hfc ⟨h', h.le⟩
    exact hne y hy hy0
  · obtain ⟨y, hy, hy0⟩ := hP.intermediate_value hat ha hfc ⟨h', h.le⟩
    exact hne y hy hy0

/-- The capped surface in collar coordinates. -/
theorem mem_capped_iff (p : manifoldBoundary 3 M × Ico (0 : ℝ) 1) :
    c p ∈ d.capped ↔
      ((p.1 : M) ∈ S ∧ ¬ ((p.1 : M) ∈ range g ∧ (p.2 : ℝ) ≤ d.depth / 2)) ∨
        (((p.1 : M) ∈ range g ∧ (p.2 : ℝ) ≤ d.depth / 2) ∧ d.level p.1 = d.height p.2) := by
  simp only [capped, mem_union, Set.mem_sdiff, mem_ofPred_eq, d.mem_box_iff,
    d.isSurfaceCollar.mem_iff, d.isSurfaceCollar.proj_apply, d.isSurfaceCollar.height_apply]

/-- The capped surface is closed. -/
theorem isClosed_capped [T2Space M] [CompactSpace M] : IsClosed d.capped := by
  set O : Set M := c '' {p | (p.1 : M) ∈ d.rimNhd ∧ (p.2 : ℝ) < d.depth / 2}
  have hO : IsOpen O := d.isSurfaceCollar.isOpenEmbedding.isOpenMap _
    ((d.isOpen_rimNhd.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  have hbox := d.isClosed_box (t := d.depth / 2) (by linarith [d.depth_lt, d.depth_pos])
  have hcapc : IsClosed {z ∈ collarBox g c (d.depth / 2) | d.level (ρ z) = d.height (τ z)} := by
    have hsub : collarBox g c (d.depth / 2) ⊆ range c := image_subset_range _ _
    obtain ⟨C, hC, hCe⟩ := continuousOn_iff_isClosed.1 (ContinuousOn.sub
      (d.smooth_level.continuous.comp_continuousOn
        (d.isSurfaceCollar.smooth_proj.continuousOn.mono hsub))
      (d.smooth_height.continuous.comp_continuousOn
        (d.isSurfaceCollar.smooth_height.continuousOn.mono hsub))) {0} isClosed_singleton
    convert hC.inter hbox using 1
    rw [← hCe]
    ext z
    simp [sub_eq_zero, and_comm]
  suffices h : d.capped = (S \ O) ∪ {z ∈ collarBox g c (d.depth / 2) | d.level (ρ z) = d.height
      (τ z)} by
    rw [h]
    exact (d.isClosed_surface.sdiff hO).union hcapc
  ext z
  constructor
  · rintro (⟨hzS, hzK⟩ | hz)
    · refine .inl ⟨hzS, ?_⟩
      rintro ⟨p, ⟨hpV, hpt⟩, rfl⟩
      have hr := (d.mem_side p.1 (d.rimNhd_subset _ hpV)).1 ((d.isSurfaceCollar.mem_iff p).1 hzS)
      exact hzK ((d.mem_box_iff p).2 ⟨(d.isBoundaryDisc.rim_eq ▸ hr :
        (p.1 : M) ∈ range g ∩ S).1, hpt.le⟩)
    · exact .inr hz
  · rintro (⟨hzS, hzO⟩ | hz)
    · by_cases hzK : z ∈ collarBox g c (d.depth / 2)
      · obtain ⟨p, ⟨hpE, hpt⟩, rfl⟩ := id hzK
        have hpr := d.mem_rim_of_mem _ hpE ((d.isSurfaceCollar.mem_iff p).1 hzS)
        refine .inr ⟨hzK, ?_⟩
        have ht : (p.2 : ℝ) = d.depth / 2 := le_antisymm hpt
          (not_lt.1 fun h => hzO ⟨p, ⟨d.rim_subset hpr, h⟩, rfl⟩)
        rw [d.isSurfaceCollar.proj_apply, d.isSurfaceCollar.height_apply, d.level_eq_zero hpr, ht,
          d.height_eq_zero _ le_rfl]
      · exact .inl ⟨hzS, hzK⟩
    · exact .inr hz

/-- No point of the new surface over the disc and its rim neighbourhood is at height zero, save
those of the old surface outside. -/
theorem height_pos_of_eq {a : manifoldBoundary 3 M} (ha : (a : M) ∈ range g ∨ (a : M) ∈ d.rimNhd)
    {t : Ico (0 : ℝ) 1} (h : d.level a = d.height t) : 0 < (t : ℝ) := by
  refine t.2.1.lt_of_ne fun h0 => ?_
  rw [← h0] at h
  by_cases haE : (a : M) ∈ range g
  · exact (d.level_lt _ haE).ne h
  · exact absurd h ((d.level_neg (ha.resolve_left haE) haE).trans
      (d.height_pos 0 (half_pos d.depth_pos))).ne

/-- The capped surface is a smooth two-sided surface. -/
theorem isSmoothTwoSidedSurface [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] :
    IsSmoothTwoSidedSurface d.capped := by
  obtain ⟨G, hG, hGe⟩ := isOpen_induced_iff.1
    (d.isBoundaryDisc.isOpen_inside d.isSurfaceCollar)
  have hGa : ∀ a : manifoldBoundary 3 M, (a : M) ∈ G ↔ (a : M) ∈ range g \ S := fun a =>
    Set.ext_iff.1 hGe a
  have hρo := d.isSurfaceCollar.smooth_proj
  have hτo := d.isSurfaceCollar.smooth_height
  have hN := d.isSurfaceCollar.isOpenEmbedding.isOpen_range
  set h₀ := d.depth / 2 with hh₀
  set R : Set M := (range c ∩ ρ ⁻¹' (G ∪ d.rimNhd)) ∩ (range c ∩ τ ⁻¹' Iio (3 * d.depth / 4))
  set R₁ : Set M := d.domain \ collarBox g c (3 * d.depth / 4)
  set R₂ : Set M := (range c ∩ ρ ⁻¹' d.rimNhd) ∩ (range c ∩ τ ⁻¹' Ioo h₀ d.depth)
  have hR : IsOpen R := (hρo.continuousOn.isOpen_inter_preimage hN
    (hG.union d.isOpen_rimNhd)).inter (hτo.continuousOn.isOpen_inter_preimage hN isOpen_Iio)
  have hR' : IsOpen (R₁ ∪ R₂) := (d.isOpen_domain.sdiff
    (d.isClosed_box (by linarith [d.depth_lt, d.depth_pos]))).union
    ((hρo.continuousOn.isOpen_inter_preimage hN d.isOpen_rimNhd).inter
      (hτo.continuousOn.isOpen_inter_preimage hN isOpen_Ioo))
  have hRp : ∀ z ∈ R, ∃ p : manifoldBoundary 3 M × Ico (0 : ℝ) 1, c p = z ∧
      ((p.1 : M) ∈ range g ∧ (p.1 : M) ∉ S ∨ (p.1 : M) ∈ d.rimNhd) ∧
      (p.2 : ℝ) < 3 * d.depth / 4 := by
    rintro _ ⟨⟨⟨p, rfl⟩, hp⟩, -, hp'⟩
    rw [mem_preimage, d.isSurfaceCollar.proj_apply] at hp
    rw [mem_preimage, d.isSurfaceCollar.height_apply] at hp'
    exact ⟨p, rfl, hp.imp_left (hGa _).1, hp'⟩
  have hR₂p : ∀ z ∈ R₂, ∃ p : manifoldBoundary 3 M × Ico (0 : ℝ) 1, c p = z ∧
      (p.1 : M) ∈ d.rimNhd ∧ h₀ < (p.2 : ℝ) ∧ (p.2 : ℝ) < d.depth := by
    rintro _ ⟨⟨⟨p, rfl⟩, hp⟩, -, hp'⟩
    rw [mem_preimage, d.isSurfaceCollar.proj_apply] at hp
    rw [mem_preimage, d.isSurfaceCollar.height_apply] at hp'
    exact ⟨p, rfl, hp, hp'⟩
  have hR'dom : ∀ z ∈ R₁ ∪ R₂, z ∈ d.domain ∧ z ∉ collarBox g c h₀ := by
    rintro z (hz | hz)
    · refine ⟨hz.1, fun ⟨p, hp, hpz⟩ => hz.2 ⟨p, ⟨hp.1, ?_⟩, hpz⟩⟩
      linarith [hp.2, d.depth_pos]
    · obtain ⟨p, rfl, hpV, hp1, hp2⟩ := hR₂p z hz
      exact ⟨d.mem_domain p.1 hpV p.2 hp2.le,
        fun h => hp1.not_ge ((d.mem_box_iff p).1 h).2⟩
  set F : M → ℝ := fun z => d.level (ρ z) - d.height (τ z)
  have hFp : ∀ p, F (c p) = d.level p.1 - d.height p.2 := fun p => by
    simp [F, d.isSurfaceCollar.proj_apply, d.isSurfaceCollar.height_apply]
  refine isSmoothTwoSidedSurface_of_two d.isClosed_capped hR hR' (f₁ := F) (f₂ := d.defining)
    ?_ (d.smooth_defining.mono fun z hz => (hR'dom z hz).1) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((d.smooth_level.comp_contMDiffOn hρo).sub
      (d.smooth_height.contMDiff.comp_contMDiffOn hτo)).mono fun z hz => hz.1.1
  · intro z hz
    obtain ⟨p, rfl, hpa, hpt⟩ := hRp z hz
    rw [d.mem_capped_iff, hFp, sub_eq_zero]
    constructor
    · rintro (⟨haS, hnot⟩ | ⟨-, h⟩)
      · have hr := (d.mem_side _ (d.rimNhd_subset _ (hpa.resolve_left fun h => h.2 haS))).1 haS
        have ht : h₀ < (p.2 : ℝ) := lt_of_not_ge fun h => hnot
          ⟨(d.isBoundaryDisc.rim_eq ▸ hr : (p.1 : M) ∈ range g ∩ S).1, h⟩
        rw [d.level_eq_zero hr, d.height_eq_zero _ ht.le]
      · exact h
    · intro h
      by_cases hpE : (p.1 : M) ∈ range g
      · by_cases ht : (p.2 : ℝ) ≤ h₀
        · exact .inr ⟨⟨hpE, ht⟩, h⟩
        · rw [d.height_eq_zero _ (le_of_not_ge ht)] at h
          refine .inl ⟨by_contra fun haS => ?_, fun h' => ht h'.2⟩
          exact (d.level_pos _ hpE haS).ne' h
      · have h1 := d.level_neg (hpa.resolve_left fun h => hpE h.1) hpE
        refine absurd h (h1.trans_le ?_).ne
        rcases le_or_gt h₀ (p.2 : ℝ) with h2 | h2
        · rw [d.height_eq_zero _ h2]
        · exact (d.height_pos _ h2).le
  · intro z hz
    obtain ⟨hzU, hzK⟩ := hR'dom z hz
    have h : z ∈ d.capped ↔ z ∈ S := ⟨fun h => h.elim And.left fun h' => absurd h'.1 hzK,
      fun h => .inl ⟨h, hzK⟩⟩
    rw [h, d.mem_surface_iff]
    exact and_iff_right hzU
  · intro z hz
    obtain ⟨p, rfl, hpa, hpt⟩ := hRp z hz.2
    have hd : d.level p.1 = d.height p.2 := by
      rcases (d.mem_capped_iff p).1 hz.1 with ⟨haS, hnot⟩ | ⟨-, h⟩
      · have hr := (d.mem_side _ (d.rimNhd_subset _ (hpa.resolve_left fun h => h.2 haS))).1 haS
        have ht : h₀ < (p.2 : ℝ) := lt_of_not_ge fun h => hnot
          ⟨(d.isBoundaryDisc.rim_eq ▸ hr : (p.1 : M) ∈ range g ∩ S).1, h⟩
        rw [d.level_eq_zero hr, d.height_eq_zero _ ht.le]
      · exact h
    have hpos := d.height_pos_of_eq (hpa.imp_left And.left) hd
    have hint : c p ∈ (𝓡∂ 3).boundary M → False := fun hb => hpos.ne'
      (d.isSurfaceCollar.eq_zero_of_mem_boundary (by rw [manifoldBoundary_eq_boundary]; exact hb))
    have hlevel : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) d.level (p.1 : M) :=
      (d.smooth_level _).mdifferentiableAt (by simp)
    obtain ⟨Q, hQ, hQe⟩ : ∃ Q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) d.level (p.1 : M) Q ∧
          ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) d.level (p.1 : M) v = Q v :=
      ⟨_, hlevel.hasMFDerivAt, fun _ => rfl⟩
    have hmem := hN.mem_nhds (mem_range_self p)
    have hρd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) ρ (c p) :=
      (hρo.contMDiffAt hmem).mdifferentiableAt (by simp)
    have hτd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) τ (c p) :=
      (hτo.contMDiffAt hmem).mdifferentiableAt (by simp)
    obtain ⟨T, hT, hTe⟩ : ∃ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) τ (c p) T ∧
          ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ (c p) v = T v :=
      ⟨_, hτd.hasMFDerivAt, fun _ => rfl⟩
    have hdF : ∀ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (c p) v =
        Q (mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ (c p) v) -
          deriv d.height p.2 * T v := fun v => by
      have h1 : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (d.level ∘ ρ) (c p)
          (Q.comp (mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ (c p))) := by
        refine HasMFDerivAt.comp (c p) ?_ hρd.hasMFDerivAt
        rw [d.isSurfaceCollar.proj_apply]
        exact hQ
      have h2 : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (d.height ∘ τ) (c p)
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv d.height p.2)).comp T) := by
        refine HasMFDerivAt.comp (c p) ?_ hT
        rw [d.isSurfaceCollar.height_apply]
        exact hasMFDerivAt_iff_hasFDerivAt.2
          (((d.smooth_height.differentiable (by simp)) _).hasDerivAt.hasFDerivAt)
      rw [show F = d.level ∘ ρ - d.height ∘ τ from rfl, (h1.sub h2).mfderiv]
      show Q _ - (T v) • deriv d.height p.2 = _
      rw [smul_eq_mul, mul_comm]
      rfl
    rcases lt_or_ge (p.2 : ℝ) h₀ with ht | ht
    · obtain ⟨v, hv1, hv2⟩ := d.isSurfaceCollar.exists_vector (mem_range_self p)
        (w := 0) (by simp) 1
      refine ⟨v, fun hb => (hint hb).elim, ?_⟩
      have h1 := hdF v
      rw [hv1, (hTe v).symm.trans hv2, map_zero, zero_sub, mul_one] at h1
      exact fun h => (neg_ne_zero.2 (d.deriv_height_neg _ ht).ne) (h1.symm.trans h)
    · rw [d.height_eq_zero _ ht] at hd
      have hr : (p.1 : M) ∈ discRim g := by
        by_cases hpE : (p.1 : M) ∈ range g
        · exact d.mem_rim_of_mem _ hpE (by_contra fun h => (d.level_pos _ hpE h).ne' hd)
        · exact absurd hd (d.level_neg (hpa.resolve_left fun h => hpE h.1) hpE).ne
      obtain ⟨w, hw0, hw⟩ := d.regular p.1
        (d.isBoundaryDisc.rim_eq ▸ hr : (p.1 : M) ∈ range g ∩ S).2
      obtain ⟨v, hv1, hv2⟩ := d.isSurfaceCollar.exists_vector (mem_range_self p)
        (hw0 (by rw [← manifoldBoundary_eq_boundary]; exact p.1.2)) 0
      refine ⟨v, fun hb => (hint hb).elim, ?_⟩
      have h1 := hdF v
      rw [hv1, (hTe v).symm.trans hv2, mul_zero, sub_zero] at h1
      have heq : d.level =ᶠ[𝓝 (p.1 : M)] d.defining := by
        filter_upwards [d.isOpen_rimNhd.mem_nhds (d.rim_subset hr)] with y hy
        exact d.level_eq y hy
      have h2 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) d.level (p.1 : M) w =
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) d.defining (p.1 : M) w := by
        rw [heq.mfderiv_eq]
        rfl
      exact fun h => hw (h2.symm.trans ((hQe w).trans (h1.symm.trans h)))
  · intro z hz
    obtain ⟨v, hv0, hv⟩ := d.regular z (by
      rcases hz.1 with h | h
      · exact h.1
      · exact absurd h.1 (hR'dom z hz.2).2)
    exact ⟨v, hv0, hv⟩
  · rintro z (⟨hzS, hzK⟩ | ⟨⟨p, ⟨hpE, hpt⟩, rfl⟩, -⟩)
    · right
      have hzU : z ∈ d.domain := by rw [d.mem_surface_iff] at hzS; exact hzS.1
      by_cases hz : z ∈ collarBox g c (3 * d.depth / 4)
      · obtain ⟨p, ⟨hpE, hpt⟩, rfl⟩ := hz
        refine .inr ⟨⟨mem_range_self p, ?_⟩, mem_range_self p, ?_⟩
        · rw [mem_preimage, d.isSurfaceCollar.proj_apply]
          exact d.rim_subset (d.mem_rim_of_mem _ hpE ((d.isSurfaceCollar.mem_iff p).1 hzS))
        · rw [mem_preimage, d.isSurfaceCollar.height_apply]
          exact ⟨lt_of_not_ge fun h => hzK ((d.mem_box_iff p).2 ⟨hpE, h⟩),
            by linarith [d.depth_pos]⟩
      · exact .inl ⟨hzU, hz⟩
    · left
      refine ⟨⟨mem_range_self p, ?_⟩, mem_range_self p, ?_⟩
      · rw [mem_preimage, d.isSurfaceCollar.proj_apply]
        by_cases haS : (p.1 : M) ∈ S
        · exact .inr (d.rim_subset (d.mem_rim_of_mem _ hpE haS))
        · exact .inl ((hGa _).2 ⟨hpE, haS⟩)
      · rw [mem_preimage, d.isSurfaceCollar.height_apply]
        show (p.2 : ℝ) < 3 * d.depth / 4
        linarith [d.depth_pos]
  · rintro z ⟨hz, hz'⟩
    obtain ⟨p, rfl, hpa, hpt⟩ := hRp z hz
    rw [hFp]
    rcases hz' with hz' | hz'
    · have hpE : (p.1 : M) ∉ range g := fun h => hz'.2 ((d.mem_box_iff p).2 ⟨h, hpt.le⟩)
      have hV := hpa.resolve_left fun h => hpE h.1
      have h1 := d.level_neg hV hpE
      have h2 : 0 ≤ d.height p.2 := by
        rcases le_or_gt h₀ (p.2 : ℝ) with h2 | h2
        · rw [d.height_eq_zero _ h2]
        · exact (d.height_pos _ h2).le
      refine iff_of_false (by linarith) fun h => hpE ?_
      have h3 := (d.sign_eq hV p.2 (by linarith [d.depth_pos])).1 h
      exact ((d.mem_side _ (d.rimNhd_subset _ hV)).2.1 h3).1
    · obtain ⟨p', hp', hV, ht1, ht2⟩ := hR₂p _ hz'
      obtain rfl := d.isSurfaceCollar.isOpenEmbedding.injective hp'
      rw [d.height_eq_zero _ ht1.le, sub_zero, d.level_eq _ hV]
      exact (d.sign_eq hV p'.2 ht2.le).symm

/-- The neighbourhood of the change: the collar over the disc and its side, up to the depth. -/
def region : Set M :=
  c '' {p | p.1 ∈ Subtype.val ⁻¹' range g ∪ d.side ∧ (p.2 : ℝ) < d.depth}

/-- The region over the disc and its side is open. -/
theorem isOpen_region [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] : IsOpen d.region := by
  refine d.isSurfaceCollar.isOpenEmbedding.isOpenMap _ ((IsOpen.preimage continuous_fst ?_).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  have h : Subtype.val ⁻¹' range g ∪ d.side =
      (Subtype.val ⁻¹' (range g \ S) ∪ d.side : Set (manifoldBoundary 3 M)) := by
    refine subset_antisymm (union_subset (fun a ha => ?_) subset_union_right)
      (union_subset_union_left _ fun a ha => ha.1)
    by_cases haS : (a : M) ∈ S
    · exact .inr (d.rim_subset_side (d.mem_rim_of_mem a ha haS))
    · exact .inl ⟨ha, haS⟩
  show IsOpen (Subtype.val ⁻¹' range g ∪ d.side)
  rw [h]
  exact (d.isBoundaryDisc.isOpen_inside d.isSurfaceCollar).union d.isOpen_side

/-- The half-depth box lies in the region. -/
theorem box_subset_region : collarBox g c (d.depth / 2) ⊆ d.region :=
  image_mono fun p hp => ⟨.inl hp.1, by linarith [hp.2, d.depth_pos]⟩

/-- Points over a path connected part of the boundary are joined in the collar. -/
theorem isPathConnected_over {P : Set (manifoldBoundary 3 M)} (hP : IsPathConnected P) :
    IsPathConnected (c '' (P ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) < d.depth})) := by
  refine (hP.prod ?_).image d.isSurfaceCollar.isOpenEmbedding.continuous
  refine IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.2 ?_
  convert (convex_Ico (0 : ℝ) d.depth).isPathConnected ⟨0, le_rfl, d.depth_pos⟩
  ext t
  exact ⟨fun ⟨r, hr, hrt⟩ => hrt ▸ ⟨r.2.1, hr⟩,
    fun ht => ⟨⟨t, ht.1, ht.2.trans d.depth_lt⟩, ht.2, rfl⟩⟩

/-- The region is path connected. -/
theorem isPathConnected_region : IsPathConnected d.region := by
  have := d.contractible
  exact d.isPathConnected_over (isPathConnected_iff_pathConnectedSpace.2 inferInstance)

/-- In the region paths with common ends are homotopic. -/
theorem homotopic_of_mem_region {x y : M} (η η' : Path x y) (hη : ∀ t, η t ∈ d.region)
    (hη' : ∀ t, η' t ∈ d.region) : η.Homotopic η' := by
  set X : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' range g ∪ d.side
  set J : Set (Ico (0 : ℝ) 1) := {t | (t : ℝ) < d.depth}
  have := d.contractible
  have : ContractibleSpace J := by
    have : ContractibleSpace (Ico (0 : ℝ) d.depth) :=
      (convex_Ico (0 : ℝ) d.depth).contractibleSpace ⟨0, le_rfl, d.depth_pos⟩
    exact Homeomorph.contractibleSpace (Y := Ico (0 : ℝ) d.depth)
      { toFun := fun t => ⟨t.1.1, t.1.2.1, t.2⟩
        invFun := fun t => ⟨⟨t.1, t.2.1, t.2.2.trans d.depth_lt⟩, t.2.2⟩
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  let φ : X × J → M := fun p => c (p.1.1, p.2.1)
  have hφ : IsEmbedding φ := d.isSurfaceCollar.isOpenEmbedding.isEmbedding.comp
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  have hreg : ∀ {z}, z ∈ d.region → z ∈ range φ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), rfl⟩
  have hs : IsSimplyConnected (range φ) :=
    hφ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.1 inferInstance
  exact IsSimplyConnected.path_homotopic hs (range_subset_iff.2 fun t => hreg (hη t))
    (range_subset_iff.2 fun t => hreg (hη' t))

variable {x₀ : M} {V : Type*} {act : FundamentalGroup M x₀ → V → V}

/-- A labelling of the surface passes on to the capped surface. -/
theorem nonempty_labelling [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (L : Labelling act S) : Nonempty (Labelling act d.capped) := by
  set P : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' discRim g
  have hPc : IsPathConnected P := IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.2 (by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right fun z hz =>
      d.isBoundaryDisc.range_subset (d.isBoundaryDisc.rim_eq ▸ hz : z ∈ range g ∩ S).1]
    exact d.isBoundaryDisc.isPathConnected_rim)
  have hband : S ∩ d.region = c '' (P ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) < d.depth}) := by
    ext z
    constructor
    · rintro ⟨hzS, p, ⟨hpX, hpt⟩, rfl⟩
      have haS := (d.isSurfaceCollar.mem_iff p).1 hzS
      exact ⟨p, ⟨hpX.elim (fun h => d.mem_rim_of_mem _ h haS) fun h => (d.mem_side _ h).1 haS,
        hpt⟩, rfl⟩
    · rintro ⟨p, ⟨hpr, hpt⟩, rfl⟩
      exact ⟨(d.isSurfaceCollar.mem_iff p).2
        (d.isBoundaryDisc.rim_eq ▸ hpr : (p.1 : M) ∈ range g ∩ S).2,
        p, ⟨.inr (d.rim_subset_side hpr), hpt⟩, rfl⟩
  obtain ⟨b, hb⟩ := hband ▸ (d.isPathConnected_over hPc).nonempty
  refine L.nonempty_modify (d.isClosed_box (by linarith [d.depth_lt, d.depth_pos]))
    d.box_subset_region d.isOpen_region d.isPathConnected_region
    (fun _ _ => d.homotopic_of_mem_region) ?_ (fun _ => b) (fun _ _ => hb)
    (fun x hx => ⟨univ, univ_mem, fun _ _ => .refl hb⟩) fun x hx => ?_
  · ext z
    exact ⟨fun h => ⟨h.1.elim And.left fun h' => absurd h'.1 h.2, h.2⟩,
      fun h => ⟨.inl ⟨h.1, h.2⟩, h.2⟩⟩
  · refine (((d.isPathConnected_over hPc).joinedIn _ ?_ _ ?_)).mono hband.symm.subset
    · exact hband ▸ hx.1
    · exact hband ▸ hb

/-- A labelling of the complement passes on to the complement of the capped surface, the part cut
off by the hanging disc taking the label of the inside. -/
theorem nonempty_labelling_compl [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (L : Labelling act Sᶜ) : Nonempty (Labelling act d.cappedᶜ) := by
  classical
  obtain ⟨G, hG, hGe⟩ := isOpen_induced_iff.1
    (d.isBoundaryDisc.isOpen_inside d.isSurfaceCollar)
  set E₀ : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' (range g \ S)
  have hGa : ∀ a : manifoldBoundary 3 M, (a : M) ∈ G ↔ a ∈ E₀ := fun a => Set.ext_iff.1 hGe a
  set Out : Set (manifoldBoundary 3 M) := d.side \ Subtype.val ⁻¹' range g
  have hE₀ : IsPathConnected E₀ := by
    refine IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.2 ?_
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right
      (sdiff_subset.trans d.isBoundaryDisc.range_subset)]
    have h : range g \ S = g '' {p | (p : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 1} := by
      ext z
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        exact ⟨p, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 p.2).lt_of_ne
          fun h => hp ((d.isBoundaryDisc.apply_mem_iff p).2 h)), rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨mem_range_self p, fun h =>
          (mem_ball_zero_iff.1 hp).ne ((d.isBoundaryDisc.apply_mem_iff p).1 h)⟩
    rw [h]
    refine IsPathConnected.image ?_ d.isBoundaryDisc.isEmbedding.continuous
    refine IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.2 ?_
    convert (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected ⟨0, mem_ball_self
        one_pos⟩
    ext x
    exact ⟨fun ⟨q, hq, hqx⟩ => hqx ▸ hq, fun hx => ⟨⟨x, ball_subset_closedBall hx⟩, hx, rfl⟩⟩
  have hin := d.isPathConnected_over hE₀
  have hout := d.isPathConnected_over d.isPathConnected_outside
  have hinW : c '' (E₀ ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) < d.depth}) ⊆ Sᶜ ∩ d.region := by
    rintro _ ⟨p, ⟨hp, hpt⟩, rfl⟩
    exact ⟨fun h => hp.2 ((d.isSurfaceCollar.mem_iff p).1 h), p, ⟨.inl hp.1, hpt⟩, rfl⟩
  have houtW : c '' (Out ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) < d.depth}) ⊆ Sᶜ ∩ d.region := by
    rintro _ ⟨p, ⟨hp, hpt⟩, rfl⟩
    refine ⟨fun h => hp.2 ?_, p, ⟨.inr hp.1, hpt⟩, rfl⟩
    have hr := (d.mem_side _ hp.1).1 ((d.isSurfaceCollar.mem_iff p).1 h)
    exact (d.isBoundaryDisc.rim_eq ▸ hr : (p.1 : M) ∈ range g ∩ S).1
  obtain ⟨bin, hbin⟩ := hin.nonempty
  obtain ⟨bout, hbout⟩ := hout.nonempty
  -- the side of the hanging disc
  let P : Set M := (range c ∩ ρ ⁻¹' G) ∩
    (range c ∩ (fun z => d.level (ρ z) - d.height (τ z)) ⁻¹' Ioi 0)
  have hcont : ContinuousOn (fun z => d.level (ρ z) - d.height (τ z)) (range c) :=
    (d.smooth_level.continuous.comp_continuousOn d.isSurfaceCollar.smooth_proj.continuousOn).sub
      (d.smooth_height.continuous.comp_continuousOn d.isSurfaceCollar.smooth_height.continuousOn)
  have hN := d.isSurfaceCollar.isOpenEmbedding.isOpen_range
  have hPo : IsOpen P := (d.isSurfaceCollar.smooth_proj.continuousOn.isOpen_inter_preimage hN
    hG).inter (hcont.isOpen_inter_preimage hN isOpen_Ioi)
  have hPp : ∀ p, c p ∈ P ↔ p.1 ∈ E₀ ∧ d.height p.2 < d.level p.1 := fun p => by
    simp only [P, mem_inter_iff, mem_range_self, true_and, mem_preimage, mem_Ioi, sub_pos,
      d.isSurfaceCollar.proj_apply, d.isSurfaceCollar.height_apply, hGa]
  refine L.nonempty_modify (d.isClosed_box (by linarith [d.depth_lt, d.depth_pos]))
    d.box_subset_region d.isOpen_region d.isPathConnected_region
    (fun _ _ => d.homotopic_of_mem_region) ?_ (fun z => if z ∈ P then bin else bout)
    (fun z _ => ?_) (fun z hz => ?_) ?_
  · ext z
    refine ⟨fun h => ⟨fun hS => h.1 (.inl ⟨hS, h.2⟩), h.2⟩, fun h => ⟨?_, h.2⟩⟩
    rintro (h' | h')
    · exact h.1 h'.1
    · exact h.2 h'.1
  · split_ifs
    exacts [hinW hbin, houtW hbout]
  · by_cases hzP : z ∈ P
    · refine ⟨P, hPo.mem_nhds hzP, fun y hy => ?_⟩
      rw [if_pos hzP, if_pos hy.1]
      exact .refl (hinW hbin)
    · obtain ⟨hzc, p, ⟨hpX, hpt⟩, rfl⟩ := hz
      set E : Set M := (fun z => d.level (ρ z) - d.height (τ z)) ⁻¹' Iio 0
      set Q : Set M := (range c ∩ ρ ⁻¹' (range g)ᶜ) ∪ (range c ∩ E)
      have hQ : IsOpen Q := (d.isSurfaceCollar.smooth_proj.continuousOn.isOpen_inter_preimage hN
        (isCompact_range d.isBoundaryDisc.isEmbedding.continuous).isClosed.isOpen_compl).union
        (hcont.isOpen_inter_preimage hN isOpen_Iio)
      have hpQ : c p ∈ Q := by
        by_cases hpE : (p.1 : M) ∈ range g
        · refine .inr ⟨mem_range_self p, ?_⟩
          show d.level (ρ (c p)) - d.height (τ (c p)) < 0
          rw [d.isSurfaceCollar.proj_apply, d.isSurfaceCollar.height_apply, sub_neg]
          refine lt_of_le_of_ne (le_of_not_gt fun h => hzP ((hPp p).2 ⟨⟨hpE, ?_⟩, h⟩)) fun h => ?_
          · intro haS
            rw [d.level_eq_zero (d.mem_rim_of_mem _ hpE haS)] at h
            rcases le_or_gt (d.depth / 2) (p.2 : ℝ) with h2 | h2
            · rw [d.height_eq_zero _ h2] at h
              exact h.false
            · exact (d.height_pos _ h2).not_gt h
          · refine hzc ((d.mem_capped_iff p).2 ?_)
            rcases le_or_gt (p.2 : ℝ) (d.depth / 2) with h2 | h2
            · exact .inr ⟨⟨hpE, h2⟩, h⟩
            · rw [d.height_eq_zero _ h2.le] at h
              exact .inl ⟨by_contra fun h' => (d.level_pos _ hpE h').ne' h,
                fun h' => h'.2.not_gt h2⟩
        · exact .inl ⟨mem_range_self p, by
            rw [mem_preimage, d.isSurfaceCollar.proj_apply]; exact hpE⟩
      refine ⟨Q, hQ.mem_nhds hpQ, ?_⟩
      rintro y ⟨hyQ, -⟩
      have hyP : y ∉ P := by
        rintro ⟨⟨⟨q, rfl⟩, hq1⟩, -, hq2⟩
        rcases hyQ with ⟨-, h⟩ | ⟨-, h⟩
        · rw [mem_preimage, d.isSurfaceCollar.proj_apply] at hq1 h
          exact h ((hGa _).1 hq1).1
        · exact lt_asymm (α := ℝ) hq2 h
      rw [if_neg hzP, if_neg hyP]
      exact .refl (houtW hbout)
  · rintro z ⟨⟨hzS, p, ⟨hpX, hpt⟩, rfl⟩, hpK⟩
    have haS : (p.1 : M) ∉ S := fun h => hzS ((d.isSurfaceCollar.mem_iff p).2 h)
    by_cases hpE : (p.1 : M) ∈ range g
    · have ht : d.depth / 2 < (p.2 : ℝ) :=
        lt_of_not_ge fun h => hpK ((d.mem_box_iff p).2 ⟨hpE, h⟩)
      rw [if_pos ((hPp p).2 ⟨⟨hpE, haS⟩, by
        rw [d.height_eq_zero _ ht.le]; exact d.level_pos _ hpE haS⟩)]
      exact ((hin.joinedIn _ ⟨p, ⟨⟨hpE, haS⟩, hpt⟩, rfl⟩ _ hbin)).mono hinW
    · rw [if_neg fun h => hpE ((hPp p).1 h).1.1]
      exact ((hout.joinedIn _ ⟨p, ⟨⟨hpX.resolve_left hpE, hpE⟩, hpt⟩, rfl⟩ _ hbout)).mono houtW

end CapData

end Canon

end
