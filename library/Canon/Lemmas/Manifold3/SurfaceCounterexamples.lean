/-
Surfaces that meet all but one of the conditions asked of the surface of a sufficiently large
3-manifold.
-/
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Submanifold
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.Topology.MappingTorus.Presentation

/-!
# Surfaces that fail one condition

Three surfaces that have every property of a compact, connected, two-sided, properly embedded,
incompressible and boundary-incompressible surface in a 3-manifold except one.

* The standard torus `{(z, w) | ‖z‖ = 1}` of the open solid torus `ℂ × Circle` is compressible
  (`Manifold3.StandardTorus.not_isLoopContractible`); it is a torus, compact and connected, a
  proper 2-dimensional submanifold, two-sided and boundary-incompressible.
* The plane `TopManifold.coordPlane 3 2 = {x | x₂ = 0}` of `ℝ³` is not compact; it is connected,
  properly embedded, two-sided, incompressible (a retract of `ℝ³`, and none of the excluded
  surfaces, which are compact) and boundary-incompressible.
* The torus `Manifold3.OneSidedTorus.carrier e q` of the mapping torus of the reflection
  `(a, b) ↦ (a, b⁻¹)` of the torus `S¹ × S¹`, swept by the circle `b = 1` of fixed points, is
  one-sided (`Manifold3.OneSidedTorus.not_isTwoSided_carrier`): its complement in each of its
  small neighbourhoods is connected, which a bicollar forbids
  (`Manifold3.not_isTwoSidedRel_of_forall_exists_isPreconnected_diff`).  It is a torus, compact
  and connected, a proper 2-dimensional submanifold, incompressible (a retract) and
  boundary-incompressible.  The mapping torus is given by any presentation `q`, with coordinates
  `e : S¹ × S¹ ≃ₜ X` of the fibre.
-/

open Set Topology Metric TopManifold

namespace Manifold3

namespace StandardTorus

/-- The standard torus is the image of the torus `S¹ × S¹` under the middle level of the product
neighbourhood `((u, w), t) ↦ (exp t * u, w)`. -/
theorem exists_collar_range :
    ∃ c : (Circle × Circle) × ℝ → ℂ × Circle, IsOpenEmbedding c ∧
      (range fun y => c (y, 0)) = {p : ℂ × Circle | ‖p.1‖ = 1} := by
  obtain ⟨c, hc, himage⟩ := exists_collar
  refine ⟨c, hc, ?_⟩
  rw [← himage]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y, 0), rfl, rfl⟩
  · rintro ⟨⟨y, t⟩, ht, rfl⟩
    have ht' : t = 0 := ht
    exact ⟨y, by rw [ht']⟩

/-- The standard torus is compact. -/
theorem isCompact : IsCompact {p : ℂ × Circle | ‖p.1‖ = 1} := by
  obtain ⟨c, hc, hrange⟩ := exists_collar_range
  rw [← hrange]
  exact isCompact_range (hc.continuous.comp (by fun_prop))

/-- The standard torus is connected. -/
theorem isConnected : IsConnected {p : ℂ × Circle | ‖p.1‖ = 1} := by
  obtain ⟨c, hc, hrange⟩ := exists_collar_range
  rw [← hrange]
  exact isConnected_range (hc.continuous.comp (by fun_prop))

/-- The standard torus is a proper 2-dimensional submanifold of the open solid torus. -/
theorem isProperSubmanifold :
    TopManifold.IsProperSubmanifold 3 2 {p : ℂ × Circle | ‖p.1‖ = 1} := by
  obtain ⟨c, hc, hrange⟩ := exists_collar_range
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    { atlas := univ
      chartAt := fun y => ((chartAt (EuclideanSpace ℝ (Fin 1)) y.1).prod
        (chartAt (EuclideanSpace ℝ (Fin 1)) y.2)).trans
          (TopManifold.euclideanAppend 1 1).toOpenPartialHomeomorph
      mem_chart_source := fun y => by simp
      chart_mem_atlas := fun _ => mem_univ _ }
  have h := TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc
    (by rw [hrange]; exact isClosed_eq (by fun_prop) continuous_const)
  rwa [hrange] at h

/-- The standard torus is homeomorphic to the torus `S¹ × S¹`. -/
theorem nonempty_homeomorph :
    Nonempty ({p : ℂ × Circle | ‖p.1‖ = 1} ≃ₜ Circle × Circle) := by
  obtain ⟨c, hc, hrange⟩ := exists_collar_range
  have hemb : IsEmbedding fun y : Circle × Circle => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  exact ⟨(Homeomorph.setCongr hrange.symm).trans hemb.toHomeomorph.symm⟩

/-- The open solid torus `ℂ × S¹` has empty boundary: every point has a chart into `ℝ³`. -/
theorem boundary_eq_empty : TopManifold.boundary 3 (ℂ × Circle) = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
    TopManifold.exists_chart_prod (k := 2) (m := 1)
      ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, mem_univ p.1⟩
      (TopManifold.exists_chart_circle p.2)

/-- The standard torus is boundary-incompressible: the open solid torus has no boundary. -/
theorem isBoundaryIncompressible : IsBoundaryIncompressible {p : ℂ × Circle | ‖p.1‖ = 1} :=
  isBoundaryIncompressible_of_boundary_eq_empty boundary_eq_empty _

/-- The standard torus is two-sided: it is the middle level of an open product neighbourhood, and
the open solid torus has no boundary. -/
theorem isTwoSided : IsTwoSided {p : ℂ × Circle | ‖p.1‖ = 1} := by
  obtain ⟨c, hc, hrange⟩ := exists_collar_range
  rw [← hrange]
  exact isTwoSided_of_isOpenEmbedding_real_of_disjoint hc (by simp [boundary_eq_empty])

end StandardTorus

namespace CoordPlane

/-- The coordinate plane of `ℝ³` is the set of vectors whose last coordinate vanishes. -/
theorem mem_iff (x : EuclideanSpace ℝ (Fin 3)) : x ∈ coordPlane 3 2 ↔ x 2 = 0 := by
  constructor
  · intro h
    exact h 2 le_rfl
  · intro h i hi
    obtain rfl : i = 2 := by
      ext
      have := i.2
      change 2 ≤ (i : ℕ) at hi
      change (i : ℕ) = 2
      omega
    exact h

/-- Removing the last coordinate of a vector of `ℝ³` gives a point of the coordinate plane. -/
theorem sub_smul_single_mem (y : EuclideanSpace ℝ (Fin 3)) :
    y - y 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ coordPlane 3 2 := by
  rw [mem_iff]
  simp

/-- The coordinate plane of `ℝ³` is not compact. -/
theorem not_isCompact : ¬ IsCompact (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro h
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h.isBounded
  have hmem : (EuclideanSpace.single 0 (|R| + 1) : EuclideanSpace ℝ (Fin 3)) ∈ coordPlane 3 2 := by
    rw [mem_iff]
    simp
  have h1 := hR _ hmem
  have h2 : ‖(EuclideanSpace.single 0 (|R| + 1) : EuclideanSpace ℝ (Fin 3))‖ = |R| + 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [h2] at h1
  linarith [le_abs_self R]

/-- The coordinate plane of `ℝ³` is connected. -/
theorem isConnected : IsConnected (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hconv : Convex ℝ (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hx y hy a b _ _ _
    rw [mem_iff] at hx hy ⊢
    simp [hx, hy]
  exact hconv.isConnected ⟨0, (mem_iff 0).2 rfl⟩

/-- The coordinate plane of `ℝ³` is closed. -/
theorem isClosed : IsClosed (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) := by
  have h : (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) = {x | x 2 = 0} := Set.ext mem_iff
  rw [h]
  exact isClosed_eq (by fun_prop) continuous_const

/-- The coordinate plane of `ℝ³` is a proper 2-dimensional submanifold: the identity is a flat
chart. -/
theorem isProperSubmanifold :
    IsProperSubmanifold 3 2 (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) :=
  ⟨by norm_num, isClosed, fun x _ => Or.inl ⟨OpenPartialHomeomorph.refl _, mem_univ x, by simp⟩⟩

/-- The map `(x, t) ↦ x + t e₂` from the product of the coordinate plane and the line onto
`ℝ³` is an embedding. -/
theorem isEmbedding_collar :
    IsEmbedding fun q : (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) × ℝ =>
      (q.1 : EuclideanSpace ℝ (Fin 3)) + q.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  let g : EuclideanSpace ℝ (Fin 3) → (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) × ℝ :=
    fun y => (⟨y - y 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), sub_smul_single_mem y⟩, y 2)
  have hg : Continuous g := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    fun_prop
  refine Function.LeftInverse.isEmbedding (f := g) ?_ hg (by fun_prop)
  rintro ⟨⟨x, hx⟩, t⟩
  have hx2 : x 2 = 0 := (mem_iff x).1 hx
  have h2 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2
      = t := by
    simp [hx2]
  refine Prod.ext (Subtype.ext ?_) h2
  change x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) -
    (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = x
  rw [h2]
  abel

/-- The map `(x, t) ↦ x + t e₂` from the product of the coordinate plane and the line to `ℝ³` is
an open embedding: it is onto. -/
theorem isOpenEmbedding_collar :
    IsOpenEmbedding fun q : (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) × ℝ =>
      (q.1 : EuclideanSpace ℝ (Fin 3)) + q.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  refine ⟨isEmbedding_collar, ?_⟩
  have hsurj : Function.Surjective fun q : (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) × ℝ =>
      (q.1 : EuclideanSpace ℝ (Fin 3)) + q.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    fun y => ⟨(⟨y - y 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), sub_smul_single_mem y⟩, y 2),
      sub_add_cancel _ _⟩
  rw [hsurj.range_eq]
  exact isOpen_univ

/-- The coordinate plane of `ℝ³` is two-sided: `ℝ³` is the product of the plane and the line,
and it has no boundary. -/
theorem isTwoSided : IsTwoSided (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hrange : (range fun x : (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) =>
      (x : EuclideanSpace ℝ (Fin 3)) + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      coordPlane 3 2 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change (x : EuclideanSpace ℝ (Fin 3)) +
        (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ coordPlane 3 2
      rw [zero_smul, add_zero]
      exact x.2
    · intro hy
      exact ⟨⟨y, hy⟩, by simp⟩
  have h := isTwoSided_of_isOpenEmbedding_real_of_disjoint isOpenEmbedding_collar
    (by simp [TopManifold.boundary_euclideanSpace])
  rwa [hrange] at h

/-- The coordinate plane of `ℝ³` is boundary-incompressible: `ℝ³` has no boundary. -/
theorem isBoundaryIncompressible :
    IsBoundaryIncompressible (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) :=
  isBoundaryIncompressible_of_boundary_eq_empty TopManifold.boundary_euclideanSpace _

/-- The boundary loop of every compressing disc of the coordinate plane of `ℝ³` is
null-homotopic in the plane: `ℝ³` retracts onto it. -/
theorem isLoopContractible :
    IsLoopContractible (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine Slice.isLoopContractible_of_retract
    (fun y => ⟨y - y 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), sub_smul_single_mem y⟩)
    (Continuous.subtype_mk (by fun_prop) _) ?_
  rintro ⟨x, hx⟩
  have hx2 : x 2 = 0 := (mem_iff x).1 hx
  refine Subtype.ext ?_
  change x - x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = x
  rw [hx2]
  simp

/-- The coordinate plane of `ℝ³` is a plane: `x ↦ x₀ + i x₁` is a homeomorphism onto `ℂ`. -/
noncomputable def homeomorphComplex :
    (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) ≃ₜ ℂ where
  toFun x := (x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I
  invFun z := ⟨z.re • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    z.im • EuclideanSpace.single (1 : Fin 3) (1 : ℝ), (mem_iff _).2 (by simp)⟩
  left_inv x := by
    have h2 : x.1 2 = 0 := (mem_iff x.1).1 x.2
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [h2]
  right_inv z := by
    apply Complex.ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The coordinate plane of `ℝ³` is incompressible: it is a properly embedded connected surface
of the 3-manifold `ℝ³`, it satisfies the loop condition, since a simple closed curve of the plane
bounds a disc, and it is not compact, whereas the sphere, the projective plane and the disc
are. -/
theorem isIncompressible :
    IsIncompressible (coordPlane 3 2 : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine (isIncompressible_iff_of_isConnected (isConnected_of_homeomorph homeomorphComplex)).2
    ⟨IsSurfaceIn.of_isProperSubmanifold TopManifold.isTopologicalManifold_euclideanSpace
      (TopManifold.isProperSubmanifold_coordPlane (by norm_num)),
    fun ⟨f⟩ => not_isCompact (isCompact_iff_compactSpace.2 f.symm.compactSpace), ?_, ?_,
    isLoopContractible.isLoopIncompressible_of_plane ⟨homeomorphComplex⟩⟩
  · rintro ⟨q, hq, -⟩
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact not_isCompact (isCompact_iff_compactSpace.2 (hq.surjective.compactSpace hq.continuous))
  · rintro ⟨⟨f⟩, -⟩
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact not_isCompact (isCompact_iff_compactSpace.2 f.symm.compactSpace)

end CoordPlane

section Bicollar

variable {M : Type*} [TopologicalSpace M]

omit [TopologicalSpace M] in
/-- A bicollar `h` of `T` meets `T` only in its middle level: `h (x, t) ∈ T` forces `t = 0`. -/
theorem eq_zero_of_bicollar_mem {T : Set M} {h : T × Icc (-1 : ℝ) 1 → M}
    (hinj : Function.Injective h) (h0 : ∀ (x : T) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x)
    {x : T} {t : Icc (-1 : ℝ) 1} (hxt : h (x, t) ∈ T) : (t : ℝ) = 0 := by
  have hz : ((⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) : ℝ) = 0 := rfl
  have h1 : h (⟨h (x, t), hxt⟩, ⟨0, by norm_num⟩) = h (x, t) := h0 ⟨h (x, t), hxt⟩ _ hz
  have h2 := congrArg Prod.snd (hinj h1)
  have h3 := congrArg (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) h2
  exact h3.symm.trans hz

/-- A non-empty subset `T` that has arbitrarily small neighbourhoods `V` with `V \ T` connected
has no bicollar neighbourhood: a bicollar would split the complement of `T` in a small
neighbourhood into the two sides `t > 0` and `t < 0`. -/
theorem not_isTwoSidedRel_of_forall_exists_isPreconnected_diff {B T : Set M} (hT : T.Nonempty)
    (hV : ∀ W ∈ 𝓝ˢ T, ∃ V ∈ 𝓝ˢ T, V ⊆ W ∧ IsPreconnected (V \ T)) : ¬ IsTwoSidedRel B T := by
  rintro ⟨h, hemb, h0, hnhds, -⟩
  obtain ⟨V, hVn, hVW, hVc⟩ := hV (range h) hnhds
  obtain ⟨x, hx⟩ := hT
  have hinj : Function.Injective h := hemb.injective
  -- the height function on the bicollar
  let e : T × Icc (-1 : ℝ) 1 ≃ₜ range h := hemb.toHomeomorph
  let g : range h → ℝ := fun y => ((e.symm y).2 : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)
  have hgh : ∀ p : T × Icc (-1 : ℝ) 1, g ⟨h p, mem_range_self p⟩ = (p.2 : ℝ) := by
    intro p
    have : e.symm ⟨h p, mem_range_self p⟩ = p := e.symm_apply_eq.2 rfl
    simp only [g, this]
  -- the part of the bicollar over `V \ T` is connected
  let A : Set (range h) := Subtype.val ⁻¹' (V \ T)
  have hA : IsPreconnected A := by
    refine (IsInducing.subtypeVal.isPreconnected_image (s := A)).1 ?_
    have : Subtype.val '' A = V \ T := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 (sdiff_subset.trans hVW)
    rw [this]
    exact hVc
  have hgA : (g '' A).OrdConnected := (hA.image g hg.continuousOn).ordConnected
  -- points of `V \ T` on both sides
  have hVx : V ∈ 𝓝 x := mem_nhdsSet_iff_forall.1 hVn x hx
  let c : ℝ → M := fun s => h (⟨x, hx⟩, projIcc (-1 : ℝ) 1 (by norm_num) s)
  have hc : Continuous c :=
    hemb.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have hc0 : c 0 = x := h0 ⟨x, hx⟩ _ (by simp [projIcc])
  have hcV : c ⁻¹' V ∈ 𝓝 (0 : ℝ) := hc.continuousAt.preimage_mem_nhds (by rw [hc0]; exact hVx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hcV
  set s : ℝ := min (ε / 2) 1 with hs
  have hs0 : 0 < s := lt_min (half_pos hε) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsε : s < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hmem : ∀ r : ℝ, |r| = s → ∃ y : range h, y ∈ A ∧ g y = r := by
    intro r hr
    have hrI : r ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hr.le.trans hs1)
    have hrV : c r ∈ V := hball (by simpa [Real.dist_eq, hr] using hsε)
    have hcr : c r = h (⟨x, hx⟩, ⟨r, hrI⟩) := by
      simp only [c, projIcc_of_mem _ hrI]
    have hrT : c r ∉ T := by
      intro hmemT
      rw [hcr] at hmemT
      have := eq_zero_of_bicollar_mem hinj h0 hmemT
      simp only at this
      rw [this, abs_zero] at hr
      exact hs0.ne hr
    refine ⟨⟨c r, hcr ▸ mem_range_self _⟩, ⟨hrV, hrT⟩, ?_⟩
    exact (congrArg g (Subtype.ext hcr)).trans (hgh (⟨x, hx⟩, ⟨r, hrI⟩))
  obtain ⟨y₁, hy₁, hg₁⟩ := hmem s (abs_of_pos hs0)
  obtain ⟨y₂, hy₂, hg₂⟩ := hmem (-s) (by rw [abs_neg, abs_of_pos hs0])
  have hzero : (0 : ℝ) ∈ g '' A :=
    hgA.out (mem_image_of_mem g hy₂) (mem_image_of_mem g hy₁)
      ⟨by rw [hg₂]; linarith, by rw [hg₁]; exact hs0.le⟩
  obtain ⟨y, hyA, hy0⟩ := hzero
  obtain ⟨p, hp⟩ := y.2
  have hy' : y = ⟨h p, mem_range_self p⟩ := Subtype.ext hp.symm
  rw [hy', hgh] at hy0
  have hpT : h p = p.1 := h0 p.1 p.2 hy0
  have : (y : M) ∈ T := by rw [← hp, hpT]; exact p.1.2
  exact hyA.2 this

end Bicollar

namespace OneSidedTorus

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}
  {e : Circle × Circle ≃ₜ X}

/-- A point of the circle has real part at most `1`, with equality only at `1`. -/
theorem circle_re_eq_one_iff (z : Circle) : (z : ℂ).re = 1 ↔ z = 1 := by
  constructor
  · intro hre
    have h1 := Circle.normSq_coe z
    rw [Complex.normSq_apply, hre] at h1
    have him : (z : ℂ).im = 0 := by nlinarith
    exact Circle.ext (Complex.ext (by simpa using hre) (by simpa using him))
  · rintro rfl
    simp

/-- The real part of a point of the circle is at most `1`. -/
theorem circle_re_le_one (z : Circle) : (z : ℂ).re ≤ 1 := by
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h1
  nlinarith [mul_self_nonneg (z : ℂ).im]

/-- The torus `S¹ × {1} × ℝ / ∼` in the mapping torus of the reflection `(a, b) ↦ (a, b⁻¹)` of the
torus `S¹ × S¹`: the image of the points whose second circle coordinate is the fixed point `1` of
the inversion.  Here `e` identifies `S¹ × S¹` with the fibre `X`, and `q` is the quotient map
from `X × ℝ`. -/
def carrier (e : Circle × Circle ≃ₜ X) (q : X × ℝ → M) : Set M :=
  q '' {p | (e.symm p.1).2 = 1}

/-- The reflection in the coordinates of `e`. -/
theorem symm_reflection_apply (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (x : X) :
    e.symm (φ x) = ((e.symm x).1, ((e.symm x).2)⁻¹) := by
  have h := hφ (e.symm x).1 (e.symm x).2
  rw [Prod.mk.eta, e.apply_symm_apply] at h
  rw [h, e.symm_apply_apply]

/-- The image of a point lies on the torus exactly when its second circle coordinate is `1`. -/
theorem apply_mem_carrier_iff (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) {p : X × ℝ} :
    q p ∈ carrier e q ↔ (e.symm p.1).2 = 1 := by
  constructor
  · rintro ⟨p', hp', hq⟩
    obtain ⟨n, rfl⟩ := h.apply_eq_iff.mp hq
    have key := MappingTorusB.apply_shift_of_invariant (φ := φ)
      (f := fun p : X × ℝ => (e.symm p.1).2 = 1) (fun a => by
        simp only [symm_reflection_apply hφ, inv_eq_one]) n p'
    exact key.mpr hp'
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- The function on the mapping torus that sends the image of `(a, b, t)` to the real part of
`b`. -/
noncomputable def height (h : MappingTorusB.IsPresentation φ q) (e : Circle × Circle ≃ₜ X) :
    M → ℝ :=
  h.desc fun p => ((e.symm p.1).2 : ℂ).re

/-- The real part of the second circle coordinate is invariant under the shifts. -/
theorem re_snd_shift (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (n : ℤ) (a : X × ℝ) :
    ((e.symm (MappingTorusB.shift φ n a).1).2 : ℂ).re = ((e.symm a.1).2 : ℂ).re :=
  MappingTorusB.apply_shift_of_invariant φ (f := fun p : X × ℝ => ((e.symm p.1).2 : ℂ).re)
    (fun a => by simp only [symm_reflection_apply hφ, Circle.coe_inv_eq_conj, Complex.conj_re]) n a

/-- The value of the height function at the image of a point. -/
theorem height_apply (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (p : X × ℝ) :
    height h e (q p) = ((e.symm p.1).2 : ℂ).re :=
  h.desc_apply (re_snd_shift hφ) p

/-- The height function is continuous. -/
theorem continuous_height (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : Continuous (height h e) :=
  h.continuous_desc (Complex.continuous_re.comp (continuous_subtype_val.comp
    (continuous_snd.comp (e.symm.continuous.comp continuous_fst)))) (re_snd_shift hφ)

/-- The height function is at most `1`. -/
theorem height_le_one (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (m : M) : height h e m ≤ 1 := by
  obtain ⟨p, rfl⟩ := h.surjective m
  rw [height_apply h hφ]
  exact circle_re_le_one _

/-- The torus is the level `1` of the height function. -/
theorem carrier_eq_preimage (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : carrier e q = height h e ⁻¹' {1} := by
  ext m
  obtain ⟨p, rfl⟩ := h.surjective m
  rw [apply_mem_carrier_iff h hφ, mem_preimage, mem_singleton_iff, height_apply h hφ,
    circle_re_eq_one_iff]

/-- The torus is closed. -/
theorem isClosed_carrier (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : IsClosed (carrier e q) := by
  rw [carrier_eq_preimage h hφ]
  exact isClosed_singleton.preimage (continuous_height h hφ)

/-- The torus is compact when the mapping torus is. -/
theorem isCompact_carrier [CompactSpace M] (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : IsCompact (carrier e q) :=
  (isClosed_carrier h hφ).isCompact

/-- The torus is the image of `S¹ × ℝ` under `(a, t) ↦ q (a, 1, t)`. -/
theorem carrier_eq_range (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) :
    carrier e q = range fun y : Circle × ℝ => q (e (y.1, 1), y.2) := by
  ext m
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨((e.symm p.1).1, p.2), ?_⟩
    have hp' : (e.symm p.1).2 = 1 := hp
    have h1 : e ((e.symm p.1).1, 1) = p.1 := by
      rw [← hp', Prod.mk.eta, e.apply_symm_apply]
    simp only [h1]
  · rintro ⟨y, rfl⟩
    rw [apply_mem_carrier_iff h hφ]
    simp

/-- The torus is connected. -/
theorem isConnected_carrier (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : IsConnected (carrier e q) := by
  rw [carrier_eq_range h hφ]
  exact isConnected_range (h.continuous.comp
    ((e.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd))

/-- Going once around the base circle along the torus returns to the same point. -/
theorem apply_add_one (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (a : Circle) (t : ℝ) :
    q (e (a, 1), t + 1) = q (e (a, 1), t) := by
  have h1 := h.apply_apply_add_one (e (a, 1)) t
  rwa [hφ, inv_one] at h1

/-- Going any whole number of times around the base circle along the torus returns to the same
point. -/
theorem apply_add_intCast (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (a : Circle) (t : ℝ) (n : ℤ) :
    q (e (a, 1), t + n) = q (e (a, 1), t) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : t + ((k + 1 : ℤ) : ℝ) = t + (k : ℤ) + 1 := by push_cast; ring
    rw [h1, apply_add_one h hφ]
    exact ih
  | pred k ih =>
    have h1 : t + ((-(k : ℤ) : ℤ) : ℝ) = t + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [← ih, h1, apply_add_one h hφ]

/-- The retraction of the mapping torus onto the torus: the image of `(a, b, t)` goes to the
image of `(a, 1, t)`. -/
noncomputable def retraction (h : MappingTorusB.IsPresentation φ q) (e : Circle × Circle ≃ₜ X) :
    M → M :=
  h.desc fun p => q (e ((e.symm p.1).1, 1), p.2)

/-- The map `(a, b, t) ↦ q (a, 1, t)` is invariant under the shifts. -/
theorem apply_fst_one_shift (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (n : ℤ) (a : X × ℝ) :
    q (e ((e.symm (MappingTorusB.shift φ n a).1).1, 1), (MappingTorusB.shift φ n a).2) =
      q (e ((e.symm a.1).1, 1), a.2) :=
  MappingTorusB.apply_shift_of_invariant φ (f := fun p : X × ℝ => q (e ((e.symm p.1).1, 1), p.2))
    (fun a => by simp only [symm_reflection_apply hφ, apply_add_one h hφ]) n a

/-- The value of the retraction at the image of a point. -/
theorem retraction_apply (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (p : X × ℝ) :
    retraction h e (q p) = q (e ((e.symm p.1).1, 1), p.2) :=
  h.desc_apply (apply_fst_one_shift h hφ) p

/-- The retraction is continuous. -/
theorem continuous_retraction (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : Continuous (retraction h e) :=
  h.continuous_desc (h.continuous.comp ((e.continuous.comp
    ((continuous_fst.comp (e.symm.continuous.comp continuous_fst)).prodMk
      continuous_const)).prodMk continuous_snd)) (apply_fst_one_shift h hφ)

/-- The retraction takes its values in the torus. -/
theorem retraction_mem_carrier (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (m : M) : retraction h e m ∈ carrier e q := by
  obtain ⟨p, rfl⟩ := h.surjective m
  rw [retraction_apply h hφ, apply_mem_carrier_iff h hφ]
  simp

/-- The retraction fixes the points of the torus. -/
theorem retraction_eq_self (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) {m : M} (hm : m ∈ carrier e q) :
    retraction h e m = m := by
  obtain ⟨p, hp, rfl⟩ := hm
  have hp' : (e.symm p.1).2 = 1 := hp
  have h1 : e ((e.symm p.1).1, 1) = p.1 := by
    rw [← hp', Prod.mk.eta, e.apply_symm_apply]
  rw [retraction_apply h hφ, h1]

/-- The torus satisfies the loop condition of incompressibility: the mapping torus retracts onto
it. -/
theorem isLoopContractible_carrier (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : IsLoopContractible (carrier e q) :=
  Slice.isLoopContractible_of_retract (fun m => ⟨retraction h e m, retraction_mem_carrier h hφ m⟩)
    ((continuous_retraction h hφ).subtype_mk _)
    fun s => Subtype.ext (retraction_eq_self h hφ s.2)

/-- The two circle coordinates of the torus: the image of `(a, b, t)` goes to
`(a, exp (2 π i t))`. -/
noncomputable def coords (h : MappingTorusB.IsPresentation φ q) (e : Circle × Circle ≃ₜ X) :
    M → Circle × Circle :=
  h.desc fun p => ((e.symm p.1).1, Circle.exp (2 * Real.pi * p.2))

/-- The map `(a, b, t) ↦ (a, exp (2 π i t))` is invariant under the shifts. -/
theorem fst_exp_shift (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (n : ℤ) (a : X × ℝ) :
    ((e.symm (MappingTorusB.shift φ n a).1).1,
        Circle.exp (2 * Real.pi * (MappingTorusB.shift φ n a).2)) =
      ((e.symm a.1).1, Circle.exp (2 * Real.pi * a.2)) :=
  MappingTorusB.apply_shift_of_invariant φ
    (f := fun p : X × ℝ => ((e.symm p.1).1, Circle.exp (2 * Real.pi * p.2)))
    (fun a => by
      simp only [symm_reflection_apply hφ, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]) n a

/-- The value of the coordinates at the image of a point. -/
theorem coords_apply (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (p : X × ℝ) :
    coords h e (q p) = ((e.symm p.1).1, Circle.exp (2 * Real.pi * p.2)) :=
  h.desc_apply (fst_exp_shift hφ) p

/-- The coordinates are continuous. -/
theorem continuous_coords (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : Continuous (coords h e) :=
  h.continuous_desc ((continuous_fst.comp (e.symm.continuous.comp continuous_fst)).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))) (fst_exp_shift hφ)

/-- The coordinates are injective on the torus. -/
theorem injOn_coords (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : InjOn (coords h e) (carrier e q) := by
  intro m hm m' hm' hmm
  rw [carrier_eq_range h hφ] at hm hm'
  obtain ⟨⟨a, t⟩, rfl⟩ := hm
  obtain ⟨⟨a', t'⟩, rfl⟩ := hm'
  simp only [coords_apply h hφ, Homeomorph.symm_apply_apply, Prod.mk.injEq] at hmm
  obtain ⟨rfl, hexp⟩ := hmm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have ht : t = t' + n := by
    have h1 : 2 * Real.pi * t = 2 * Real.pi * (t' + n) := by rw [hn]; ring
    exact mul_left_cancel₀ hpi h1
  change q (e (a, 1), t) = q (e (a, 1), t')
  rw [ht, apply_add_intCast h hφ]

/-- The coordinates map the torus onto `S¹ × S¹`. -/
theorem surjOn_coords (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : SurjOn (coords h e) (carrier e q) univ := by
  rintro ⟨a, c⟩ -
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨q (e (a, 1), (c : ℂ).arg / (2 * Real.pi)), ?_, ?_⟩
  · rw [apply_mem_carrier_iff h hφ]
    simp
  · rw [coords_apply h hφ]
    simp only [Homeomorph.symm_apply_apply, mul_div_cancel₀ _ hpi, Circle.exp_arg]

/-- The torus is a torus: it is homeomorphic to `S¹ × S¹`. -/
theorem nonempty_homeomorph_carrier [CompactSpace M] (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : Nonempty (carrier e q ≃ₜ Circle × Circle) := by
  have : CompactSpace (carrier e q) := isCompact_iff_compactSpace.1 (isCompact_carrier h hφ)
  have hbij : Function.Bijective fun m : carrier e q => coords h e m := by
    constructor
    · intro m m' hmm
      exact Subtype.ext (injOn_coords h hφ m.2 m'.2 hmm)
    · intro y
      obtain ⟨m, hm, rfl⟩ := surjOn_coords h hφ (mem_univ y)
      exact ⟨⟨m, hm⟩, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    ((continuous_coords h hφ).comp continuous_subtype_val)⟩

/-- The torus is incompressible, when the mapping torus is a 3-manifold. -/
theorem isIncompressible_carrier [CompactSpace M] (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (hM : TopManifold.IsTopologicalManifold 3 M) :
    IsIncompressible (carrier e q) :=
  (isLoopContractible_carrier h hφ).isIncompressible_of_torus hM
    (nonempty_homeomorph_carrier h hφ)

/-- The torus is boundary-incompressible when the mapping torus has no boundary. -/
theorem isBoundaryIncompressible_carrier (hM : TopManifold.boundary 3 M = ∅) :
    IsBoundaryIncompressible (carrier e q) :=
  isBoundaryIncompressible_of_boundary_eq_empty hM _

/-- The coordinates `(a, b, t) ↦ ((a, t), b)` of `X × ℝ`, in which the plane `b = 1` is a
slice of a product. -/
noncomputable def sliceCoord (e : Circle × Circle ≃ₜ X) : X × ℝ ≃ₜ (Circle × ℝ) × Circle where
  toFun p := (((e.symm p.1).1, p.2), (e.symm p.1).2)
  invFun y := (e (y.1.1, y.2), y.1.2)
  left_inv p := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The plane `b = 1` of `X × ℝ` is a proper submanifold of dimension two. -/
theorem isProperSubmanifold_plane (e : Circle × Circle ≃ₜ X) :
    IsProperSubmanifold 3 2 {p : X × ℝ | (e.symm p.1).2 = 1} := by
  have h1 : IsProperSubmanifold 3 2 (univ ×ˢ {(1 : Circle)} : Set ((Circle × ℝ) × Circle)) :=
    isProperSubmanifold_prod_singleton (k := 2) (m := 1)
      (fun y => exists_chart_prod (k := 1) (m := 1) (exists_chart_circle y.1)
        ⟨realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩)
      (exists_chart_circle 1)
  have h2 := h1.image_homeomorph (sliceCoord e).symm
  have h3 : (sliceCoord e).symm '' (univ ×ˢ {(1 : Circle)}) =
      {p : X × ℝ | (e.symm p.1).2 = 1} := by
    rw [(sliceCoord e).symm.image_eq_preimage_symm, Homeomorph.symm_symm]
    ext p
    simp [sliceCoord]
  rwa [h3] at h2

/-- The torus is a properly embedded surface of the mapping torus. -/
theorem isProperSubmanifold_carrier (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : IsProperSubmanifold 3 2 (carrier e q) := by
  refine ⟨by norm_num, isClosed_carrier h hφ, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨f, hpf, hqf⟩ := h.isLocalHomeomorph p
  have hfp : f.symm (q p) = p := by
    rw [hqf]
    exact f.left_inv hpf
  have hsource : q p ∈ f.symm.source := by
    rw [hqf]
    exact f.map_source hpf
  have hS : ∀ y ∈ f.symm.source, y ∈ carrier e q ↔ f.symm y ∈ {p : X × ℝ | (e.symm p.1).2 = 1} := by
    intro y hy
    have hy' : q (f.symm y) = y := by
      rw [hqf]
      exact f.right_inv hy
    rw [← hy', apply_mem_carrier_iff h hφ, hy']
    rfl
  rcases (isProperSubmanifold_plane e).2.2 p hp with h1 | h1
  · exact Or.inl (HasFlatChartAt.of_openPartialHomeomorph f.symm hsource hS (by rwa [hfp]))
  · exact Or.inr (HasBoundaryChartAt.of_openPartialHomeomorph f.symm hsource hS (by rwa [hfp]))

/-- A point of the circle with nonnegative imaginary part is recovered from its real part. -/
theorem exp_arccos_re (z : Circle) (hz : 0 ≤ (z : ℂ).im) :
    Circle.exp (Real.arccos (z : ℂ).re) = z := by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hn
  have h1 : -1 ≤ (z : ℂ).re := by nlinarith [mul_self_nonneg (z : ℂ).im]
  have h2 : (z : ℂ).re ≤ 1 := by nlinarith [mul_self_nonneg (z : ℂ).im]
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos h1 h2]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arccos,
      show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by nlinarith, Real.sqrt_sq hz]

/-- The part of the mapping torus where the height lies strictly between `c` and `1` is the image
of the connected set `S¹ × (c, 1) × ℝ` under `(a, x, t) ↦ q (a, exp (i arccos x), t)`: the
reflection exchanges the two arcs of the circle with a given real part. -/
theorem preimage_Ioo_eq_image (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) {c : ℝ} (hc : -1 ≤ c) :
    height h e ⁻¹' Ioo c 1 =
      (fun y : Circle × ℝ × ℝ => q (e (y.1, Circle.exp (Real.arccos y.2.1)), y.2.2)) ''
        (univ ×ˢ (Ioo c 1 ×ˢ univ)) := by
  ext m
  constructor
  · intro hm
    obtain ⟨p, rfl⟩ := h.surjective m
    have hm' : ((e.symm p.1).2 : ℂ).re ∈ Ioo c 1 := by
      rw [← height_apply h hφ]
      exact hm
    rcases le_or_gt 0 ((e.symm p.1).2 : ℂ).im with him | him
    · refine ⟨((e.symm p.1).1, ((e.symm p.1).2 : ℂ).re, p.2), ⟨mem_univ _, hm', mem_univ _⟩, ?_⟩
      simp only [exp_arccos_re _ him, Prod.mk.eta, e.apply_symm_apply]
    · refine ⟨((e.symm p.1).1, ((e.symm p.1).2 : ℂ).re, p.2 + 1),
        ⟨mem_univ _, hm', mem_univ _⟩, ?_⟩
      have h1 : Circle.exp (Real.arccos ((e.symm p.1).2 : ℂ).re) = ((e.symm p.1).2)⁻¹ := by
        have h2 := exp_arccos_re ((e.symm p.1).2)⁻¹ (by
          rw [Circle.coe_inv_eq_conj, Complex.conj_im]
          linarith)
        rwa [Circle.coe_inv_eq_conj, Complex.conj_re] at h2
      have h3 := h.apply_apply_add_one p.1 p.2
      have h4 : φ p.1 = e ((e.symm p.1).1, ((e.symm p.1).2)⁻¹) := by
        rw [← hφ, Prod.mk.eta, e.apply_symm_apply]
      simp only [h1, ← h4, h3]
  · rintro ⟨⟨a, x, t⟩, ⟨-, hx, -⟩, rfl⟩
    have hx' : x ∈ Ioo c 1 := hx
    rw [mem_preimage, height_apply h hφ]
    simp only [Homeomorph.symm_apply_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [Real.cos_arccos (by linarith [hx'.1]) hx'.2.le]
    exact hx'

/-- The part of the mapping torus where the height lies strictly between `c` and `1` is
connected. -/
theorem isPreconnected_preimage_Ioo (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) {c : ℝ} (hc : -1 ≤ c) :
    IsPreconnected (height h e ⁻¹' Ioo c 1) := by
  rw [preimage_Ioo_eq_image h hφ hc]
  refine (isPreconnected_univ.prod (isPreconnected_Ioo.prod isPreconnected_univ)).image _ ?_
  refine Continuous.continuousOn (h.continuous.comp ((e.continuous.comp
    (continuous_fst.prodMk (Circle.exp.continuous.comp (Real.continuous_arccos.comp
      (continuous_fst.comp continuous_snd))))).prodMk (continuous_snd.comp continuous_snd)))

/-- Every neighbourhood of the torus contains one of the neighbourhoods `{height > c}` with
`0 ≤ c < 1`. -/
theorem exists_preimage_Ioi_subset [CompactSpace M] (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) {W : Set M} (hW : W ∈ 𝓝ˢ (carrier e q)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ height h e ⁻¹' Ioi c ⊆ W := by
  obtain ⟨U, hU, hTU, hUW⟩ := mem_nhdsSet_iff_exists.1 hW
  by_cases hne : (Uᶜ).Nonempty
  · obtain ⟨k, hk, hmax⟩ := hU.isClosed_compl.isCompact.exists_isMaxOn hne
      (continuous_height h hφ).continuousOn
    have hk1 : height h e k < 1 := by
      refine lt_of_le_of_ne (height_le_one h hφ k) fun h1 => hk (hTU ?_)
      rw [carrier_eq_preimage h hφ]
      exact h1
    refine ⟨max (height h e k) 0, le_max_right _ _, max_lt hk1 one_pos, fun m hm => hUW ?_⟩
    by_contra hmU
    have h1 : height h e m ≤ height h e k := hmax hmU
    have h2 : max (height h e k) 0 < height h e m := hm
    exact absurd (lt_of_le_of_lt (le_max_left _ _) h2) (not_lt.2 h1)
  · refine ⟨0, le_rfl, one_pos, fun m _ => hUW ?_⟩
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    rw [hne]
    exact mem_univ m

/-- The torus is one-sided: it has no bicollar neighbourhood, because its complement in each of
its neighbourhoods `{height > c}` is connected. -/
theorem not_isTwoSidedRel_carrier [CompactSpace M] (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) (B : Set M) : ¬ IsTwoSidedRel B (carrier e q) := by
  refine not_isTwoSidedRel_of_forall_exists_isPreconnected_diff ⟨q (e (1, 1), 0), ?_⟩
    fun W hW => ?_
  · rw [apply_mem_carrier_iff h hφ]
    simp
  · obtain ⟨c, hc0, hc1, hcW⟩ := exists_preimage_Ioi_subset h hφ hW
    refine ⟨height h e ⁻¹' Ioi c, ?_, hcW, ?_⟩
    · rw [(isOpen_Ioi.preimage (continuous_height h hφ)).mem_nhdsSet, carrier_eq_preimage h hφ]
      intro m hm
      have h1 : height h e m = 1 := hm
      change c < height h e m
      rw [h1]
      exact hc1
    · have h1 : height h e ⁻¹' Ioi c \ carrier e q = height h e ⁻¹' Ioo c 1 := by
        rw [carrier_eq_preimage h hφ]
        ext m
        simp only [mem_sdiff, mem_preimage, mem_Ioi, mem_singleton_iff, mem_Ioo]
        constructor
        · rintro ⟨h2, h3⟩
          exact ⟨h2, lt_of_le_of_ne (height_le_one h hφ m) h3⟩
        · rintro ⟨h2, h3⟩
          exact ⟨h2, h3.ne⟩
      rw [h1]
      exact isPreconnected_preimage_Ioo h hφ (by linarith)

/-- The torus is not two-sided in the mapping torus of the reflection. -/
theorem not_isTwoSided_carrier [CompactSpace M] (h : MappingTorusB.IsPresentation φ q)
    (hφ : ∀ a b, φ (e (a, b)) = e (a, b⁻¹)) : ¬ IsTwoSided (carrier e q) :=
  not_isTwoSidedRel_carrier h hφ _

end OneSidedTorus

end Manifold3
