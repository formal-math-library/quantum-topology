/-
A punctured bordered surface without boundary is a surface of finite type.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.Surface.PuncturedBoundary
import Canon.Lemmas.Surface.PuncturedBoundaryFinite
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Surface.FiniteType
import Canon.Surface.PuncturedBordered
import Canon.Lemmas.Surface.PuncturedBorderedType.Basic

/-!
# Punctured bordered surfaces without boundary are of finite type

A punctured bordered surface (`Surface.IsPuncturedBordered`) is a compact oriented surface `K`
minus a finite set `P` of points which meets every boundary component of `K`.  If the punctured
surface has no boundary, then `K` has none: its boundary would lie in `P`, and a non-empty
boundary is infinite.  So `K` is a closed oriented surface, each of its finitely many components
is a closed surface of some genus, by the classification of the two-dimensional bordisms
(`BordismB.isTyped`), and the punctured surface is of finite type (`Surface.IsFiniteType`): each
of its components is a component of `K` minus the points of `P` in it.

## Main results

* `Surface.infinite_boundary_of_mem`: the boundary of a surface charted over the closed
  half-plane is infinite as soon as it has a point.
* `Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty`: every component of a compact
  Hausdorff oriented smooth surface without boundary is a closed surface of some genus.
* `Surface.isFiniteType_of_isOpenEmbedding`: the complement of a finite set in such a surface is
  a surface of finite type.
* `Surface.IsPuncturedBordered.isFiniteType`,
  `Surface.IsPuncturedBordered.isFiniteType_interior`: a punctured bordered surface without
  boundary is a surface of finite type, and so is its interior.
-/

open Set Topology Metric

open scoped Manifold ContDiff

universe u

namespace Surface

section Boundary

variable {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- The boundary of a surface charted over the closed half-plane is infinite as soon as it has a
point: a chart at a boundary point carries a segment of the bounding line of the half-plane into
the boundary. -/
theorem infinite_boundary_of_mem {y : K} (hy : y ∈ (𝓡∂ 2).boundary K) :
    ((𝓡∂ 2).boundary K).Infinite := by
  set Φ := chartAt (EuclideanHalfSpace 2) y with hΦ
  have hys : y ∈ Φ.source := mem_chart_source _ y
  have hy0 : (Φ y).1 0 = 0 := (mem_boundary_iff_chart Φ hys).1 hy
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 Φ.open_target
  have hyV : (Φ y).1 ∈ V := by
    have : Φ y ∈ Subtype.val ⁻¹' V := hVeq ▸ Φ.map_source hys
    exact this
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV _ hyV
  -- the points of the bounding line near `Φ y`
  have hmem : ∀ t : ℝ, 0 ≤ ((Φ y).1 + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
    intro t
    simp [hy0]
  let γ : ℝ → EuclideanHalfSpace 2 := fun t =>
    ⟨(Φ y).1 + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), hmem t⟩
  have hγ0 : ∀ t, (γ t).1 0 = 0 := fun t => by simp [γ, hy0]
  have hγ1 : ∀ t, (γ t).1 1 = (Φ y).1 1 + t := fun t => by simp [γ]
  have hγt : ∀ t ∈ Ioo (-ε) ε, γ t ∈ Φ.target := by
    intro t ht
    have hball : (γ t).1 ∈ ball (Φ y).1 ε := by
      rw [mem_ball, dist_eq_norm]
      have : (γ t).1 - (Φ y).1 = t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        simp [γ]
      have h1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      rw [this, norm_smul, h1, mul_one, Real.norm_eq_abs]
      exact abs_lt.2 ht
    have : γ t ∈ Subtype.val ⁻¹' V := hεV hball
    rwa [hVeq] at this
  have hinj : InjOn (fun t => Φ.symm (γ t)) (Ioo (-ε) ε) := by
    intro t ht s hs hts
    have h1 : γ t = γ s := Φ.symm.injOn (hγt t ht) (hγt s hs) hts
    have h2 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h1
    simp only [hγ1] at h2
    linarith
  refine ((Ioo_infinite (by linarith : -ε < ε)).image hinj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  have htt := hγt t ht
  rw [mem_boundary_iff_chart Φ (Φ.map_target htt), Φ.right_inv htt]
  exact hγ0 t

end Boundary

section Closed

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]

/-- **A closed oriented surface minus finitely many points is of finite type.**  Let `K` be a
compact Hausdorff oriented smooth surface without boundary and `P` a finite subset of `K`.  A
space `X` with an open embedding into `K` whose image is the complement of `P` is a surface of
finite type: it has finitely many components, and each of them is a component of `K`, a closed
surface of some genus, minus the points of `P` in it. -/
theorem isFiniteType_of_isOpenEmbedding (oK : Manifold.Orientation (𝓡∂ 2) K)
    (hK : (𝓡∂ 2).boundary K = ∅) {P : Set K} (hP : P.Finite) {X : Type*} [TopologicalSpace X]
    {j : X → K} (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) : IsFiniteType X := by
  refine ⟨?_, fun x => ?_⟩
  · -- finitely many components
    have hfin : Finite (range (connectedComponent : X → Set X)) :=
      (finite_range_connectedComponent hP hj hr).to_subtype
    refine Finite.of_surjective
      (fun s : range (connectedComponent : X → Set X) =>
        (ConnectedComponents.mk (Classical.choose s.2) : ConnectedComponents X)) fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨⟨connectedComponent x, x, rfl⟩, ConnectedComponents.coe_eq_coe.2
      (Classical.choose_spec (⟨x, rfl⟩ : connectedComponent x ∈ range connectedComponent))⟩
  · -- the component of `x` is the component of `j x` in `K` minus the points of `P`
    obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK hK (j x)
    let P' : Set ↥(connectedComponent (j x)) := Subtype.val ⁻¹' P
    have hP' : P'.Finite := hP.preimage Subtype.val_injective.injOn
    have htype : IsOfType ↥(P'ᶜ) g 0 P'.ncard := hg.compl_of_closed hP'
    have hconn : ConnectedSpace ↥(P'ᶜ) := htype.connectedSpace
    -- the component minus the points of `P`, as a subset of `K`
    let h₁ : ↥(P'ᶜ) ≃ₜ ↥(connectedComponent (j x) ∩ Pᶜ) :=
      { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, w.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have hpre : IsPreconnected (connectedComponent (j x) ∩ Pᶜ) := by
      have h2 : ConnectedSpace ↥(connectedComponent (j x) ∩ Pᶜ) :=
        h₁.surjective.connectedSpace h₁.continuous
      exact (isConnected_iff_connectedSpace.2 h2).isPreconnected
    have hxP : j x ∈ Pᶜ := hr ▸ mem_range_self x
    have himg : j '' connectedComponent x = connectedComponent (j x) ∩ Pᶜ := by
      refine Subset.antisymm (subset_inter (hj.continuous.image_connectedComponent_subset x) ?_)
        fun z hz => ?_
      · rw [← hr]
        exact image_subset_range _ _
      · have hsub : connectedComponent (j x) ∩ Pᶜ ⊆ range j := hr ▸ inter_subset_right
        have hpre' : IsPreconnected (j ⁻¹' (connectedComponent (j x) ∩ Pᶜ)) := by
          rw [← hj.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
          exact hpre
        have hx : x ∈ j ⁻¹' (connectedComponent (j x) ∩ Pᶜ) := ⟨mem_connectedComponent, hxP⟩
        obtain ⟨w, rfl⟩ := hsub hz
        exact ⟨w, hpre'.subset_connectedComponent hx hz, rfl⟩
    exact ⟨g, P'.ncard, htype.of_homeomorph (h₁.trans ((Homeomorph.setCongr himg.symm).trans
      (hj.isEmbedding.homeomorphImage (connectedComponent x)).symm))⟩

end Closed

section PuncturedBordered

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A punctured bordered surface without boundary is a closed oriented surface minus a finite
set of points: the compact surface of which it is the complement of a finite set has no
boundary, since its boundary would lie in the finite set. -/
theorem IsPuncturedBordered.exists_isOpenEmbedding_of_boundary_eq_empty
    (hS : IsPuncturedBordered o) (hS' : (𝓡∂ 2).boundary S = ∅) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : Manifold.Orientation (𝓡∂ 2) K) (P : Set K) (j : S → K),
      CompactSpace K ∧ T2Space K ∧ (𝓡∂ 2).boundary K = ∅ ∧ P.Finite ∧ IsOpenEmbedding j ∧
        range j = Pᶜ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨K, _, _, _, oK, P, U, e, hcomp, ht2, hP, -, -, hU, -⟩ := hS
  have hj : IsOpenEmbedding (fun x => (e x : K)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  have hr : range (fun x => (e x : K)) = Pᶜ := by
    rw [← hU]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).2
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, by simp⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, oK, P, fun x => (e x : K), hcomp, ht2,
    ?_, hP, hj, hr⟩
  -- the boundary of `K` lies in `P`, so it is finite, hence empty
  have hUb : (𝓡∂ 2).boundary ↥U = ∅ := by
    rw [← e.image_boundary hn, hS', image_empty]
  have hsub : (𝓡∂ 2).boundary K ⊆ P := by
    intro z hz
    by_contra hzP
    have hzU : z ∈ U := by
      show z ∈ (U : Set K)
      rw [hU]
      exact hzP
    have : (⟨z, hzU⟩ : U) ∈ (𝓡∂ 2).boundary ↥U := by
      rw [ModelWithCorners.boundary_open]
      exact hz
    rw [hUb] at this
    exact this
  by_contra hne
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
  exact infinite_boundary_of_mem hz (hP.subset hsub)

/-- **A punctured bordered surface without boundary is of finite type.**  If the punctured
bordered surface `S` has no boundary, then it has finitely many connected components, and each
of them is a closed orientable surface of some genus with finitely many points removed. -/
theorem IsPuncturedBordered.isFiniteType (hS : IsPuncturedBordered o)
    (hS' : (𝓡∂ 2).boundary S = ∅) : IsFiniteType S := by
  obtain ⟨K, _, _, _, oK, P, j, _, _, hK, hP, hj, hr⟩ :=
    hS.exists_isOpenEmbedding_of_boundary_eq_empty hS'
  exact isFiniteType_of_isOpenEmbedding oK hK hP hj hr

/-- The interior of a punctured bordered surface without boundary, which is the whole surface,
is a surface of finite type. -/
theorem IsPuncturedBordered.isFiniteType_interior (hS : IsPuncturedBordered o)
    (hS' : (𝓡∂ 2).boundary S = ∅) : IsFiniteType ↥((𝓡∂ 2).interior S) := by
  obtain ⟨K, _, _, _, oK, P, j, _, _, hK, hP, hj, hr⟩ :=
    hS.exists_isOpenEmbedding_of_boundary_eq_empty hS'
  have huniv : (𝓡∂ 2).interior S = univ := by
    rw [← ModelWithCorners.compl_boundary, hS', compl_empty]
  have hopen : IsOpen ((𝓡∂ 2).interior S) := huniv ▸ isOpen_univ
  refine isFiniteType_of_isOpenEmbedding oK hK hP
    (hj.comp hopen.isOpenEmbedding_subtypeVal) ?_
  rw [range_comp, Subtype.range_coe, huniv, image_univ, hr]

end PuncturedBordered

end Surface
