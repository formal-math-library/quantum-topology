import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Links3.Proofs.Manifold3.ProperSurface
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Canon.Topology.ThreeManifold.NonSeparatingSurface

/-!
# Surfaces in 3-manifolds

Some proofs about surfaces in 3-manifolds use the notions of the namespace `Port`. In a 3-manifold
they agree with the official ones.

## Main results

* `Published3.Links.PortedSurfaces.boundsBall_iff`: the subsets that bound a ball.
* `Published3.Links.PortedSurfaces.isSurfaceIn_iff`: the properly embedded surfaces.
* `Published3.Links.PortedSurfaces.isBoundaryIncompressible_iff`: the boundary incompressible
  surfaces.
-/

open Set Metric Topology
open scoped Manifold

namespace Published3.Links.PortedSurfaces

section Topological

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- **Balls.** In a 3-manifold, possibly with boundary, a subset bounds a ball in the sense of the
proofs exactly when it does in the official sense, which asks that the inside of the ball be open:
by invariance of domain it always is. -/
theorem boundsBall_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Port.BoundsBall S ↔ Manifold3.BoundsBall S := by
  refine ⟨fun ⟨f, hf, hS⟩ => ⟨f, hf, ?_, hS⟩, fun ⟨f, hf, _, hS⟩ => ⟨f, hf, hS⟩⟩
  let g : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    f (inclusion ball_subset_closedBall (Homeomorph.unitBall v))
  have hg : Continuous g := hf.continuous.comp
    ((continuous_inclusion ball_subset_closedBall).comp Homeomorph.unitBall.continuous)
  have hi : Function.Injective g := hf.injective.comp
    ((inclusion_injective ball_subset_closedBall).comp Homeomorph.unitBall.injective)
  have hr : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} = g '' univ := by
    rw [image_univ]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Homeomorph.unitBall.symm ⟨x, mem_ball_zero_iff.2 hx⟩, ?_⟩
      simp only [g, Homeomorph.apply_symm_apply, inclusion_mk]
    · rintro ⟨v, rfl⟩
      refine ⟨inclusion ball_subset_closedBall (Homeomorph.unitBall v), ?_, rfl⟩
      exact mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
  rw [hr]
  exact (Canon.isOpen_image_and_subset_manifoldInterior hM.toOther isOpen_univ hg.continuousOn
    hi.injOn).1

/-- The properly embedded surfaces of the proofs are those of `Canon.IsProperlyEmbeddedSurface`. -/
theorem isProperlyEmbeddedSurface_iff_canon :
    Port.IsProperlyEmbeddedSurface S ↔ Canon.IsProperlyEmbeddedSurface S :=
  ⟨fun h => ⟨h.isClosed, ⟨h.isSurface.t2Space, h.isSurface.secondCountable,
      h.isSurface.exists_chart⟩, h.boundary_eq, h.isLocallyBicollared⟩,
    fun h => ⟨h.isClosed, ⟨h.isSurface.t2Space, h.isSurface.secondCountable,
      h.isSurface.exists_chart⟩, h.boundary_eq, h.isLocallyBicollared⟩⟩

/-- **Boundary incompressible surfaces.** In a 3-manifold, possibly with boundary, the boundary
incompressible surfaces of the proofs are the proper surfaces that are boundary incompressible in
the official sense. -/
theorem isBoundaryIncompressible_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Port.IsBoundaryIncompressible S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ Manifold3.IsBoundaryIncompressible S := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  have hb : Port.manifoldBoundary 3 M = TopManifold.boundary 3 M := hM.boundary_eq_other.symm
  have hs (h : Port.IsProperlyEmbeddedSurface S) :
      Port.manifoldBoundary 2 S = TopManifold.boundary 2 S :=
    (TopManifold.boundary_eq_other_of_other
      (isProperlyEmbeddedSurface_iff_canon.1 h).isSurface).symm
  have hp : Port.IsProperlyEmbeddedSurface S ↔ TopManifold.IsProperSubmanifold 3 2 S :=
    isProperlyEmbeddedSurface_iff_canon.trans isProperlyEmbeddedSurface_iff
  constructor
  · intro h
    refine ⟨hp.1 h.properlyEmbedded, Manifold3.isBoundaryIncompressible_iff_forall_path.2 ?_⟩
    rintro x y α hα hx hy ⟨β, hβ, hαβ⟩
    rw [← hs h.properlyEmbedded] at hx hy ⊢
    exact h.exists_boundary_path x y hx hy α hα.injective
      ⟨β, fun t => hb ▸ hβ (mem_range_self t), hαβ⟩
  · rintro ⟨h, hi⟩
    refine ⟨hp.2 h, fun x y hx hy α hα ⟨β, hβ, hαβ⟩ => ?_⟩
    rw [hs (hp.2 h)] at hx hy ⊢
    exact hi.exists_homotopic_of_injective α hα hx hy
      ⟨β, by rintro _ ⟨t, rfl⟩; exact hb ▸ hβ t, hαβ⟩

end Topological

/-- **Properly embedded surfaces.** A map `f` from a surface `F` to a 3-manifold `M` is a surface in
`M` in the official sense exactly when `F` is nonempty, compact and orientable, `f` is an embedding,
and the image of `f` is a properly embedded surface in the sense of the proofs. -/
theorem isSurfaceIn_iff {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) 1 F] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) 1 M] (f : C(F, M)) :
    f.IsSurfaceIn ↔ (Nonempty F ∧ CompactSpace F ∧ Manifold.IsOrientableB (𝓡∂ 2) F) ∧
      IsEmbedding f ∧ Port.IsProperlyEmbeddedSurface (range f) := by
  have hb (hf : IsEmbedding f) :
      Subtype.val '' Port.manifoldBoundary 2 (range f) = f '' (𝓡∂ 2).boundary F := by
    rw [← Port.image_manifoldBoundary hf.toHomeomorph, image_image,
      Port.manifoldBoundary_eq_boundary]
    rfl
  constructor
  · intro h
    have hf := h.isClosedEmbedding.isEmbedding
    have : T2Space F := hf.t2Space
    have : SecondCountableTopology F := hf.isInducing.secondCountableTopology
    refine ⟨⟨h.nonempty, h.compactSpace, h.isOrientable⟩, hf, h.isClosedEmbedding.isClosed_range,
      Port.isTopologicalManifoldWithBoundary_of_chartedSpace.of_homeomorph hf.toHomeomorph, ?_,
      fun x => ?_⟩
    · rw [hb hf, ← h.preimage_boundary, image_preimage_eq_inter_range, inter_comm,
        Port.manifoldBoundary_eq_boundary]
    · let e := hf.toHomeomorph.symm
      obtain ⟨U, hU, hxU, C, hC, hC0, -⟩ := h.locallyBicollared (e x)
      let e' : (e ⁻¹' U) ≃ₜ U := e.subtype fun _ => Iff.rfl
      refine ⟨e ⁻¹' U, hU.preimage e.continuous, hxU, fun p => C (e' p.1, p.2),
        hC.comp (e'.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal), fun u => ?_⟩
      exact (hC0 (e' u)).trans (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply u.1))
  · rintro ⟨⟨h1, h2, h3⟩, hf, h⟩
    refine ⟨h1, h2, h3, ⟨hf, h.isClosed⟩, fun x => ?_, ?_⟩
    · let e := hf.toHomeomorph
      obtain ⟨U, hU, hxU, c, hc, hc0⟩ := h.isLocallyBicollared (e x)
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
      -- near `(x, 0)` the bicollar stays in an open set that meets the surface in `U` only
      obtain ⟨V, T, hV, hT, hxV, h0T, hVT⟩ := isOpen_prod_iff.1 (hW.preimage hc.continuous)
        ⟨e x, hxU⟩ ⟨0, by simp⟩ (by
          rw [mem_preimage, hc0]
          exact hxU)
      obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap
        T hT) 0 ⟨_, h0T, rfl⟩
      let g := OpenPartialHomeomorph.univBall (0 : ℝ) ε
      have hg : IsOpenEmbedding g := g.isOpenEmbedding (by simp [g])
      have hgT (t : ℝ) : g t ∈ Subtype.val '' T := by
        refine hεT ?_
        rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hε]
        exact g.map_source (by simp [g])
      have hgI (t : ℝ) : g t ∈ Ioo (-1 : ℝ) 1 := Subtype.coe_image_subset _ _ (hgT t)
      let k : ℝ → Ioo (-1 : ℝ) 1 := fun t => ⟨g t, hgI t⟩
      have hk : IsOpenEmbedding k := .of_comp k isOpen_Ioo.isOpenEmbedding_subtypeVal hg
      have hk0 : k 0 = ⟨0, by simp⟩ := Subtype.ext (by simp [k, g])
      have hkT (t : ℝ) : k t ∈ T := by
        obtain ⟨s, hs, hst⟩ := hgT t
        rwa [show k t = s from Subtype.ext hst.symm]
      let V' : Set F := e ⁻¹' (Subtype.val '' V)
      have hV' : IsOpen V' :=
        (hU.isOpenEmbedding_subtypeVal.isOpenMap V hV).preimage e.continuous
      let a : V' → Subtype.val ⁻¹' W := fun y => ⟨e y, Subtype.coe_image_subset _ _ y.2⟩
      have ha : IsOpenEmbedding a := .of_comp a hU.isOpenEmbedding_subtypeVal
        (e.isOpenEmbedding.comp hV'.isOpenEmbedding_subtypeVal)
      have haV (y : V') : a y ∈ V := by
        obtain ⟨s, hs, hsy⟩ := y.2
        rwa [show a y = s from Subtype.ext hsy.symm]
      have hC := hc.comp (ha.prodMap hk)
      refine ⟨V', hV', ⟨_, hxV, rfl⟩, ⟨_, hC.continuous⟩, hC, fun y => ?_, fun p hp => ?_⟩
      · show c (a y, k 0) = f y
        rw [hk0, hc0]
        rfl
      · have hpW : c (a p.1, k p.2) ∈ W := hVT ⟨haV p.1, hkT p.2⟩
        have := hc.injective (hc0 ⟨⟨_, hp⟩, hpW⟩)
        exact (hk.injective (hk0.trans (congrArg Prod.snd this))).symm
    · have h' := h.boundary_eq
      rw [hb hf, Port.manifoldBoundary_eq_boundary, inter_comm, ← image_preimage_eq_inter_range]
        at h'
      exact (hf.injective.image_injective h').symm

end Published3.Links.PortedSurfaces
