import Canon.Lemmas.Port.Manifold.Hierarchy.CutHomeomorph
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.Lemmas.Port.Manifold.ThreeSurface.LevelTopology
import Canon.Lemmas.Port.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Lemmas.Port.Topology.BallExhaustion.Sides
import Canon.Lemmas.Port.Topology.BallExhaustion.SurfaceCover

/-!
# The walls of a surface

The components of a surface with a slab are collared walls, and what is left off their slabs is
the manifold off the open unit slab. When the surface is π₁-injective and each component has edge
or an infinite fundamental group, the walls have injecting fundamental groups and universal covers
exhausted by discs.

## Main results

* `Port.CutFrame.exists_walls`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Port

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

namespace CutFrame

variable (D : CutFrame S)

/-- The components of a π₁-injective surface, each with edge or with infinite fundamental group,
are walls as the step of a hierarchy wants them. -/
theorem exists_walls (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hbd : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty ∨
      ∀ y : connectedComponentIn S x, Infinite (FundamentalGroup (connectedComponentIn S x) y)) :
    ∃ (ι : Type u) (𝒲 : CollaredWalls ι M), 𝒲.core ∅ = D.cutCore ∧
      ∀ i, LocallyPathConnectedSpace (𝒲.wall i) ∧
        (∀ (a : 𝒲.wall i) (γ : Path a a),
          (γ.map continuous_subtype_val).Homotopic (Path.refl (a : M)) →
            γ.Homotopic (Path.refl a)) ∧
        ∃ (V : Type u) (_ : TopologicalSpace V) (q : V → 𝒲.wall i),
          IsUniversalCover q ∧ IsBallExhausted 2 (univ : Set V) := by
  let ι := ↥(connectedComponentIn S '' S)
  have : Finite ι := hS.finite_components.to_subtype
  have hsub : ∀ C : ι, (C : Set M) ⊆ S := fun ⟨_, x, hx, rfl⟩ => connectedComponentIn_subset S x
  have hcc : ∀ (C : ι) {y : M}, y ∈ (C : Set M) → (C : Set M) = connectedComponentIn S y :=
    fun ⟨_, x, hx, rfl⟩ y hy => connectedComponentIn_eq hy
  have hcl : ∀ C : ι, IsClosed (C : Set M) ∧ IsClosed (S \ C) :=
    fun ⟨_, x, hx, rfl⟩ => hS.isClosed_component x
  let c : ∀ C : ι, ↥(C : Set M) × Icc (-2 : ℝ) 2 → M := fun C z =>
    D.slab (⟨z.1, hsub C z.1.2⟩, ⟨z.2, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)
  have hcinj : ∀ {C C' : ι} {z z'}, c C z = c C' z' → (z.1 : M) = z'.1 ∧ (z.2 : ℝ) = z'.2 :=
    fun h => ⟨congrArg (fun q => (q.1 : M)) (D.isOpenEmbedding.injective h),
      congrArg (fun q => (q.2 : ℝ)) (D.isOpenEmbedding.injective h)⟩
  have hinside : ∀ (C : ι) (b : ℝ), b ≤ 2 → c C '' {z | |(z.2 : ℝ)| < b} =
      D.slab '' {p | (p.1 : M) ∈ (C : Set M) ∧ |(p.2 : ℝ)| < b} := fun C b hb => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(⟨z.1, hsub C z.1.2⟩, ⟨z.2, _⟩), ⟨z.1.2, hz⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, hb'⟩, rfl⟩
      exact ⟨(⟨p.1, hp⟩, ⟨p.2, abs_le.1 ((le_of_lt hb').trans hb)⟩), hb', rfl⟩
  let 𝒲 : CollaredWalls ι M :=
    { wall := fun C => C
      collar := c
      isConnected := fun ⟨_, x, hx, rfl⟩ => isConnected_connectedComponentIn_iff.2 hx
      isClosedEmbedding := fun C => by
        have : CompactSpace ↥(C : Set M) := isCompact_iff_compactSpace.1 (hcl C).1.isCompact
        have hc : Continuous (c C) := D.isOpenEmbedding.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
            ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
        refine hc.isClosedEmbedding fun z z' h => ?_
        exact Prod.ext (Subtype.ext (hcinj h).1) (Subtype.ext (hcinj h).2)
      collar_zero := fun C x => D.slab_zero ⟨x, hsub C x.2⟩
      isOpen_inside := fun C => by
        rw [hinside C 2 le_rfl]
        rw [ofPred_and]
        refine D.isOpenEmbedding.isOpenMap _ (IsOpen.inter ?_
          (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const))
        rw [← isClosed_compl_iff]
        convert (hcl C).2.preimage (continuous_subtype_val.comp
          (continuous_fst (X := S) (Y := Ioo (-3 : ℝ) 3))) using 1
        ext p
        exact ⟨fun h => ⟨p.1.2, h⟩, fun h => h.2⟩
      disjoint := fun C C' hne => disjoint_left.2 fun _ ⟨z, hz⟩ ⟨z', hz'⟩ => hne (Subtype.ext
        ((hcc C z.1.2).trans ((hcc C' ((hcinj (hz.trans hz'.symm)).1 ▸ z'.1.2)).symm)))
      locallyFinite := locallyFinite_of_finite _ }
  refine ⟨ι, 𝒲, ?_, fun C => ?_⟩
  · ext x
    rw [CollaredWalls.mem_core, cutCore, mem_compl_iff]
    refine ⟨fun h ⟨p, hp, hpx⟩ => h ⟨_, p.1, p.1.2, rfl⟩ (notMem_empty _) ?_, fun h C _ hC => h ?_⟩
    · rw [show 𝒲.slab _ = _ from hinside _ 1 one_le_two]
      exact ⟨p, ⟨mem_connectedComponentIn p.1.2, hp⟩, hpx⟩
    · rw [show 𝒲.slab C = _ from hinside C 1 one_le_two] at hC
      exact image_mono (fun p hp => hp.2) hC
  obtain ⟨_, x, hx, rfl⟩ := C
  show LocallyPathConnectedSpace (connectedComponentIn S x) ∧ _
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hC := (hS.component x).isTopologicalManifoldWithBoundary
  have : ConnectedSpace (connectedComponentIn S x) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  refine ⟨hC.locallyPathConnectedSpace, fun a γ hγ => ?_, ?_⟩
  · exact Path.Homotopic.Quotient.eq.1 ((hinj.connectedComponentIn x a)
      (a₁ := Path.Homotopic.Quotient.mk γ) (a₂ := Path.Homotopic.Quotient.mk (Path.refl a))
      (Path.Homotopic.Quotient.eq.2 hγ))
  obtain ⟨V, _, q, hq⟩ := hC.exists_isUniversalCover
  refine ⟨V, inferInstance, q, hq, ?_⟩
  rcases (manifoldBoundary 2 (connectedComponentIn S x)).eq_empty_or_nonempty with hb | hb
  · have := (hbd x hx).resolve_left (by
      rw [← (hS.component x).boundary_eq, hb]
      simp) ⟨x, mem_connectedComponentIn hx⟩
    exact hq.isBallExhausted_surface_of_infinite hC hb ⟨x, mem_connectedComponentIn hx⟩
  · exact hq.isBallExhausted_surface hC hb

end CutFrame

end Port
