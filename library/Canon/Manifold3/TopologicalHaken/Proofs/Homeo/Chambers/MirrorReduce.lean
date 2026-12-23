/-
Existence of a mirror surface.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorCompress
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regions

/-!
# Existence of mirror surfaces

In an irreducible manifold a surface with mirror labels is compressed while it is not
π₁-injective, and its spheres are deleted with their balls.  Both steps make it smaller and keep
the labels, so in the end a mirror surface is left.

## Main results

* `LowDimensionalTopology.Chambers.exists_mirrorSurface`: an action on a tree and convex sets over the
  boundary give a mirror surface.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open Canon (Labelling manifoldBoundary manifoldInterior surfaceMeasure IsSmoothTwoSidedSurface
  IsPi1Injective BoundsBall)

namespace LowDimensionalTopology.Chambers

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {B : BoundarySets x₀ V}

/-- A sphere that bounds a ball is deleted with the labels inside the ball. -/
theorem MirrorLabels.exists_lt_of_sphere [T2Space M] [CompactSpace M] {S : Set M}
    (L : MirrorLabels T B S) (hS : IsSmoothTwoSidedSurface S) {x : M} (hx : x ∈ S)
    (hsphere : Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hball : BoundsBall (connectedComponentIn S x)) :
    ∃ S', IsSmoothTwoSidedSurface S' ∧ surfaceMeasure S' < surfaceMeasure S ∧
      Nonempty (MirrorLabels T B S') := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set C := connectedComponentIn S x with hC
  obtain ⟨-, hrest⟩ := hS.isClosed_component x
  have hCo : IsOpen (Subtype.val ⁻¹' C : Set S) := by
    rw [show (Subtype.val ⁻¹' C : Set S) = (Subtype.val ⁻¹' (S \ C))ᶜ by ext; simp]
    exact (hrest.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨c, hc, hc₀, hcS⟩ := hS.isTwoSided.exists_collar (connectedComponentIn_subset S x) hCo
  obtain ⟨f, hf, hfC⟩ := hball
  obtain ⟨hK, hKC, hCK, hKi, L', hL'⟩ := Canon.exists_labelling_of_ball
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace hS.1 hc hc₀ hcS hsphere hf hfC L.label
  obtain ⟨e⟩ := hsphere
  have hCb : Disjoint C (manifoldBoundary 3 M) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    rw [disjoint_iff_inter_eq_empty, ← (hS.component x).boundary_eq,
      image_eq_empty, ← Canon.image_manifoldBoundary e.symm, image_eq_empty]
    exact Canon.manifoldBoundary_eq_empty_iff.2
      (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2))
  have hKb : ∀ y ∈ manifoldBoundary 3 M, y ∉ range f := fun y hy hyK =>
    (em (y ∈ C)).elim (fun hyC => disjoint_left.1 hCb hyC hy) fun hyC => hy (hKi ⟨hyK, hyC⟩)
  obtain ⟨hS', hlt⟩ := hS.surfaceMeasure_diff_lt hx hK hKC hCK
  refine ⟨S \ range f, hS', hlt, ⟨{
    label := L'
    edge := L.edge.restrict sdiff_subset
    edge_adj := fun y hy p => L.edge_adj y hy.1 p
    near := fun y hy p => ?_
    label_mem := fun y hy hb p => ?_
    edge_mem := fun y hy hb p => L.edge_mem y hy.1 hb p }⟩⟩
  · obtain ⟨O, hO, hyO, hends⟩ := L.near y hy.1 p
    refine ⟨O \ range f, hO.sdiff hK, ⟨hyO, hy.2⟩, fun z hz η hη => ?_⟩
    have hzK : z ∉ range f := η.target ▸ (hη 1).2
    rw [hL' z hz (fun h => hz ⟨h, hzK⟩) hzK]
    exact hends z _ η fun t => (hη t).1
  · rw [hL' y hy (fun h => hy ⟨h, hKb y hb⟩) (hKb y hb)]
    exact L.label_mem y _ hb p

/-- In an irreducible manifold mirror labels on some surface give a mirror surface. -/
theorem MirrorLabels.exists_mirrorSurface [T2Space M] [CompactSpace M]
    (hM : Canon.IsIrreducible M) {S : Set M} (hS : IsSmoothTwoSidedSurface S)
    (L : MirrorLabels T B S) : Nonempty (MirrorSurface T B) := by
  induction hm : surfaceMeasure S using WellFoundedLT.induction generalizing S with
  | _ m ih =>
    by_cases hinj : IsPi1Injective S
    · by_cases hsph : ∃ x ∈ S,
          Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      · obtain ⟨x, hx, hsphere⟩ := hsph
        obtain ⟨S', hS', hlt, ⟨L'⟩⟩ := L.exists_lt_of_sphere hS hx hsphere
          (hM.2 _ hsphere (hS.component x).isTwoSided)
        exact ih _ (hm ▸ hlt) hS' L' rfl
      · exact ⟨L.toMirrorSurface hS hinj fun x hx =>
          not_nonempty_iff.1 fun h => hsph ⟨x, hx, h⟩⟩
    · obtain ⟨e, he, hS', hlt⟩ := hS.exists_compressionChart_of_not_isPi1Injective hinj
      obtain ⟨L'⟩ := L.exists_compressed he
      exact ih _ (hm ▸ hlt) hS' L' rfl

/-- An action on a tree without inversions and convex sets over the boundary of an irreducible
manifold give a mirror surface. -/
theorem exists_mirrorSurface [T2Space M] [CompactSpace M] (hM : Canon.IsIrreducible M)
    (hT : T.IsTree) (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : Canon.TreeSplitting.NoInversion (FundamentalGroup M x₀) T) (hB : B.IsConvex T) :
    Nonempty (MirrorSurface T B) :=
  let ⟨_, hS, ⟨L⟩⟩ := exists_mirrorLevel hT hadj hinv hB
  L.exists_mirrorSurface hM hS

end LowDimensionalTopology.Chambers
