import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.NotFree
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Labelling
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SphereRecognition
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Labelled surfaces with free edge stabilisers have no closed components but spheres

The group of a component of a π₁-injective labelled surface embeds in the stabiliser of its edge.
If that is free, so is the group of the component, and a closed component is then a sphere.

## Main results

* `Canon.inter_manifoldBoundary_nonempty_of_isFreeGroup_stabilizer`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- A closed connected surface with free fundamental group is a sphere. -/
theorem nonempty_homeomorph_sphere_of_isFreeGroup {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hX : IsTopologicalManifoldWithBoundary 2 X)
    (hb : manifoldBoundary 2 X = ∅) (x : X) [IsFreeGroup (FundamentalGroup X x)] :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hX.t2Space
  have := hX.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨cs, hM⟩ := exists_chartedSpace_isManifold_of_surface (manifoldBoundary_eq_empty_iff.1 hb)
  rcases (SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2) finrank_euclideanSpace_fin
    (fun y => by simp [ModelWithCorners.interior_eq_univ]) x).1 with ⟨g, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · obtain rfl := SurfaceWord.eq_zero_of_mulEquiv_orientableWord e
    refine nonempty_homeomorph_sphere_of_homTwoCard_eq_one hX hb ?_
    rw [homTwoCard_eq x, Nat.card_congr (e.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2))),
      Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun φ ψ => PresentedGroup.ext fun i => i.1.elim0⟩, inferInstance⟩
  · exact (SurfaceWord.not_mulEquiv_squaresWord hk).elim e

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [PathConnectedSpace M] {x₀ : M}
  {E : Type*} [MulAction (FundamentalGroup M x₀) E]

/-- In a π₁-injective labelled surface without spheres whose edges have free stabilisers every
component meets the boundary. -/
theorem inter_manifoldBoundary_nonempty_of_isFreeGroup_stabilizer {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : E) => g • e) S)
    (hfree : ∀ x hx p, IsFreeGroup (MulAction.stabilizer (FundamentalGroup M x₀) (Ls.toFun x hx p)))
    (hsph : ∀ x ∈ S, IsEmpty
      (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : M} (hx : x ∈ S) : (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set C := connectedComponentIn S x with hCdef
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hC := hS.component x
  have hX := hC.isTopologicalManifoldWithBoundary
  have : CompactSpace C := isCompact_iff_compactSpace.1 (hS.isClosed_component x).1.isCompact
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  have hb : manifoldBoundary 2 C = ∅ := eq_empty_of_forall_notMem fun y hy =>
    (hne ▸ notMem_empty (y : M)) ⟨y.2, (hC.mem_boundary_iff y).1 hy⟩
  let z : C := ⟨x, mem_connectedComponentIn hx⟩
  let q : Path.Homotopic.Quotient x₀ x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  set ι : C(C, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let Φ : FundamentalGroup C z →* FundamentalGroup M x₀ :=
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x₀ x)).symm : FundamentalGroup M x ≃* _).toMonoidHom.comp
      (FundamentalGroup.map ι z)
  have hΦ : ∀ g : FundamentalGroup C z,
      (Φ g).toPath.trans q = q.trans ((FundamentalGroup.map ι z g).toPath) := fun g => by
    show (q.trans ((FundamentalGroup.map ι z g).toPath.trans q.symm)).trans q = _
    simp [Path.Homotopic.Quotient.trans_assoc]
  have hfix : ∀ g : FundamentalGroup C z, Φ g ∈ MulAction.stabilizer (FundamentalGroup M x₀)
      (Ls.toFun x hx q) := fun g => by
    have h1 := Ls.map_loop x hx (Φ g) q
    rw [hΦ] at h1
    obtain ⟨η, hη⟩ : ∃ η : Path z z, g.toPath = Path.Homotopic.Quotient.mk η :=
      ⟨_, (Quotient.out_eq _).symm⟩
    have h2 : Ls.toFun x hx (q.trans ((FundamentalGroup.map ι z g).toPath)) = Ls.toFun x hx q := by
      rw [show (FundamentalGroup.map ι z g).toPath =
        Path.Homotopic.Quotient.mk (η.map continuous_subtype_val) from
          congrArg (Path.Homotopic.Quotient.map · ι) hη]
      exact Ls.map_path x x hx hx q _ fun t => connectedComponentIn_subset S x (η t).2
    rw [h2] at h1
    exact MulAction.mem_stabilizer_iff.2 (eq_inv_smul_iff.1 h1)
  let ψ := Φ.codRestrict _ hfix
  have hψ : Function.Injective ψ := fun g g' hg => hinj.connectedComponentIn x z
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x₀ x)).symm.injective (congrArg Subtype.val hg))
  have := hfree x hx q
  have : IsFreeGroup (FundamentalGroup C z) := IsFreeGroup.ofMulEquiv
    (MonoidHom.ofInjective hψ).symm
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_isFreeGroup hX hb z
  exact (hsph x hx).false e

end Canon

end
