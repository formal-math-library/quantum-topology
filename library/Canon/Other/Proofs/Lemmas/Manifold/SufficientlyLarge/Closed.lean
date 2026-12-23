import Canon.Other.Proofs.Lemmas.Combinatorics.IntegerLine
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane.Orientability
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Manifold.FirstCohomology
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken

/-!
# Closed manifolds with first cohomology are sufficiently large

A non-zero first cohomology class of a connected space is a non-trivial action of the fundamental
group on the line by translations. For a closed irreducible orientable smooth 3-manifold a
component of the surface of this action is incompressible, and boundary incompressible as it has
no boundary.

## Main results

* `Canon.exists_translation_hom`: the translations of a non-zero class;
* `Canon.IsTwoSided.isEmpty_homeomorph_projectivePlane`: no two-sided projective plane;
* `Canon.isSufficientlyLarge_of_nontrivial_firstCohomology`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

/-- A non-zero first cohomology class gives a non-trivial homomorphism of the fundamental group to
the integers. -/
theorem exists_translation_hom {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)
    [Nontrivial (FirstCohomology X)] :
    ∃ ψ : FundamentalGroup X x₀ →* Multiplicative ℤ, ψ ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_ne (0 : FirstCohomology X)
  let e : AbelianizedFundamentalGroup X x₀ ≃ₗ[ℤ] singularHomology 1 X :=
    (Hurewicz.hurewiczIso x₀).toLinearEquiv
  let f : AbelianizedFundamentalGroup X x₀ →+ ℤ := φ.comp e.toLinearMap.toAddMonoidHom
  refine ⟨(AddMonoidHom.toMultiplicativeRight f).comp Abelianization.of,
    fun h => hφ (AddMonoidHom.ext fun c => ?_)⟩
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (e.symm c).toMul
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h γ)
  rw [← e.apply_symm_apply c, show e.symm c = Additive.ofMul (Abelianization.of γ) from
    congrArg Additive.ofMul hγ.symm]
  exact h1

/-- A two-sided surface in an orientable 3-manifold is no projective plane. -/
theorem IsTwoSided.isEmpty_homeomorph_projectivePlane {M : Type*} [TopologicalSpace M]
    {S : Set M} (h : IsTwoSided S) (hS : IsTopologicalManifoldWithBoundary 2 S)
    (hM : IsOrientableManifold 3 M) : IsEmpty (S ≃ₜ RealProjectivePlane) := by
  refine ⟨fun φ => RealProjectivePlane.not_isOrientableManifold ?_⟩
  obtain ⟨c, hc, -⟩ := h
  have : Nonempty S := ⟨φ.symm (Quot.mk _ ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  have : Nonempty (S × ℝ) := inferInstance
  exact (isOrientableManifold_two_of_prod_real hS (hM.of_isOpenEmbedding (hc.comp
    ((Homeomorph.refl S).prodCongr
      (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding))).of_homeomorph φ

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A closed irreducible orientable 3-manifold with non-zero first cohomology is sufficiently
large. -/
theorem isSufficientlyLarge_of_nontrivial_firstCohomology [ConnectedSpace M]
    (hor : IsOrientableManifold 3 M) (hirr : IsIrreducible M)
    (hbd : manifoldBoundary 3 M = ∅) [Nontrivial (FirstCohomology M)] :
    IsSufficientlyLarge M := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨ψ, hψ⟩ := exists_translation_hom x₀
  let act : MulAction (FundamentalGroup M x₀) ℤ := MulAction.compHom ℤ ψ
  have hsmul : ∀ (g : FundamentalGroup M x₀) (n : ℤ), g • n = (ψ g).toAdd + n := fun _ _ => rfl
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h => by
      rw [intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
  have hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h hab hba => by
      rw [intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
  obtain ⟨S, hS, ⟨z, hz⟩, -, ⟨-, hinj⟩, hred⟩ := exists_reduced_surface_of_action isTree_intLine
    hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim }
    (Or.inl rfl) fun n => by
      by_contra! hall
      refine hψ (MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_)
      have := hall g
      rw [hsmul] at this
      simpa using this
  set C := connectedComponentIn S z
  have hC := hS.smooth.component z
  have hCne : C.Nonempty := ⟨z, mem_connectedComponentIn hz⟩
  have hcomp : ∀ x ∈ C, connectedComponentIn C x = C := fun x hx =>
    isPreconnected_connectedComponentIn.connectedComponentIn hx
  have hno : IsEmpty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun e => (hred z hz).1 ⟨e⟩ (hirr.2 _ ⟨e⟩ hC.isTwoSided)⟩
  have hprop := hC.isProperlyEmbeddedSurface
  have hCbd : manifoldBoundary 2 C = ∅ := image_eq_empty.1
    (hprop.boundary_eq.trans (by rw [hbd, inter_empty]))
  refine ⟨hor.1, C, hCne, hC.1.isCompact, hC.isTwoSided, ⟨hprop, hinj.connectedComponentIn z,
    fun x hx => by rw [hcomp x hx]; exact hno, fun x hx => by
      rw [hcomp x hx]
      exact hC.isTwoSided.isEmpty_homeomorph_projectivePlane hprop.isSurface hor,
    fun x hx _ => by rw [hcomp x hx]; exact (hred z hz).2⟩, hprop, fun a b ha => ?_⟩
  rw [hCbd] at ha
  exact absurd ha (notMem_empty a)

end Canon

end
