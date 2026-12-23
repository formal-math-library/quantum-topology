/-
Rho invariants over groups in which solutions have zero signatures.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cocycle
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cycle
import Canon.Lemmas.TopologicalTheories.Rho.Vanishing
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# The rho invariant of a manifold bounded by a four-manifold of signature zero

Let `W` bound `M` with a homomorphism of its fundamental group, and suppose that `W` has twisted
and ordinary signature zero on every relative fundamental cycle.  Then `W` shows that the rho
invariant of `M` is defined, and gluing shows that every value is zero.

## Main results

* `FarTopology.Rho.isRhoInvariant_eq_zero_of_zero_signatures`: existence and vanishing.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rho

variable {M W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace W] [CompactSpace W] [PathConnectedSpace M]
  [PathConnectedSpace W] {Γ : Type} [Group Γ] [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- **Existence and vanishing** of the rho invariant of a manifold bounded over `Γ` by a
four-manifold of twisted and ordinary signature zero. -/
theorem isRhoInvariant_eq_zero_of_zero_signatures (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (hclosed : HasClosedSignatures Γ) {iW : C(M, W)} (hW : IsTopologicalManifold 4 W)
    (hiW : IsEmbedding iW) (hbW : range iW = boundary 4 W) (μ : TopManifold.Orientation 4 W)
    (hsig : ∀ (a : singularCochain W Γ 1) (z : singularChain W 4), IsGroupCocycle a →
      IsRelativeFundamentalCycle z →
        HasPairingSignature (cocyclePairing a z (boundary 4 W)) 0 ∧
          IsEquivariantL2Signature (fun _ => (1 : Unit)) z 0)
    (hM : ∀ (o : Manifold.Orientation (𝓡 3) M) (zM : singularChain M 3),
      Manifold.IsFundamentalCycle o zM → ∀ a : singularCochain M Γ 1, IsGroupCocycle a →
        IsSeamNondegenerate a zM)
    (x : M) (φ : FundamentalGroup M x →* Γ)
    (hφ : ∃ ψ : FundamentalGroup W (iW x) →* Γ, φ = ψ.comp (FundamentalGroup.map iW x))
    (o : Manifold.Orientation (𝓡 3) M) :
    (∃ ρ : ℝ, IsRhoInvariant o φ ρ) ∧ ∀ ρ : ℝ, IsRhoInvariant o φ ρ → ρ = 0 := by
  obtain ⟨ψ, rfl⟩ := hφ
  obtain ⟨aW, haW, hind⟩ := exists_isGroupCocycle_inducesHom iW x ψ
  have := compactSpace_of_range_eq_boundary (n := 3) hW hiW hbW
  have := hW.t2Space
  have : T2Space M := hiW.t2Space
  have := hW.1
  let _ := TopologicalSpace.metrizableSpaceMetric W
  refine ⟨?_, ?_⟩
  · obtain ⟨zM, hzM⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    obtain ⟨zW, bW, hzW, hbW', hd⟩ := exists_boundingCycle hW μ hiW hbW hzM
    refine ⟨0, inferInstance, W, inferInstance, iW, zM, zW, bW, aW, hW, inferInstance, hiW, hbW,
      hzM, hzW, hbW', hd, haW, hind, 0, 0, ?_, (hsig aW zW haW hzW).2, (sub_zero 0).symm⟩
    exact (isEquivariantL2Signature_iff hW hΓ haW hzW.1 (cocyclePairing_symm haW hzW.1)).2
      (hsig aW zW haW hzW).1
  · rintro ρ ⟨-, V, _, iV, zM, zV, bV, aV, hV, _, hiV, hbV, hzM, hzV, hbV', hdV, haV, hindV, hred⟩
    obtain ⟨zW, bW, hzW, hbW', hd⟩ := exists_boundingCycle hW μ hiW hbW hzM
    have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of W)) _⦋1⦌ => (1 : Γ) := fun _ =>
      one_mul 1
    refine reducedSignature_eq_zero hΓ hclosed hV hW hiV hiW hbV hbW hbV' hbW' hdV hd
      (fun X _ _ _ G => ?_)
      (hM o zM hzM) haV haW (x := x) (apply_ofPath_eq_of_inducesHom hindV hind)
      (hsig aW zW haW hzW).1 (hsig _ zW h1 hzW).1 hred
    have := hV.t2Space
    exact G.isLocallyGenerating hV hW hbV hbW hzV hbV' hdV hzW hbW' hd

end FarTopology.Rho

end
