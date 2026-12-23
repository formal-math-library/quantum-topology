import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClopenParts
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanLocal
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint

/-!
# A fundamental cycle as a local generator

A fundamental cycle of an oriented manifold without boundary, with coefficients mapped to a ring,
generates the chains modulo those missing a point freely at every point. So on a closed manifold
capping with it is acyclic.

## Main results

* `Canon.IsFundamentalCycle.isLocalGenerator_scalarChain`
* `Canon.IsFundamentalCycle.isAcyclicOn_capTheory`
-/

noncomputable section

open Finsupp Set Module
open scoped Manifold

namespace Canon

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M] [IsManifold (𝓡 (m + 2)) 1 M]
  {o : ManifoldOrientation (𝓡 (m + 2)) M} {c : singularChains M (m + 2)}

/-- A fundamental cycle with any coefficients is a local generator at every point. -/
theorem IsFundamentalCycle.isLocalGenerator_scalarChain [SecondCountableTopology M]
    (hc : IsFundamentalCycle o c) (R : Type) [CommRing R] (x : M) :
    IsLocalGenerator (manifoldBoundary (m + 2) M) x (scalarChain R (m + 2) c) := by
  have hX : IsTopologicalManifoldWithBoundary (m + 2) M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  have hB : manifoldBoundary (m + 2) M = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  have hcyc : IsCycleAway {x} c := by
    rw [isCycleAway_succ, show singularBoundary M (m + 1) c = 0 from hc.isSingularCycle]
    exact zero_mem _
  have hloc := hc.hasLocalOrientationClass x
  have hgen : IsLocalGenerator (manifoldBoundary (m + 2) M) x (scalarChain ℤ (m + 2) c) := by
    rw [hB]
    refine ⟨isRelCycle_scalarChain.2 hcyc, fun z hz ↦ ?_, fun a ha ↦ ?_⟩
    · rw [← scalarChain_ofTwistedInt z, isRelCycle_scalarChain] at hz
      obtain ⟨k, hk⟩ := hloc.exists_zsmul_isNullAway_sub hcyc hz
      exact ⟨k, by simpa [map_zsmul, scalarChain_ofTwistedInt] using isRelNull_scalarChain.2 hk⟩
    · rw [← map_zsmul, isRelNull_scalarChain] at ha
      obtain ⟨σ, s, hσ, hcl⟩ := hloc
      have h := (hcl.zsmul a).sub ha
      rw [zsmul_sub, sub_sub_cancel_left, ← neg_zsmul, smul_smul] at h
      have hs : s * s = 1 := by
        obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> norm_num
      have hdvd : (0 : ℤ) ∣ -a * s :=
        hσ.dvd_of_isNullAway_sub (z := c) hcyc (by rwa [zero_smul, sub_zero])
      have h0 : -a * s = 0 := zero_dvd_iff.1 hdvd
      have := congrArg (· * s) h0
      simp only [zero_mul, mul_assoc, hs, mul_one] at this
      linarith
  have h := hX.mapCoeffs_isLocalGenerator (R := R) hgen
  rwa [show mapCoeffs (Int.castRingHom R) (m + 2) (scalarChain ℤ (m + 2) c) =
      scalarChain R (m + 2) c from DFunLike.congr_fun (singularChains_addHom_ext
        (f := (mapCoeffs (Int.castRingHom R) (m + 2)).toAddMonoidHom.comp (scalarChain ℤ (m + 2)))
        (g := scalarChain R (m + 2)) fun σ ↦ by simp [mapCoeffs_single]) c] at h

/-- On a closed oriented manifold capping with a fundamental cycle is acyclic. -/
theorem IsFundamentalCycle.isAcyclicOn_capTheory [CompactSpace M]
    (hc : IsFundamentalCycle o c) (R : Type) [CommRing R] :
    ∃ hμ : (EdgeTwist.trivial M R).boundary (m + 1) (scalarChain R (m + 2) c) ∈
        twistedWithin R (manifoldBoundary (m + 2) M) (m + 1),
      ((EdgeTwist.trivial (univ : Set M) R).capTheory (scalarChain R (m + 2) c) isOpen_univ
        hμ).IsAcyclicOn univ := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (m + 2))) M
  have hμ : (EdgeTwist.trivial M R).boundary (m + 1) (scalarChain R (m + 2) c) ∈
      twistedWithin R (manifoldBoundary (m + 2) M) (m + 1) := by
    rw [boundary_scalarChain, show singularBoundary M (m + 1) c = 0 from hc.isSingularCycle,
      map_zero]
    exact zero_mem _
  exact ⟨hμ, EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator _
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace) isOpen_univ hμ
    fun x _ ↦ hc.isLocalGenerator_scalarChain R x⟩

end Canon

end
