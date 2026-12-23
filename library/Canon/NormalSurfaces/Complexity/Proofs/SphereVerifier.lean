/-
The verifier of the problem of recognising the 3-sphere.
-/
import Canon.Lemmas.NormalSurfaces.Verifier.SphereChain
import Canon.Lemmas.TopManifold.Closed
import Canon.NormalSurfaces.Complexity.Proofs.PolyTimeVerifier

/-!
# Recognising the 3-sphere lies in NP, from the theorems on chains

The verifier reads a word as a gluing and a word of bits as a chain; it is correct as soon as
crushing is sound, closing gluings are spheres and every sphere has a short chain.

## Main results

* `NormalSurfaces.inNP_sphere_of_chains`.
-/

open Complexity Computability Metric

attribute [local instance] Complexity.instPCodeMachineLetter

namespace NormalSurfaces

/-- The verifier: the word writes a gluing and the bits write a chain for it. -/
def sphereVerifier (x : List Γ' × List Bool) : Bool :=
  isGluingWord x.1 && isSphereCertificate (readNatsBits x.1).1 (certificateNumbers x.2)

/-- The verifier runs in polynomial time. -/
theorem polyTime_sphereVerifier : PolyTime sphereVerifier :=
  (polyTime_isGluingWord.comp PolyTime.fst').band (polyTime_isSphereCertificate
    (polyTime_readNatsBits.comp PolyTime.fst').fst
    (polyTime_certificateNumbers.comp PolyTime.snd'))

/-- **Recognising the 3-sphere lies in NP**, given that crushing is sound, that the test of
manifolds is right, that closing gluings are spheres and that spheres have chains of at most
twice as many steps as tetrahedra. -/
theorem inNP_sphere_of_chains (hstep : IsSoundStep)
    (hman : ∀ (k : ℕ) (h : TetrahedralGluing (Fin k)),
      isManifoldList h.numberList = true ↔ TopManifold.IsClosedManifold 3 h.space)
    (hclose : ∀ (k : ℕ) (h : TetrahedralGluing (Fin k)),
      TopManifold.IsClosedManifold 3 h.space → Closes h → IsSphereUnion h.space)
    (hchain : ∀ (n : ℕ) (g : TetrahedralGluing (Fin n)),
      Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        ∃ k ≤ 2 * n, HasSphereChain k g) :
    InNP (id : List Γ' → List Γ') List.length
      {w | ∃ (n : ℕ) (G : PartialGluing n), G.code = w ∧
        Nonempty (G.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} := by
  have hS : TopManifold.IsClosedManifold 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TopManifold.isClosedManifold_sphere 3
  have hcS : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
                              norm_num) 0 zero_le_one)
  refine inNP_of_polyTime ⟨Polynomial.X, fun a => by simp⟩ ⟨Polynomial.X, fun a => by simp⟩
    polyTime_sphereVerifier sphereCertificateBits fun w => ?_
  rw [Set.mem_ofPred_eq, exists_partialGluing_code_iff_isGluingWord hS]
  constructor
  · rintro ⟨hw, hall⟩
    have hread := hw
    simp only [isGluingWord, Bool.and_eq_true, decide_eq_true_eq] at hread
    obtain ⟨n, g, hg⟩ := isGluingList_iff.1 hread.2
    obtain ⟨φ⟩ := hall n g hg
    obtain ⟨k, hk, hchain⟩ := hchain n g ⟨φ⟩
    have hn : n ≤ w.length := by
      conv_rhs => rw [← hread.1]
      have hlong : ∀ l : List ℕ, l.length ≤ (natListCode l).length := fun l => by
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [natListCode, List.flatMap_cons, List.length_append, List.length_cons,
            List.length_nil] at ih ⊢
          omega
      refine le_trans ?_ (hlong _)
      rw [← hg, length_numberList]
      omega
    obtain ⟨b, hb, hok⟩ := exists_sphereCertificate (fun k h => (hman k h).2)
      (φ.symm.surjective.connectedSpace φ.symm.continuous) hchain hk hn
    exact ⟨b, hb, by simp [sphereVerifier, hw, ← hg, hok]⟩
  · rintro ⟨b, -, hV⟩
    simp only [sphereVerifier, id_eq, Bool.and_eq_true] at hV
    refine ⟨hV.1, fun n g hg => ?_⟩
    have h := hV.2
    simp only [← hg, isSphereCertificate, Bool.and_eq_true] at h
    obtain ⟨-, hreach, hok, -, hM, hC⟩ := h
    have := (isReachedList_iff g).1 hreach
    exact isSphereUnion_iff_of_connectedSpace.1
      (isSphereUnion_of_verifierRun hstep (fun k h => (hman k h).1) hclose _ g hok hM hC)

end NormalSurfaces
