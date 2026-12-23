/-
The number of components of a surgery with given result and given signature, modulo 2.
-/
import Canon.Lemmas.FurtherProofs.LaszloTransport.SurgeryNullity

/-!
# The parity of the number of components

Two surgeries on framed links of the 3-sphere with the same result and the same signature of the
linking matrix have numbers of components of the same parity.

## Main results

* `Manifold3.IsSurgeryMap.even_add_of_signature_eq`
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold3

variable {n n' : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {T : Knot.Tube L} {T' : Knot.Tube L'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The rank of the linking matrix is the number of components less the dimension of the space of
real characters of the fundamental group of the result. -/
theorem IsSurgeryMap.posInertia_add_negInertia_add
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) (x : M) :
    (((L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).posInertia +
      ((L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).negInertia) +
      Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ) = n := by
  obtain ⟨e⟩ := hφ.nonempty_linearEquiv_ker x
  set B := (L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)
  have hB : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [B, Matrix.map_apply, star_trivial]
    exact congrArg _ ((L.linkingMatrix_isSymm _).apply i j)
  have h2 := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, ← e.finrank_eq] at h2
  rw [hB.posInertia_add_negInertia]
  exact h2

/-- **The parity of the number of components** of a surgery is determined by its result and the
signature of the linking matrix. -/
theorem IsSurgeryMap.even_add_of_signature_eq
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ)
    (hφ' : IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 o φ')
    (h : ((L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature =
      ((L'.linkingMatrix fun i => (T'.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature) : Even (n + n') := by
  let y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := hφ.posInertia_add_negInertia_add (φ y)
  have h2 := hφ'.posInertia_add_negInertia_add (φ y)
  simp only [Matrix.signature] at h
  rw [Nat.even_iff]
  omega

end Manifold3
