/-
The blob complex of a ball.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.FieldChains
import Canon.Lemmas.StatementNotions.PLBlobComplex.Boundary
import Canon.Lemmas.StatementNotions.PLBlobLabels.Whole
import Canon.Lemmas.StatementNotions.SignedTuples.Contraction
import Canon.StatementNotions.PLBlobComplex

/-!
# The blob complex of a ball

The blob complex of a ball has no homology in positive degrees, for the whole ball can be added to
the blobs.

## Main results

* `PLBlob.LocalRelations.exactAt_of_isBall`
-/

open CategoryTheory

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SignedTuples

/-- **The blob complex of a ball** has no homology in positive degrees. -/
theorem exactAt_of_isBall {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w}
    [Field K] (U : LocalRelations S K) (hX : X.IsBall) (C : Set (S.Field X.boundary)) (m : ℕ) :
    (U.blobComplex C).ExactAt (m + 1) := by
  classical
  obtain ⟨D, e, he⟩ := Blob.exists_whole hX
  have hQ (Q : Finset (Blob X)) (b) : b ∈ insert D Q ↔ b = D ∨ b ∈ Q := Finset.mem_insert
  have key := exact_boundary (V := U.labels C) (D := D) (fun Q _ y y' h => ?_) (fun Q hQ' hD =>
    ((isForget_res hD (hQ Q) (Finset.subset_insert D Q)).bijective_of_whole he hQ').2) m
  · have hd (m) : ((U.blobComplex C).d (m + 1) m).hom = boundary (U.labels C) m :=
      congr(ModuleCat.Hom.hom $(complex_d (U.labels C) m))
    rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (congrArg LinearMap.range (hd (m + 1))).trans
      ((LinearMap.exact_iff.1 key).symm.trans (congrArg LinearMap.ker (hd m)).symm)
  · exact FurtherProofs.BlobGluing.toFields_injective _ (by
      rw [← FurtherProofs.BlobGluing.toFields_res (Finset.subset_insert D Q), h]
      exact FurtherProofs.BlobGluing.toFields_res (Finset.subset_insert D Q) y')

end PLBlob.LocalRelations

end
