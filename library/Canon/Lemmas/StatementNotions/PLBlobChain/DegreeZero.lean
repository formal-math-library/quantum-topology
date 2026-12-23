import Canon.Lemmas.StatementNotions.PLBlobChain.Basic
import Canon.Lemmas.StatementNotions.PLBlobLabels.Empty
import Canon.Lemmas.StatementNotions.SignedTuples.DegreeZero

/-!
# Chains of degree zero of the blob complex

## Main results

* `PLBlob.LocalRelations.exists_zero_equiv`: the chains of degree `0` are the combinations of fields
  with the given boundary values.
-/

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (C : Set (S.Field X.boundary))

/-- The chains of degree `0` are the combinations of fields with boundary value in `C`. -/
theorem exists_zero_equiv : ∃ e : (U.blobComplex C).X 0 ≃ₗ[K] ({x : S.Field X // S.bd x ∈ C} →₀ K),
    ∀ (B : Fin 0 ↪ Blob X) x v, e (U.chain C B x.1 v) = Finsupp.single x 1 := by
  obtain ⟨e, he⟩ := exists_empty_equiv U C
  refine ⟨(LinearEquiv.ofBijective _ (toEmpty_bijective (U.labels C))).trans e, fun B x v => ?_⟩
  have hB : entries B = ∅ := by simp
  refine (congrArg (e ∘ toEmpty (U.labels C)) (gen_diagram hB).symm).trans ?_
  exact (congrArg e ((toEmpty_gen ..).trans (res_refl (U.labels C) ∅ _))).trans (he x v)

end PLBlob.LocalRelations

end
