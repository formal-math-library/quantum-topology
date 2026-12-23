import Canon.Lemmas.StatementNotions.PLBlobLabels.Restriction
import Canon.Lemmas.StatementNotions.SignedTuples.ProductIso
import Canon.StatementNotions.PLBlobMaps

/-!
# The blob complex of a disjoint union

## Main results

* `PLBlob.LocalRelations.IsSumMap.isIso`: the blob complex of a disjoint union is the tensor product
  of the blob complexes of the summands.
-/

open CategoryTheory MonoidalCategory PLTopology

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}
  {X Y Z : Manifold (n + 1)} {i : X → Z} {j : Y → Z} {C : Set (S.Field X.boundary)}
  {D : Set (S.Field Y.boundary)} {E : Set (S.Field Z.boundary)}

/-- The chain map of a disjoint union is the product of signed tuples. -/
theorem IsSumMap.eq_sumHom {f : U.blobComplex C ⊗ U.blobComplex D ⟶ U.blobComplex E}
    (hf : IsSumMap i j f) (hC) : f = U.sumHom hf.1 hC :=
  tensor_hom_ext fun B B' x v y u hx hy => by
    obtain ⟨z, hxz, hyz⟩ := S.exists_sum hf.1 x y
    rw [hf.pairing_chain rfl hx hy hxz hyz, U.pairing_sumHom_chain hf.1 hC rfl hx hy hxz hyz]

/-- **The blob complex of a disjoint union** is the tensor product of the blob complexes of the
summands. -/
theorem IsSumMap.isIso {f : U.blobComplex C ⊗ U.blobComplex D ⟶ U.blobComplex E}
    (hf : IsSumMap i j f) (hC : ∀ x y z, S.Restricts i z x → S.Restricts j z y →
      (S.bd z ∈ E ↔ S.bd x ∈ C ∧ S.bd y ∈ D)) : IsIso f := by
  have hC' (x y z) (hx : S.Restricts i z x) (hy : S.Restricts j z y) (hxC : S.bd x ∈ C)
      (hyD : S.bd y ∈ D) : S.bd z ∈ E := (hC x y z hx hy).2 ⟨hxC, hyD⟩
  rw [hf.eq_sumHom hC']
  exact isIso_product _ (Blob.sumEmb_surjective hf.1) fun Q Q' =>
    IsUnion.bijective hf.1 (mem_join_sumEmb hf.1) hC (U.isUnion_sumDiagrams hf.1 hC' Q Q')

end PLBlob.LocalRelations

end
