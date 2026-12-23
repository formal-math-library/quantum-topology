import Canon.Lemmas.StatementNotions.PLBlobChain.Basic
import Canon.Lemmas.StatementNotions.PLBlobLabels.Maps
import Canon.Lemmas.StatementNotions.SignedTuples.Maps

/-!
# Gluing blob diagrams

Gluing the fields of blob diagrams gives a chain map of blob complexes.

## Main definitions

* `PLBlob.LocalRelations.pushDiagrams U h hC Q`: the linear map on the diagrams on the blobs `Q`.
* `PLBlob.LocalRelations.pushHom U h hC`: the chain map.
-/

open Function CategoryTheory Opposite PLTopology

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)
  {X W : Manifold (n + 1)} (h : GluingSequence X W) {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field W.boundary)} (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C')

/-- The blobs of `X`, as blobs of the glued manifold. -/
abbrev pushEmb : Blob X ↪ Blob W := (Blob.pushEmb h.isPart_proj).toEmbedding

theorem mem_map_pushEmb {Q : Finset (Blob X)} (b : Blob W) :
    b ∈ Q.map (pushEmb h) ↔ ∃ a ∈ Q, a.push h.isPart_proj = b :=
  Finset.mem_map

/-- The linear map that glues labelled diagrams. -/
def pushDiagrams (Q : Finset (Blob X)) :
    U.Labels C Q →ₗ[K] U.Labels C' (Q.map (pushEmb h)) :=
  (exists_isPush hC (mem_map_pushEmb h)).choose

theorem isPush_pushDiagrams (Q : Finset (Blob X)) : IsPush h (U.pushDiagrams h hC Q) :=
  (exists_isPush hC (mem_map_pushEmb h)).choose_spec

theorem pushDiagrams_res {P Q : Finset (Blob X)} (hPQ : P ⊆ Q) (y : (U.labels C).obj (op Q)) :
    U.pushDiagrams h hC P (res (U.labels C) hPQ y) =
      res (U.labels C') (Finset.map_subset_map.2 hPQ) (U.pushDiagrams h hC Q y) :=
  res_comm_of_forget (V := U.labels C) (W := U.labels C') (J := fun Q => Q.map (pushEmb h))
    (τ := fun Q => U.pushDiagrams h hC Q) (fun h => Finset.map_subset_map.2 h)
    (fun {Q P a} ha hQ hPQ y => by
      have hQ' (b) : b ∈ Q.map (pushEmb h) ↔ b = a.push h.isPart_proj ∨ b ∈ P.map (pushEmb h) := by
        simp only [mem_map_pushEmb, hQ, or_and_right, exists_or, exists_eq_left, eq_comm (a := b)]
      exact congr($(IsPush.forget hC (mem_map_pushEmb h) (mem_map_pushEmb h) hQ
        (U.isPush_pushDiagrams h hC Q) (U.isPush_pushDiagrams h hC P) (isForget_res ha hQ hPQ)
          (isForget_res ((Finset.mem_map' _).not.2 ha) hQ' (Finset.map_subset_map.2 hPQ))) y)) hPQ y

/-- The chain map that glues blob diagrams. -/
def pushHom : U.blobComplex C ⟶ U.blobComplex C' :=
  SignedTuples.map (φ := pushEmb h) (τ := U.pushDiagrams h hC) fun hPQ y => U.pushDiagrams_res h hC
    hPQ y

theorem pushHom_chain {m : ℕ} {B : Fin m ↪ Blob X} {x v w} (hx : U.IsDiagram C (entries B) x v)
    (hw : S.Splits h w x) : (U.pushHom h hC).f m (U.chain C B x v) =
      U.chain C' (B.trans (pushEmb h)) w (S.pushLabels h.proj v) :=
  (map_gen _ B subset_rfl _).trans ((congrArg _ (U.isPush_pushDiagrams h hC _ x v w hx hw)).trans
    (gen_diagram (Finset.map_map ..).symm))

end PLBlob.LocalRelations

end
