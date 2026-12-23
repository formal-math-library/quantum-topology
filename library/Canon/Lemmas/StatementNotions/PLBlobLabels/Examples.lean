import Canon.Lemmas.FurtherProofs.BlobGluing.FieldChains
import Canon.Lemmas.FurtherProofs.BlobGluing.SignedSets
import Canon.Lemmas.StatementNotions.PLLocalRelations.All
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Examples of labelled blob diagrams

Over a field of coefficients a blob diagram is not zero if no label of a twig is.

## Main results

* `PLBlob.LocalRelations.gen_diagram_ne_zero`: blob diagrams that are not zero.
-/

open Function CategoryTheory Opposite FurtherProofs.BlobGluing

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)}

/-- A diagram with blobs is zero if all labels are zero. -/
theorem diagram_zero {K : Type w} [CommRing K] {U : LocalRelations S K} {Q : Finset (Blob X)}
    (hQ : Q.Nonempty) (x : S.Field X) : U.diagram C Q x 0 = 0 := by
  classical
  obtain ⟨t, ht⟩ := Q.exists_minimal hQ
  by_cases hx : U.IsDiagram C Q x 0
  · obtain ⟨f, hf⟩ := exists_linearMap hx ht
    have := (hf 0).symm.trans (map_zero f)
    rwa [ZeroMemClass.coe_zero, show (0 : S.Field t.ball →₀ K) =
      (0 : ∀ b : Blob X, S.Field b.ball →₀ K) t from rfl, update_eq_self] at this
  · exact diagram_eq_zero hx

/-- A field that splits along blobs, with its restrictions as labels. -/
theorem isDiagram_all {K : Type w} [CommRing K] {Q : Finset (Blob X)} {x : S.Field X}
    (hx : S.IsCut Q x) (hC : S.bd x ∈ C) :
    (all S K).IsDiagram C Q x fun b => .single (S.restrict b x) 1 :=
  ⟨⟨hx, hC⟩, fun _ _ => Finsupp.single_mem_supported K _ rfl⟩

variable {K : Type w} [Field K] {U : LocalRelations S K}

/-- A blob diagram is not zero if the labels of the twigs contain its field. -/
theorem gen_diagram_ne_zero {m : ℕ} {B : Fin m ↪ Blob X} {x : S.Field X}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.IsDiagram C (entries B) x v)
    (hv : ∀ t, Minimal (· ∈ entries B) t → v t (S.restrict t x) ≠ 0) :
    gen (U.labels C) B subset_rfl (U.diagram C (entries B) x v) ≠ 0 := by
  obtain ⟨f⟩ : Nonempty (Blob X ≃ (Cardinal.mk (Blob X)).ord.ToType) :=
    Cardinal.eq.1 (by simp)
  obtain ⟨ε, hε⟩ := exists_toSets_gen f (V := U.labels C) (ι := toFields U C) toFields_res B
  intro h0
  have h1 := (hε subset_rfl (U.diagram C (entries B) x v)).symm.trans
    ((congrArg _ h0).trans (map_zero _))
  have h2 := congr($h1 ((entries B).map f.toEmbedding) x)
  have h3 : toFields U C (entries B) (U.diagram C (entries B) x v) x = 0 := by
    obtain rfl | rfl := Int.units_eq_one_or ε <;> simp at h2 <;> exact h2
  rw [toFields_diagram _ hx, if_pos ⟨hx.1, rfl⟩, Finset.prod_eq_zero_iff] at h3
  obtain ⟨t, -, ht⟩ := h3
  exact hv t.1 t.2 ht

/-- Every configuration of blobs gives a blob diagram that is not zero. -/
theorem gen_diagram_all_ne_zero {m : ℕ} {B : Fin m ↪ Blob X} {x : S.Field X}
    (hx : S.IsCut (entries B) x) (hC : S.bd x ∈ C) :
    gen ((all S K).labels C) B subset_rfl
      ((all S K).diagram C (entries B) x fun b => .single (S.restrict b x) 1) ≠ 0 :=
  gen_diagram_ne_zero (isDiagram_all hx hC) fun t _ => by simp

end PLBlob.LocalRelations

end
