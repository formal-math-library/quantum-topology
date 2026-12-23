import Canon.Lemmas.StatementNotions.PLBlobChain.Basic
import Canon.Lemmas.StatementNotions.PLBlobLabels.Maps
import Canon.Lemmas.StatementNotions.SignedTuples.Maps

/-!
# Uniting blob diagrams

Uniting blob diagrams on two manifolds gives a chain map from the tensor product of their blob
complexes to the blob complex of the disjoint union.

## Main definitions

* `PLBlob.LocalRelations.sumDiagrams U h hC Q Q'`: the bilinear map on the diagrams on the blobs `Q`
  and `Q'`.
* `PLBlob.LocalRelations.sumHom U h hC`: the chain map.
-/

open Function CategoryTheory MonoidalCategory Opposite PLTopology FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)
  {X Y Z : Manifold (n + 1)} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
  {C : Set (S.Field X.boundary)} {C' : Set (S.Field Y.boundary)} {C'' : Set (S.Field Z.boundary)}
  (hC : ∀ x y z, S.Restricts i z x → S.Restricts j z y → S.bd x ∈ C → S.bd y ∈ C' → S.bd z ∈ C'')

theorem mem_join_sumEmb {Q : Finset (Blob X)} {Q' : Finset (Blob Y)} (b : Blob Z) :
    b ∈ join (Blob.sumEmb h) Q Q' ↔ (∃ a ∈ Q, a.push h.isPart = b) ∨
      ∃ a ∈ Q', a.push (IsSum.symm h).isPart = b := by
  simp [Blob.sumEmb]

/-- The bilinear map that unites labelled diagrams on two manifolds. -/
def sumDiagrams (Q : Finset (Blob X)) (Q' : Finset (Blob Y)) :
    U.Labels C Q →ₗ[K] U.Labels C' Q' →ₗ[K] U.Labels C'' (join (Blob.sumEmb h) Q Q') :=
  (exists_isUnion h hC (mem_join_sumEmb h)).choose

theorem isUnion_sumDiagrams (Q : Finset (Blob X)) (Q' : Finset (Blob Y)) :
    IsUnion i j (U.sumDiagrams h hC Q Q') :=
  (exists_isUnion h hC (mem_join_sumEmb h)).choose_spec

theorem sumDiagrams_res {P Q : Finset (Blob X)} {P' Q' : Finset (Blob Y)} (hP : P ⊆ Q)
    (hP' : P' ⊆ Q') (x : (U.labels C).obj (op Q)) (y : (U.labels C').obj (op Q')) :
    U.sumDiagrams h hC P P' (res (U.labels C) hP x) (res (U.labels C') hP' y) =
      res (U.labels C'') (join_mono (Blob.sumEmb h) hP hP') (U.sumDiagrams h hC Q Q' x y) := by
  have h₁ (y : (U.labels C').obj (op P')) := res_comm_of_forget (V := U.labels C)
    (W := U.labels C'') (J := fun Q => join (Blob.sumEmb h) Q P')
    (τ := fun Q x => U.sumDiagrams h hC Q P' x y)
    (fun h => join_mono _ h subset_rfl) (fun {Q P a} ha hQ hPQ x => by
      have ha' : a.push h.isPart ∉ join (Blob.sumEmb h) P P' := fun h' =>
        ha (Finset.inl_mem_disjSum.1 ((Finset.mem_map' (a := .inl a) (Blob.sumEmb h)).1 h'))
      have hQ' (b) : b ∈ join (Blob.sumEmb h) Q P' ↔ b = a.push h.isPart ∨
          b ∈ join (Blob.sumEmb h) P P' := by
        simp only [mem_join_sumEmb, hQ, or_and_right, exists_or, exists_eq_left, eq_comm (a := b),
          or_assoc]
      exact congr($(IsUnion.forget_left h hC (mem_join_sumEmb h) (mem_join_sumEmb h) hQ
        (U.isUnion_sumDiagrams h hC Q P') (U.isUnion_sumDiagrams h hC P P') (isForget_res ha hQ hPQ)
          (isForget_res ha' hQ' (join_mono _ hPQ subset_rfl))) x y)) hP x
  have h₂ (x : (U.labels C).obj (op Q)) := res_comm_of_forget (V := U.labels C')
    (W := U.labels C'') (J := fun Q' => join (Blob.sumEmb h) Q Q')
    (τ := fun Q' y => U.sumDiagrams h hC Q Q' x y)
    (fun h => join_mono _ subset_rfl h) (fun {Q' P a} ha hQ hPQ y => by
      have ha' : a.push (IsSum.symm h).isPart ∉ join (Blob.sumEmb h) Q P := fun h' =>
        ha (Finset.inr_mem_disjSum.1 ((Finset.mem_map' (a := .inr a) (Blob.sumEmb h)).1 h'))
      have hQ' (b) : b ∈ join (Blob.sumEmb h) Q Q' ↔
          b = a.push (IsSum.symm h).isPart ∨ b ∈ join (Blob.sumEmb h) Q P := by
        simp only [mem_join_sumEmb, hQ, or_and_right, exists_or, exists_eq_left, eq_comm (a := b)]
        exact or_left_comm
      exact congr($(IsUnion.forget_right h hC (mem_join_sumEmb h) (mem_join_sumEmb h) hQ
        (U.isUnion_sumDiagrams h hC Q Q') (U.isUnion_sumDiagrams h hC Q P) (isForget_res ha hQ hPQ)
          (isForget_res ha' hQ' (join_mono _ subset_rfl hPQ))) x y)) hP' y
  exact (h₁ _).trans ((congrArg _ (h₂ x)).trans (res_res (U.labels C'') _ _ _))

include h in
/-- Blobs of one summand have no label from the other one. -/
theorem pushLabels_right_eq_zero (u : ∀ b : Blob Y, S.Field b.ball →₀ K) (a : Blob X) :
    S.pushLabels j u (a.push h.isPart) = 0 :=
  pushLabels_eq_zero (IsSum.symm h).isPart fun b hb =>
    (Blob.not_le_push h.isPart (Blob.range_map_push_subset h b) a).1 hb.le

/-- The blobs of two diagrams that are united, and their labels. -/
theorem eq_append_iff {p q : ℕ} {B : Fin p ↪ Blob X} {B' : Fin q ↪ Blob Y}
    {D : Fin (p + q) ↪ Blob Z} {v : ∀ b : Blob X, S.Field b.ball →₀ K} {u}
    {w : ∀ b : Blob Z, S.Field b.ball →₀ K} :
    ((∀ l, (B l).push h.isPart = D (Fin.castAdd q l) ∧
        w (D (Fin.castAdd q l)) = S.pushLabels i v (D (Fin.castAdd q l))) ∧
      ∀ l, (B' l).push (IsSum.symm h).isPart = D (Fin.natAdd p l) ∧
        w (D (Fin.natAdd p l)) = S.pushLabels j u (D (Fin.natAdd p l))) ↔
      D = append (Blob.sumEmb h) rfl B B' ∧
        ∀ l, w (D l) = S.pushLabels i v (D l) + S.pushLabels j u (D l) := by
  constructor
  · rintro ⟨hB, hB'⟩
    refine ⟨DFunLike.ext _ _ fun l => ?_, fun l => ?_⟩
    · obtain ⟨l, rfl⟩ := (places (rfl : p + q = p + q)).surjective l
      rw [append_places]
      obtain l | l := l
      · exact (hB l).1.symm
      · exact (hB' l).1.symm
    · obtain ⟨l, rfl⟩ := (places (rfl : p + q = p + q)).surjective l
      obtain l | l := l
      · have := pushLabels_right_eq_zero (S := S) h u (B l)
        rw [(hB l).1] at this
        exact (hB l).2.trans ((congrArg (_ + ·) this).trans (add_zero _)).symm
      · have := pushLabels_right_eq_zero (S := S) (IsSum.symm h) v (B' l)
        rw [(hB' l).1] at this
        exact (hB' l).2.trans ((congrArg (· + _) this).trans (zero_add _)).symm
  · rintro ⟨rfl, hw⟩
    refine ⟨fun l => ?_, fun l => ?_⟩
    · have hl : (B l).push h.isPart = append (Blob.sumEmb h) rfl B B' (Fin.castAdd q l) :=
        (append_places (Blob.sumEmb h) rfl B B' (.inl l)).symm
      have := pushLabels_right_eq_zero (S := S) h u (B l)
      rw [hl] at this
      exact ⟨hl, (hw _).trans ((congrArg (_ + ·) this).trans (add_zero _))⟩
    · have hl : (B' l).push (IsSum.symm h).isPart =
          append (Blob.sumEmb h) rfl B B' (Fin.natAdd p l) :=
        (append_places (Blob.sumEmb h) rfl B B' (.inr l)).symm
      have := pushLabels_right_eq_zero (S := S) (IsSum.symm h) v (B' l)
      rw [hl] at this
      exact ⟨hl, (hw _).trans ((congrArg (· + _) this).trans (zero_add _))⟩

/-- The chain map that unites blob diagrams. -/
def sumHom : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex C'' :=
  SignedTuples.product (e := Blob.sumEmb h) (τ := U.sumDiagrams h hC) fun hP hP' x y =>
    U.sumDiagrams_res h hC hP hP' x y

theorem pairing_sumHom_chain {p q m : ℕ} (hm : p + q = m) {B : Fin p ↪ Blob X}
    {B' : Fin q ↪ Blob Y} {x v y u z} (hx : U.IsDiagram C (entries B) x v)
    (hy : U.IsDiagram C' (entries B') y u) (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) :
    pairing (U.sumHom h hC) hm (U.chain C B x v) (U.chain C' B' y u) =
      U.chain C'' (append (Blob.sumEmb h) hm B B') z fun c =>
        S.pushLabels i v c + S.pushLabels j u c :=
  (pairing_product _ hm B subset_rfl _ B' subset_rfl _).trans ((congrArg _
    (U.isUnion_sumDiagrams h hC _ _ x v y u z hx hy hxz hyz)).trans (gen_diagram
      (entries_append ..)))

end PLBlob.LocalRelations

end
