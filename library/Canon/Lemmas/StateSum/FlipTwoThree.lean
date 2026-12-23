/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.FlipSplit

/-!
# The state sum is unchanged by a 2-3 flip

For scalar weights that satisfy the identity `StateSum.IsTwoThree`, the state sum of a complex
with ordered vertices does not change when two positive tetrahedra `(0234)`, `(0124)` glued along
the triangle `(024)` are replaced by the three positive tetrahedra `(0123)`, `(0134)`, `(1234)`
around the new edge `(13)`: `StateSum.combSum_flip_two_three`, the case of constant weights of
`StateSum.faceSum_flip_two_three`.
-/

open PreAbstractSimplicialComplex

namespace StateSum

variable {k : Type*} [Field k]

/-- Invariance of the state sum under a 2-3 flip in standard position: the five vertices are
the values of a strictly monotone map `u`, the triangle `(u 0, u 2, u 4)` is replaced by the
edge `(u 1, u 3)`, the two sets of positive orderings agree away from the flip, and the two old
and the three new tetrahedra are positive and the triangles of the move have trivial weight. -/
theorem faceSum_flip_two_three {J I₀ : Type*} [Fintype J] [Fintype I₀] 
    {gp gn : TetWeights k J I₀} {V : Type*} [LinearOrder V] {de : V → V → J → k}
    {β : FaceWeights k J I₀ V}
    {K : PreAbstractSimplicialComplex V} {P P' : Set (Fin 4 → V)} (hfin : K.faces.Finite)
    {u : Fin 5 → V} (hu : StrictMono u) (h : IsTwoThreeOn (fun i j => de (u i) (u j)) gp)
    (hβ : ∀ a b c : Fin 5, {0, 2, 4} ⊆ ({a, b, c} : Finset (Fin 5)) ∨
      {1, 3} ⊆ ({a, b, c} : Finset (Fin 5)) → β (u a) (u b) (u c) = fun _ _ _ _ => 1)
 (hfl : K.Flippable {u 0, u 2, u 4} {u 1, u 3})
    (hout : ∀ σ : Fin 4 → V, ¬ {u 0, u 2, u 4} ⊆ Finset.univ.image σ →
      ¬ {u 1, u 3} ⊆ Finset.univ.image σ → (σ ∈ P' ↔ σ ∈ P))
    (h0234 : ![u 0, u 2, u 3, u 4] ∈ P) (h0124 : ![u 0, u 1, u 2, u 4] ∈ P)
    (h0123 : ![u 0, u 1, u 2, u 3] ∈ P') (h0134 : ![u 0, u 1, u 3, u 4] ∈ P')
    (h1234 : ![u 1, u 2, u 3, u 4] ∈ P') :
    faceSum gp gn de β (K.flip {u 0, u 2, u 4} {u 1, u 3}) P' =
      faceSum gp gn de β K P := by
  have hs : ({u 0, u 2, u 4} : Finset V) = Finset.image u {0, 2, 4} := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have ht : ({u 1, u 3} : Finset V) = Finset.image u {1, 3} := by
    rw [Finset.image_insert, Finset.image_singleton]
  rw [hs, ht] at hfl hout ⊢
  have hST : ({0, 2, 4} : Finset (Fin 5)) ∪ {1, 3} = Finset.univ := by decide
  have hui : Function.Injective u := hu.injective
  -- faces shared by the complex and its flip, faces of the complex alone, of the flip alone
  have mc : ∀ A : Finset (Fin 5), (A.Nonempty ∧ ¬ {0, 2, 4} ⊆ A ∧ ¬ {1, 3} ⊆ A) →
      A.image u ∈ (K ⊓ K.flip (Finset.image u {0, 2, 4}) (Finset.image u {1, 3})).faces :=
    fun A hA => image_mem_inf_flip hui hfl hST hA.1 hA.2.1 hA.2.2
  have mo : ∀ A : Finset (Fin 5), ({0, 2, 4} ⊆ A ∧ ¬ {1, 3} ⊆ A) → A.image u ∈ K.faces :=
    fun A hA => image_mem_of_subset hui hfl hST hA.1 hA.2
  have mn : ∀ A : Finset (Fin 5), ({1, 3} ⊆ A ∧ ¬ {0, 2, 4} ⊆ A) →
      A.image u ∈ (K.flip (Finset.image u {0, 2, 4}) (Finset.image u {1, 3})).faces :=
    fun A hA => image_mem_flip_of_subset hui hfl hST hA.1 hA.2
  -- the shared edges and triangles of the five vertices
  let c01 := OrdEdge.ofIndex hu 0 1 (by decide) (mc _ (by decide))
  let c02 := OrdEdge.ofIndex hu 0 2 (by decide) (mc _ (by decide))
  let c03 := OrdEdge.ofIndex hu 0 3 (by decide) (mc _ (by decide))
  let c04 := OrdEdge.ofIndex hu 0 4 (by decide) (mc _ (by decide))
  let c12 := OrdEdge.ofIndex hu 1 2 (by decide) (mc _ (by decide))
  let c14 := OrdEdge.ofIndex hu 1 4 (by decide) (mc _ (by decide))
  let c23 := OrdEdge.ofIndex hu 2 3 (by decide) (mc _ (by decide))
  let c24 := OrdEdge.ofIndex hu 2 4 (by decide) (mc _ (by decide))
  let c34 := OrdEdge.ofIndex hu 3 4 (by decide) (mc _ (by decide))
  let c012 := OrdTriangle.ofIndex hu 0 1 2 (by decide) (by decide) (mc _ (by decide))
  let c014 := OrdTriangle.ofIndex hu 0 1 4 (by decide) (by decide) (mc _ (by decide))
  let c023 := OrdTriangle.ofIndex hu 0 2 3 (by decide) (by decide) (mc _ (by decide))
  let c034 := OrdTriangle.ofIndex hu 0 3 4 (by decide) (by decide) (mc _ (by decide))
  let c124 := OrdTriangle.ofIndex hu 1 2 4 (by decide) (by decide) (mc _ (by decide))
  let c234 := OrdTriangle.ofIndex hu 2 3 4 (by decide) (by decide) (mc _ (by decide))
  -- the simplices of the complex alone
  let oE : Fin 0 → K.OrdEdge := ![]
  let oT : Fin 1 → K.OrdTriangle :=
    ![OrdTriangle.ofIndex hu 0 2 4 (by decide) (by decide) (mo _ (by decide))]
  let oΘ : Fin 2 → K.OrdTetrahedron :=
    ![OrdTetrahedron.ofIndex hu 0 2 3 4 (by decide) (by decide) (by decide) (mo _ (by decide)),
      OrdTetrahedron.ofIndex hu 0 1 2 4 (by decide) (by decide) (by decide) (mo _ (by decide))]
  -- the simplices of the flip alone
  let oE' : Fin 1 → (K.flip (Finset.image u {0, 2, 4}) (Finset.image u {1, 3})).OrdEdge :=
    ![OrdEdge.ofIndex hu 1 3 (by decide) (mn _ (by decide))]
  let oT' : Fin 3 → (K.flip (Finset.image u {0, 2, 4}) (Finset.image u {1, 3})).OrdTriangle :=
    ![OrdTriangle.ofIndex hu 1 2 3 (by decide) (by decide) (mn _ (by decide)),
      OrdTriangle.ofIndex hu 0 1 3 (by decide) (by decide) (mn _ (by decide)),
      OrdTriangle.ofIndex hu 1 3 4 (by decide) (by decide) (mn _ (by decide))]
  let oΘ' :
      Fin 3 → (K.flip (Finset.image u {0, 2, 4}) (Finset.image u {1, 3})).OrdTetrahedron :=
    ![OrdTetrahedron.ofIndex hu 0 1 2 3 (by decide) (by decide) (by decide) (mn _ (by decide)),
      OrdTetrahedron.ofIndex hu 0 1 3 4 (by decide) (by decide) (by decide) (mn _ (by decide)),
      OrdTetrahedron.ofIndex hu 1 2 3 4 (by decide) (by decide) (by decide) (mn _ (by decide))]
  -- the lists are complete
  have hE : Function.Bijective (Sum.elim (OrdEdge.incl inf_le_left) oE) :=
    OrdEdge.bijective_elim_of_flip_left hui hfl hST ![] oE (fun i => i.elim0) (by decide)
      (by decide) (by decide)
  have hT : Function.Bijective (Sum.elim (OrdTriangle.incl inf_le_left) oT) :=
    OrdTriangle.bijective_elim_of_flip_left hui hfl hST ![{0, 2, 4}] oT
      (fun i => by fin_cases i; exact OrdTriangle.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  have hΘ : Function.Bijective (Sum.elim (OrdTetrahedron.incl inf_le_left) oΘ) :=
    OrdTetrahedron.bijective_elim_of_flip_left hui hfl hST ![{0, 2, 3, 4}, {0, 1, 2, 4}] oΘ
      (fun i => by fin_cases i <;> exact OrdTetrahedron.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  have hE' : Function.Bijective (Sum.elim (OrdEdge.incl inf_le_right) oE') :=
    OrdEdge.bijective_elim_of_flip_right hui hfl hST ![{1, 3}] oE'
      (fun i => by fin_cases i; exact OrdEdge.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  have hT' : Function.Bijective (Sum.elim (OrdTriangle.incl inf_le_right) oT') :=
    OrdTriangle.bijective_elim_of_flip_right hui hfl hST ![{1, 2, 3}, {0, 1, 3}, {1, 3, 4}] oT'
      (fun i => by fin_cases i <;> exact OrdTriangle.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  have hΘ' : Function.Bijective (Sum.elim (OrdTetrahedron.incl inf_le_right) oΘ') :=
    OrdTetrahedron.bijective_elim_of_flip_right hui hfl hST
      ![{0, 1, 2, 3}, {0, 1, 3, 4}, {1, 2, 3, 4}] oΘ'
      (fun i => by fin_cases i <;> exact OrdTetrahedron.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  -- the weights of the five tetrahedra
  have w0234 : ∀ ℓ s, tetScalar gp gn P ℓ s (oΘ 0) =
      gp (ℓ (OrdEdge.incl inf_le_left c02)) (ℓ (OrdEdge.incl inf_le_left c03))
        (ℓ (OrdEdge.incl inf_le_left c23)) (ℓ (OrdEdge.incl inf_le_left c34))
        (ℓ (OrdEdge.incl inf_le_left c24)) (ℓ (OrdEdge.incl inf_le_left c04))
        (s (OrdTriangle.incl inf_le_left c234)) (s (OrdTriangle.incl inf_le_left c034))
        (s (oT 0)) (s (OrdTriangle.incl inf_le_left c023)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h0234
  have w0124 : ∀ ℓ s, tetScalar gp gn P ℓ s (oΘ 1) =
      gp (ℓ (OrdEdge.incl inf_le_left c01)) (ℓ (OrdEdge.incl inf_le_left c02))
        (ℓ (OrdEdge.incl inf_le_left c12)) (ℓ (OrdEdge.incl inf_le_left c24))
        (ℓ (OrdEdge.incl inf_le_left c14)) (ℓ (OrdEdge.incl inf_le_left c04))
        (s (OrdTriangle.incl inf_le_left c124)) (s (oT 0))
        (s (OrdTriangle.incl inf_le_left c014)) (s (OrdTriangle.incl inf_le_left c012)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h0124
  have w0123 : ∀ ℓ s, tetScalar gp gn P' ℓ s (oΘ' 0) =
      gp (ℓ (OrdEdge.incl inf_le_right c01)) (ℓ (OrdEdge.incl inf_le_right c02))
        (ℓ (OrdEdge.incl inf_le_right c12)) (ℓ (OrdEdge.incl inf_le_right c23))
        (ℓ (oE' 0)) (ℓ (OrdEdge.incl inf_le_right c03))
        (s (oT' 0)) (s (OrdTriangle.incl inf_le_right c023))
        (s (oT' 1)) (s (OrdTriangle.incl inf_le_right c012)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h0123
  have w0134 : ∀ ℓ s, tetScalar gp gn P' ℓ s (oΘ' 1) =
      gp (ℓ (OrdEdge.incl inf_le_right c01)) (ℓ (OrdEdge.incl inf_le_right c03))
        (ℓ (oE' 0)) (ℓ (OrdEdge.incl inf_le_right c34))
        (ℓ (OrdEdge.incl inf_le_right c14)) (ℓ (OrdEdge.incl inf_le_right c04))
        (s (oT' 2)) (s (OrdTriangle.incl inf_le_right c034))
        (s (OrdTriangle.incl inf_le_right c014)) (s (oT' 1)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h0134
  have w1234 : ∀ ℓ s, tetScalar gp gn P' ℓ s (oΘ' 2) =
      gp (ℓ (OrdEdge.incl inf_le_right c12)) (ℓ (oE' 0))
        (ℓ (OrdEdge.incl inf_le_right c23)) (ℓ (OrdEdge.incl inf_le_right c34))
        (ℓ (OrdEdge.incl inf_le_right c24)) (ℓ (OrdEdge.incl inf_le_right c14))
        (s (OrdTriangle.incl inf_le_right c234)) (s (oT' 2))
        (s (OrdTriangle.incl inf_le_right c124)) (s (oT' 0)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h1234
  have hT1 : ∀ i ℓ s, faceScalar β ℓ s (oT i) = 1 := by
    intro i ℓ s
    fin_cases i
    exact congrFun (congrFun (congrFun (congrFun (hβ 0 2 4 (by decide)) _) _) _) _
  have hT1' : ∀ i ℓ s, faceScalar β ℓ s (oT' i) = 1 := by
    intro i ℓ s
    fin_cases i
    · exact congrFun (congrFun (congrFun (congrFun (hβ 1 2 3 (by decide)) _) _) _) _
    · exact congrFun (congrFun (congrFun (congrFun (hβ 0 1 3 (by decide)) _) _) _) _
    · exact congrFun (congrFun (congrFun (congrFun (hβ 1 3 4 (by decide)) _) _) _) _
  have key := faceSum_flip_eq_mul hfin hfl hout hE hT hΘ hE' hT' hΘ' de β gp gn 1 hT1 hT1' ?_
  · rwa [one_mul] at key
  · intro ℓc sc hne
    simp only [sum_fin_succ_arrow, sum_fin_zero_arrow, Fin.prod_univ_three, Fin.prod_univ_two,
      Fin.prod_univ_one, Fin.prod_univ_zero, w0234, w0124, w0123, w0134, w1234,
      glue_apply_left, glue_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul]
    exact (h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hne c01) (hne c02) (hne c03) (hne c04) (hne c12)
      (hne c14) (hne c23) (hne c24) (hne c34)).symm

/-- Invariance of the state sum under a 2-3 flip in standard position: the five vertices are
the values of a strictly monotone map `u`, the triangle `(u 0, u 2, u 4)` is replaced by the
edge `(u 1, u 3)`, the two sets of positive orderings agree away from the flip, and the two old
and the three new tetrahedra are positive. -/
theorem combSum_flip_two_three {J I₀ : Type*} [Fintype J] [Fintype I₀] {d : J → k}
    {gp gn : TetWeights k J I₀} (h : IsTwoThree d gp) {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} {P P' : Set (Fin 4 → V)} (hfin : K.faces.Finite)
    {u : Fin 5 → V} (hu : StrictMono u) (hfl : K.Flippable {u 0, u 2, u 4} {u 1, u 3})
    (hout : ∀ σ : Fin 4 → V, ¬ {u 0, u 2, u 4} ⊆ Finset.univ.image σ →
      ¬ {u 1, u 3} ⊆ Finset.univ.image σ → (σ ∈ P' ↔ σ ∈ P))
    (h0234 : ![u 0, u 2, u 3, u 4] ∈ P) (h0124 : ![u 0, u 1, u 2, u 4] ∈ P)
    (h0123 : ![u 0, u 1, u 2, u 3] ∈ P') (h0134 : ![u 0, u 1, u 3, u 4] ∈ P')
    (h1234 : ![u 1, u 2, u 3, u 4] ∈ P') :
    combSum d gp gn (K.flip {u 0, u 2, u 4} {u 1, u 3}) P' = combSum d gp gn K P := by
  simp only [← faceSum_const]
  exact faceSum_flip_two_three hfin hu h.isTwoThreeOn (fun _ _ _ _ => rfl) hfl hout h0234 h0124
    h0123 h0134 h1234

end StateSum
