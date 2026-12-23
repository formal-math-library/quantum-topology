/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.FlipSplit

/-!
# The state sum under a 1-4 flip

For scalar weights that satisfy the identity `StateSum.IsOneFour`, the state sum of a complex
with ordered vertices is multiplied by the sum of the squares of the weights of the labels when
a positive tetrahedron `(0234)` is replaced by the four tetrahedra `(0123)`, `(0134)`, `(1234)`
(positive) and `(0124)` (negative) around a new vertex `1`: `StateSum.combSum_flip_one_four`,
the case of constant weights of `StateSum.faceSum_flip_one_four`.
-/

open PreAbstractSimplicialComplex

namespace StateSum

/-- A sum over quadruples, as an iterated sum. -/
theorem sum_fin_four_arrow {X M : Type*} [Fintype X] [AddCommMonoid M] (F : (Fin 4 → X) → M) :
    ∑ f, F f = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  simp only [sum_fin_succ_arrow, sum_fin_zero_arrow]

/-- A sum over sextuples, as an iterated sum. -/
theorem sum_fin_six_arrow {X M : Type*} [Fintype X] [AddCommMonoid M] (F : (Fin 6 → X) → M) :
    ∑ f, F f = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, F ![a, b, c, d, e, g] := by
  simp only [sum_fin_succ_arrow, sum_fin_zero_arrow]

variable {k : Type*} [Field k]

/-- The state sum under a 1-4 flip in standard position: the five vertices are the values of a
strictly monotone map `u`, the tetrahedron `(u 0, u 2, u 3, u 4)` is replaced by the cone with
the new vertex `u 1` over its boundary, the two sets of positive orderings agree away from the
flip, the old tetrahedron and three of the new ones are positive and the fourth new one,
`(u 0, u 1, u 2, u 4)`, is negative. -/
theorem faceSum_flip_one_four {J I₀ : Type*} [Fintype J] [Fintype I₀] 
    {gp gn : TetWeights k J I₀} {c : k} {V : Type*} [LinearOrder V] {de : V → V → J → k}
    {β : FaceWeights k J I₀ V}
    {K : PreAbstractSimplicialComplex V} {P P' : Set (Fin 4 → V)} (hfin : K.faces.Finite)
    {u : Fin 5 → V} (hu : StrictMono u) (h : IsOneFourOn (fun i j => de (u i) (u j)) gp gn c)
    (hβ : ∀ a b c : Fin 5, 1 ∈ ({a, b, c} : Finset (Fin 5)) →
      β (u a) (u b) (u c) = fun _ _ _ _ => 1)
 (hfl : K.Flippable {u 0, u 2, u 3, u 4} {u 1})
    (hout : ∀ σ : Fin 4 → V, ¬ {u 0, u 2, u 3, u 4} ⊆ Finset.univ.image σ →
      u 1 ∉ Finset.univ.image σ → (σ ∈ P' ↔ σ ∈ P))
    (h0234 : ![u 0, u 2, u 3, u 4] ∈ P)
    (h0123 : ![u 0, u 1, u 2, u 3] ∈ P') (h0134 : ![u 0, u 1, u 3, u 4] ∈ P')
    (h1234 : ![u 1, u 2, u 3, u 4] ∈ P') (h0124 : ![u 0, u 1, u 2, u 4] ∉ P') :
    faceSum gp gn de β (K.flip {u 0, u 2, u 3, u 4} {u 1}) P' =
      c * faceSum gp gn de β K P := by
  have hs : ({u 0, u 2, u 3, u 4} : Finset V) = Finset.image u {0, 2, 3, 4} := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have ht : ({u 1} : Finset V) = Finset.image u {1} := by
    rw [Finset.image_singleton]
  have hout' : ∀ σ : Fin 4 → V, ¬ Finset.image u {0, 2, 3, 4} ⊆ Finset.univ.image σ →
      ¬ Finset.image u {1} ⊆ Finset.univ.image σ → (σ ∈ P' ↔ σ ∈ P) := by
    intro σ h1 h2
    rw [← hs] at h1
    rw [← ht, Finset.singleton_subset_iff] at h2
    exact hout σ h1 h2
  rw [hs, ht] at hfl ⊢
  have hST : ({0, 2, 3, 4} : Finset (Fin 5)) ∪ {1} = Finset.univ := by decide
  have hui : Function.Injective u := hu.injective
  -- faces shared by the complex and its flip, faces of the complex alone, of the flip alone
  have mc : ∀ A : Finset (Fin 5), (A.Nonempty ∧ ¬ {0, 2, 3, 4} ⊆ A ∧ ¬ {1} ⊆ A) →
      A.image u ∈ (K ⊓ K.flip (Finset.image u {0, 2, 3, 4}) (Finset.image u {1})).faces :=
    fun A hA => image_mem_inf_flip hui hfl hST hA.1 hA.2.1 hA.2.2
  have mo : ∀ A : Finset (Fin 5), ({0, 2, 3, 4} ⊆ A ∧ ¬ {1} ⊆ A) → A.image u ∈ K.faces :=
    fun A hA => image_mem_of_subset hui hfl hST hA.1 hA.2
  have mn : ∀ A : Finset (Fin 5), ({1} ⊆ A ∧ ¬ {0, 2, 3, 4} ⊆ A) →
      A.image u ∈ (K.flip (Finset.image u {0, 2, 3, 4}) (Finset.image u {1})).faces :=
    fun A hA => image_mem_flip_of_subset hui hfl hST hA.1 hA.2
  -- the shared edges and triangles of the five vertices
  let c02 := OrdEdge.ofIndex hu 0 2 (by decide) (mc _ (by decide))
  let c03 := OrdEdge.ofIndex hu 0 3 (by decide) (mc _ (by decide))
  let c04 := OrdEdge.ofIndex hu 0 4 (by decide) (mc _ (by decide))
  let c23 := OrdEdge.ofIndex hu 2 3 (by decide) (mc _ (by decide))
  let c24 := OrdEdge.ofIndex hu 2 4 (by decide) (mc _ (by decide))
  let c34 := OrdEdge.ofIndex hu 3 4 (by decide) (mc _ (by decide))
  let c023 := OrdTriangle.ofIndex hu 0 2 3 (by decide) (by decide) (mc _ (by decide))
  let c024 := OrdTriangle.ofIndex hu 0 2 4 (by decide) (by decide) (mc _ (by decide))
  let c034 := OrdTriangle.ofIndex hu 0 3 4 (by decide) (by decide) (mc _ (by decide))
  let c234 := OrdTriangle.ofIndex hu 2 3 4 (by decide) (by decide) (mc _ (by decide))
  -- the simplices of the complex alone
  let oE : Fin 0 → K.OrdEdge := ![]
  let oT : Fin 0 → K.OrdTriangle := ![]
  let oΘ : Fin 1 → K.OrdTetrahedron :=
    ![OrdTetrahedron.ofIndex hu 0 2 3 4 (by decide) (by decide) (by decide) (mo _ (by decide))]
  -- the simplices of the flip alone
  let oE' : Fin 4 → (K.flip (Finset.image u {0, 2, 3, 4}) (Finset.image u {1})).OrdEdge :=
    ![OrdEdge.ofIndex hu 0 1 (by decide) (mn _ (by decide)),
      OrdEdge.ofIndex hu 1 2 (by decide) (mn _ (by decide)),
      OrdEdge.ofIndex hu 1 3 (by decide) (mn _ (by decide)),
      OrdEdge.ofIndex hu 1 4 (by decide) (mn _ (by decide))]
  let oT' : Fin 6 → (K.flip (Finset.image u {0, 2, 3, 4}) (Finset.image u {1})).OrdTriangle :=
    ![OrdTriangle.ofIndex hu 0 1 2 (by decide) (by decide) (mn _ (by decide)),
      OrdTriangle.ofIndex hu 0 1 3 (by decide) (by decide) (mn _ (by decide)),
      OrdTriangle.ofIndex hu 0 1 4 (by decide) (by decide) (mn _ (by decide)),
      OrdTriangle.ofIndex hu 1 2 3 (by decide) (by decide) (mn _ (by decide)),
      OrdTriangle.ofIndex hu 1 2 4 (by decide) (by decide) (mn _ (by decide)),
      OrdTriangle.ofIndex hu 1 3 4 (by decide) (by decide) (mn _ (by decide))]
  let oΘ' :
      Fin 4 → (K.flip (Finset.image u {0, 2, 3, 4}) (Finset.image u {1})).OrdTetrahedron :=
    ![OrdTetrahedron.ofIndex hu 0 1 2 3 (by decide) (by decide) (by decide) (mn _ (by decide)),
      OrdTetrahedron.ofIndex hu 0 1 3 4 (by decide) (by decide) (by decide) (mn _ (by decide)),
      OrdTetrahedron.ofIndex hu 1 2 3 4 (by decide) (by decide) (by decide) (mn _ (by decide)),
      OrdTetrahedron.ofIndex hu 0 1 2 4 (by decide) (by decide) (by decide) (mn _ (by decide))]
  -- the lists are complete
  have hE : Function.Bijective (Sum.elim (OrdEdge.incl inf_le_left) oE) :=
    OrdEdge.bijective_elim_of_flip_left hui hfl hST ![] oE (fun i => i.elim0) (by decide)
      (by decide) (by decide)
  have hT : Function.Bijective (Sum.elim (OrdTriangle.incl inf_le_left) oT) :=
    OrdTriangle.bijective_elim_of_flip_left hui hfl hST ![] oT (fun i => i.elim0) (by decide)
      (by decide) (by decide)
  have hΘ : Function.Bijective (Sum.elim (OrdTetrahedron.incl inf_le_left) oΘ) :=
    OrdTetrahedron.bijective_elim_of_flip_left hui hfl hST ![{0, 2, 3, 4}] oΘ
      (fun i => by fin_cases i; exact OrdTetrahedron.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  have hE' : Function.Bijective (Sum.elim (OrdEdge.incl inf_le_right) oE') :=
    OrdEdge.bijective_elim_of_flip_right hui hfl hST ![{0, 1}, {1, 2}, {1, 3}, {1, 4}] oE'
      (fun i => by fin_cases i <;> exact OrdEdge.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  have hT' : Function.Bijective (Sum.elim (OrdTriangle.incl inf_le_right) oT') :=
    OrdTriangle.bijective_elim_of_flip_right hui hfl hST
      ![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}] oT'
      (fun i => by fin_cases i <;> exact OrdTriangle.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  have hΘ' : Function.Bijective (Sum.elim (OrdTetrahedron.incl inf_le_right) oΘ') :=
    OrdTetrahedron.bijective_elim_of_flip_right hui hfl hST
      ![{0, 1, 2, 3}, {0, 1, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 4}] oΘ'
      (fun i => by fin_cases i <;> exact OrdTetrahedron.verts_eq_image rfl)
      (by decide) (by decide) (by decide)
  -- the weights of the five tetrahedra
  have w0234 : ∀ ℓ s, tetScalar gp gn P ℓ s (oΘ 0) =
      gp (ℓ (OrdEdge.incl inf_le_left c02)) (ℓ (OrdEdge.incl inf_le_left c03))
        (ℓ (OrdEdge.incl inf_le_left c23)) (ℓ (OrdEdge.incl inf_le_left c34))
        (ℓ (OrdEdge.incl inf_le_left c24)) (ℓ (OrdEdge.incl inf_le_left c04))
        (s (OrdTriangle.incl inf_le_left c234)) (s (OrdTriangle.incl inf_le_left c034))
        (s (OrdTriangle.incl inf_le_left c024)) (s (OrdTriangle.incl inf_le_left c023)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h0234
  have w0123 : ∀ ℓ s, tetScalar gp gn P' ℓ s (oΘ' 0) =
      gp (ℓ (oE' 0)) (ℓ (OrdEdge.incl inf_le_right c02)) (ℓ (oE' 1))
        (ℓ (OrdEdge.incl inf_le_right c23)) (ℓ (oE' 2)) (ℓ (OrdEdge.incl inf_le_right c03))
        (s (oT' 3)) (s (OrdTriangle.incl inf_le_right c023)) (s (oT' 1)) (s (oT' 0)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h0123
  have w0134 : ∀ ℓ s, tetScalar gp gn P' ℓ s (oΘ' 1) =
      gp (ℓ (oE' 0)) (ℓ (OrdEdge.incl inf_le_right c03)) (ℓ (oE' 2))
        (ℓ (OrdEdge.incl inf_le_right c34)) (ℓ (oE' 3)) (ℓ (OrdEdge.incl inf_le_right c04))
        (s (oT' 5)) (s (OrdTriangle.incl inf_le_right c034)) (s (oT' 2)) (s (oT' 1)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h0134
  have w1234 : ∀ ℓ s, tetScalar gp gn P' ℓ s (oΘ' 2) =
      gp (ℓ (oE' 1)) (ℓ (oE' 2)) (ℓ (OrdEdge.incl inf_le_right c23))
        (ℓ (OrdEdge.incl inf_le_right c34)) (ℓ (OrdEdge.incl inf_le_right c24)) (ℓ (oE' 3))
        (s (OrdTriangle.incl inf_le_right c234)) (s (oT' 5)) (s (oT' 4)) (s (oT' 3)) :=
    fun ℓ s => tetScalar_of_mem ℓ s h1234
  have w0124 : ∀ ℓ s, tetScalar gp gn P' ℓ s (oΘ' 3) =
      gn (ℓ (oE' 0)) (ℓ (OrdEdge.incl inf_le_right c02)) (ℓ (oE' 1))
        (ℓ (OrdEdge.incl inf_le_right c24)) (ℓ (oE' 3)) (ℓ (OrdEdge.incl inf_le_right c04))
        (s (oT' 4)) (s (OrdTriangle.incl inf_le_right c024)) (s (oT' 2)) (s (oT' 0)) :=
    fun ℓ s => tetScalar_of_notMem ℓ s h0124
  have hT1' : ∀ i ℓ s, faceScalar β ℓ s (oT' i) = 1 := by
    intro i ℓ s
    fin_cases i <;> exact congrFun (congrFun (congrFun (congrFun (hβ _ _ _ (by decide)) _) _) _) _
  refine faceSum_flip_eq_mul hfin hfl hout' hE hT hΘ hE' hT' hΘ' de β gp gn _
    (fun i => i.elim0) hT1' ?_
  intro ℓc sc hne
  simp only [Fin.prod_univ_four, Fin.prod_univ_one, Fin.prod_univ_zero, w0234, w0123, w0134,
    w1234, w0124, glue_apply_left, glue_apply_right]
  simp only [sum_fin_zero_arrow, one_mul]
  rw [sum_fin_four_arrow]
  simp only [sum_fin_six_arrow]
  exact h (ℓc c02) (ℓc c03) (ℓc c04) (ℓc c23) (ℓc c24) (ℓc c34) (sc c023) (sc c024) (sc c034)
    (sc c234) (hne c02) (hne c03) (hne c04) (hne c23) (hne c24) (hne c34)

/-- The state sum under a 1-4 flip in standard position: the five vertices are the values of a
strictly monotone map `u`, the tetrahedron `(u 0, u 2, u 3, u 4)` is replaced by the cone with
the new vertex `u 1` over its boundary, the two sets of positive orderings agree away from the
flip, the old tetrahedron and three of the new ones are positive and the fourth new one,
`(u 0, u 1, u 2, u 4)`, is negative. -/
theorem combSum_flip_one_four {J I₀ : Type*} [Fintype J] [Fintype I₀] {d : J → k}
    {gp gn : TetWeights k J I₀} (h : IsOneFour d gp gn) {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} {P P' : Set (Fin 4 → V)} (hfin : K.faces.Finite)
    {u : Fin 5 → V} (hu : StrictMono u) (hfl : K.Flippable {u 0, u 2, u 3, u 4} {u 1})
    (hout : ∀ σ : Fin 4 → V, ¬ {u 0, u 2, u 3, u 4} ⊆ Finset.univ.image σ →
      u 1 ∉ Finset.univ.image σ → (σ ∈ P' ↔ σ ∈ P))
    (h0234 : ![u 0, u 2, u 3, u 4] ∈ P)
    (h0123 : ![u 0, u 1, u 2, u 3] ∈ P') (h0134 : ![u 0, u 1, u 3, u 4] ∈ P')
    (h1234 : ![u 1, u 2, u 3, u 4] ∈ P') (h0124 : ![u 0, u 1, u 2, u 4] ∉ P') :
    combSum d gp gn (K.flip {u 0, u 2, u 3, u 4} {u 1}) P' =
      (∑ j, d j ^ 2) * combSum d gp gn K P := by
  simp only [← faceSum_const]
  exact faceSum_flip_one_four hfin hu h.isOneFourOn (fun _ _ _ _ => rfl) hfl hout h0234 h0123
    h0134 h1234 h0124

end StateSum
