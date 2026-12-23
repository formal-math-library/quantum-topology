/-
The coaction of `O_{q²}(SL(2))` on the stated skein module of a surface at a boundary edge.
-/
import Canon.Lemmas.Skein.BigonRightCoaction
import Canon.Lemmas.Skein.EdgeWordBasic
import Canon.Lemmas.Skein.EdgeWordRelators

/-!
# The coaction of `O_{q²}(SL(2))` at a boundary edge of a surface

Let `C` be a boundary edge of an oriented surface `S`, a connected component of its boundary.  A
stated tangle `T` of `S` has a word `μ` of states over `C`, read upwards, and every word `s` of
the same length can be put in its place, which gives a stated tangle `T[s]`
(`Skein.StatedTangle.IsRelabelAt`).  Formula (37) of Costantino and Lê,

  `Δ [T] = ∑ₛ [T[s]] ⊗ x_{s μ}`,

where `x_{s μ}` is the word `OqSL2.signWord s μ` in the generators of `O_{q²}(SL(2))`, the
letter of a higher end first, defines a linear map from the stated skein module of `S` to its
tensor product with `O_{q²}(SL(2))`.  The proof is that of
`Canon/Lemmas/Skein/BigonRightCoaction.lean` for the right edge of the bigon, whose algebra it
uses: by the universal property of the stated skein module (`Skein.StatedSkein.exists_lift`), a
relator away from `C` is relabelled to a relator of the same kind; a trivial arc at `C` inserts
two letters in the word, and the four sums over the two new states are the quantum determinant
relations; a state exchange at `C` is the commutation relations of the generators.

## Main definitions

* `Skein.edgeCoactionSum o R r μ Ts`: the sum of formula (37).

## Main statements

* `Skein.edgeCoactionSum_insertTwo_of_arc`, `Skein.edgeCoactionSum_insertTwo_of_exchange`: the
  two boundary relations at the edge.
* `Skein.StatedSkein.exists_edgeCoaction`: the coaction at a boundary edge.
-/

open scoped Manifold ContDiff TensorProduct
open Set QuantumGroup

noncomputable section

namespace Skein

open Bigon (signWords mem_signWords sum_signWords sum_sign sum_signWords_add_two listWord
  listWord_ofFn listWord_insertTwo listWord_eq_drop_mul_take arcValue arcValue_one_one
  arcValue_one_neg_one arcValue_neg_one_one arcValue_neg_one_neg_one arcValue_smul_signGen
  tmulMid tmulMid_apply exchange_aux arc_aux length_insertTwo)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### The sum of formula (37) -/

section sum

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The sum of formula (37) of Costantino and Lê for a word `μ` over a boundary edge and a
family `Ts` of stated tangles indexed by words: the sum over the words `s` of the length of `μ`
of the class of `Ts s` tensor the word of `s` and `μ` in the generators of `O_{q²}(SL(2))`. -/
def edgeCoactionSum (μ : List ℤˣ) (Ts : List ℤˣ → StatedSurfaceTangle I S) :
    StatedSkein o R r ⊗[R] OqSL2 R (r ^ 4) :=
  ∑ s ∈ signWords μ.length, StatedSkein.mk o R r (Ts s) ⊗ₜ[R] listWord R (r ^ 4) s μ

variable {o R r}

/-- The sum depends only on the classes of the tangles indexed by the words of the length
of `μ`. -/
theorem edgeCoactionSum_congr {μ : List ℤˣ} {Ts Ts' : List ℤˣ → StatedSurfaceTangle I S}
    (h : ∀ s, s.length = μ.length →
      StatedSkein.mk o R r (Ts s) = StatedSkein.mk o R r (Ts' s)) :
    edgeCoactionSum o R r μ Ts = edgeCoactionSum o R r μ Ts' :=
  Finset.sum_congr rfl fun s hs => by rw [h s (mem_signWords.1 hs)]

/-- If the class of each `Ts s` is `α` times the class of `Ta s`, the sum for `Ts` is `α` times
the sum for `Ta`. -/
theorem edgeCoactionSum_eq_smul {μ : List ℤˣ} {Ts Ta : List ℤˣ → StatedSurfaceTangle I S}
    (α : R)
    (h : ∀ s, s.length = μ.length →
      StatedSkein.mk o R r (Ts s) = α • StatedSkein.mk o R r (Ta s)) :
    edgeCoactionSum o R r μ Ts = α • edgeCoactionSum o R r μ Ta := by
  unfold edgeCoactionSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h s (mem_signWords.1 hs), TensorProduct.smul_tmul']

/-- If the class of each `Ts s` is a combination of the classes of `Ta s` and `Tb s`, the sum
for `Ts` is the same combination of the sums for `Ta` and `Tb`. -/
theorem edgeCoactionSum_eq_smul_add_smul {μ : List ℤˣ}
    {Ts Ta Tb : List ℤˣ → StatedSurfaceTangle I S} (α β : R)
    (h : ∀ s, s.length = μ.length →
      StatedSkein.mk o R r (Ts s) = α • StatedSkein.mk o R r (Ta s) +
        β • StatedSkein.mk o R r (Tb s)) :
    edgeCoactionSum o R r μ Ts =
      α • edgeCoactionSum o R r μ Ta + β • edgeCoactionSum o R r μ Tb := by
  unfold edgeCoactionSum
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h s (mem_signWords.1 hs), TensorProduct.add_tmul, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul']

/-- The sum for a word with two letters `l`, `u` inserted at the place `k`. -/
theorem edgeCoactionSum_insertTwo {μ : List ℤˣ} {k : ℕ} (hk : k ≤ μ.length) (l u : ℤˣ)
    (Ts : List ℤˣ → StatedSurfaceTangle I S) :
    edgeCoactionSum o R r (μ.take k ++ l :: u :: μ.drop k) Ts =
      ∑ s ∈ signWords μ.length, ∑ b' : ℤˣ, ∑ b : ℤˣ,
        tmulMid (R := R) (listWord R (r ^ 4) (s.drop k) (μ.drop k))
          (listWord R (r ^ 4) (s.take k) (μ.take k))
          (StatedSkein.mk o R r (Ts (s.take k ++ b' :: b :: s.drop k)))
          (OqSL2.signGen b u * OqSL2.signGen b' l) := by
  unfold edgeCoactionSum
  rw [length_insertTwo μ hk, sum_signWords_add_two hk]
  refine Finset.sum_congr rfl fun s hs => ?_
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tmulMid_apply, listWord_insertTwo (mem_signWords.1 hs)]

/-- The sum, with each word cut at the place `k`. -/
theorem edgeCoactionSum_eq_sum_tmulMid (μ : List ℤˣ) (k : ℕ)
    (Ts : List ℤˣ → StatedSurfaceTangle I S) :
    edgeCoactionSum o R r μ Ts =
      ∑ s ∈ signWords μ.length,
        tmulMid (R := R) (listWord R (r ^ 4) (s.drop k) (μ.drop k))
          (listWord R (r ^ 4) (s.take k) (μ.take k))
          (StatedSkein.mk o R r (Ts s)) 1 := by
  unfold edgeCoactionSum
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [tmulMid_apply, mul_one, ← listWord_eq_drop_mul_take (mem_signWords.1 hs)]

/-- **A trivial arc at the edge.**  If the tangle `Ts' s'`, for `s'` the word `s` with the
letters `b'`, `b` inserted at the place `k`, is `Ts s` with a trivial arc with the states `b`,
`b'`, then the sum for a word `μ` with the letters `l`, `u` inserted at the place `k` is the
value of the arc with the states `u`, `l` times the sum for `μ`. -/
theorem edgeCoactionSum_insertTwo_of_arc {μ : List ℤˣ} {k : ℕ} (hk : k ≤ μ.length) (l u : ℤˣ)
    {Ts Ts' : List ℤˣ → StatedSurfaceTangle I S}
    (h : ∀ s, s.length = μ.length → ∀ b b' : ℤˣ,
      StatedSkein.mk o R r (Ts' (s.take k ++ b' :: b :: s.drop k)) =
        arcValue r b b' • StatedSkein.mk o R r (Ts s)) :
    edgeCoactionSum o R r (μ.take k ++ l :: u :: μ.drop k) Ts' =
      arcValue r u l • edgeCoactionSum o R r μ Ts := by
  rw [edgeCoactionSum_insertTwo hk, edgeCoactionSum_eq_sum_tmulMid μ k Ts, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := mem_signWords.1 hs
  simp only [sum_sign]
  rw [h s hs' 1 1, h s hs' (-1) 1, h s hs' 1 (-1), h s hs' (-1) (-1)]
  simp only [arcValue_one_one, arcValue_neg_one_neg_one, zero_smul, map_zero,
    LinearMap.zero_apply, zero_add, add_zero]
  exact arc_aux _ _ _ _ _ _ _ (arcValue_smul_signGen u l)

/-- **A state exchange at the edge.**  If, for every word `s`, the tangle `T₁s` of `s` with the
letters `+`, `-` inserted at the place `k` is `q²` times the tangle `T₁s` of `s` with the
letters `-`, `+` inserted plus `r⁻¹` times the tangle `T₃s s`, then the sums for a word `μ` with
the letters `+`, `-`, respectively `-`, `+`, inserted at the place `k` and for `μ` satisfy the
same relation: these are the commutation relations of the generators of `O_{q²}(SL(2))`. -/
theorem edgeCoactionSum_insertTwo_of_exchange {μ : List ℤˣ} {k : ℕ} (hk : k ≤ μ.length)
    {T₁s T₃s : List ℤˣ → StatedSurfaceTangle I S}
    (h : ∀ s, s.length = μ.length →
      StatedSkein.mk o R r (T₁s (s.take k ++ 1 :: -1 :: s.drop k)) =
        ((r ^ 4 : Rˣ) : R) • StatedSkein.mk o R r (T₁s (s.take k ++ -1 :: 1 :: s.drop k)) +
          ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (T₃s s)) :
    edgeCoactionSum o R r (μ.take k ++ 1 :: -1 :: μ.drop k) T₁s =
      ((r ^ 4 : Rˣ) : R) • edgeCoactionSum o R r (μ.take k ++ -1 :: 1 :: μ.drop k) T₁s +
        ((r⁻¹ : Rˣ) : R) • edgeCoactionSum o R r μ T₃s := by
  have hba : (OqSL2.b * OqSL2.a : OqSL2 R (r ^ 4)) =
      ((r ^ 4 : Rˣ) : R) • (OqSL2.a * OqSL2.b) := OqSL2.b_mul_a
  have hdc : (OqSL2.d * OqSL2.c : OqSL2 R (r ^ 4)) =
      ((r ^ 4 : Rˣ) : R) • (OqSL2.c * OqSL2.d) := OqSL2.d_mul_c
  have hbc : (OqSL2.b * OqSL2.c : OqSL2 R (r ^ 4)) = OqSL2.c * OqSL2.b := OqSL2.b_mul_c
  have had : (OqSL2.a * OqSL2.d : OqSL2 R (r ^ 4)) =
      1 + (((r ^ 4)⁻¹ : Rˣ) : R) • (OqSL2.c * OqSL2.b) := by
    have h := OqSL2.a_mul_d_sub (R := R) (q := r ^ 4)
    rw [hbc, sub_eq_iff_eq_add] at h
    exact h
  have hda : (OqSL2.d * OqSL2.a : OqSL2 R (r ^ 4)) =
      1 + ((r ^ 4 : Rˣ) : R) • (OqSL2.c * OqSL2.b) := by
    have h := OqSL2.d_mul_a_sub (R := R) (q := r ^ 4)
    rw [sub_eq_iff_eq_add] at h
    exact h
  rw [edgeCoactionSum_insertTwo hk, edgeCoactionSum_insertTwo hk,
    edgeCoactionSum_eq_sum_tmulMid μ k T₃s, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [sum_sign, OqSL2.signGen_one_one, OqSL2.signGen_one_neg_one,
    OqSL2.signGen_neg_one_one, OqSL2.signGen_neg_one_neg_one]
  exact exchange_aux _ OqSL2.a OqSL2.b OqSL2.c OqSL2.d _ _ _ (Units.mul_inv (r ^ 4)) hba hdc hbc
    had hda _ _ _ _ _ (h s (mem_signWords.1 hs))

end sum

/-! ### The coaction -/

/-- The value of a trivial arc at the boundary, for all four pairs of states: the class of the
union of a stated tangle with a trivial arc whose higher end has the state `b` and whose lower
end has the state `b'` is `arcValue r b b'` times the class of the tangle. -/
theorem StatedSkein.mk_trivialArcUnion_eq_arcValue {o : Manifold.Orientation I S} {R : Type*}
    [CommRing R] {r : Rˣ} {T T' : StatedSurfaceTangle I S} {b b' : ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion o b b' T T') :
    StatedSkein.mk o R r T' = arcValue r b b' • StatedSkein.mk o R r T := by
  rcases Int.units_eq_one_or b with rfl | rfl <;> rcases Int.units_eq_one_or b' with rfl | rfl
  · rw [arcValue_one_one, zero_smul]
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inl h)
  · rw [arcValue_one_neg_one]
    exact StatedSkein.mk_trivialArc h
  · rw [arcValue_neg_one_one, neg_smul, StatedSkein.mk_trivialArc_neg_pos R r h, ← inv_pow,
      Units.val_pow_eq_pow_val]
  · rw [arcValue_neg_one_neg_one, zero_smul]
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inr h)

/-- **The coaction of `O_{q²}(SL(2))` at a boundary edge** (Costantino–Lê, formula (37), for
any surface and any boundary edge).  Let `C` be a connected component of the boundary of the
oriented surface `S`.  There is a linear map from the stated skein module of `S` to its tensor
product with `O_{q²}(SL(2))` which sends the class of a stated tangle `T` with the word `μ` over
`C` to the sum, over all words `s` of the same length, of the class of `T` relabelled by `s`
tensor the word `signWord s μ` in the generators (the higher end first). -/
theorem StatedSkein.exists_edgeCoaction [T2Space S] (o : Manifold.Orientation I S) (R : Type*)
    [CommRing R] (r : Rˣ) {C : Set S}
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C) :
    ∃ Δ : StatedSkein o R r →ₗ[R] StatedSkein o R r ⊗[R] OqSL2 R (r ^ 4),
      ∀ (T : StatedSurfaceTangle I S) (n : ℕ) (μ : Fin n → ℤˣ)
        (Ts : (Fin n → ℤˣ) → StatedSurfaceTangle I S),
        (∀ s, StatedTangle.IsRelabelAt C T (Ts s) (List.ofFn μ) (List.ofFn s)) →
        Δ (StatedSkein.mk o R r T) =
          ∑ s : Fin n → ℤˣ, StatedSkein.mk o R r (Ts s) ⊗ₜ[R] OqSL2.signWord s μ := by
  classical
  choose word hword using StatedTangle.exists_isRelabelAt (I := I) C
  -- the relabelled tangle
  let relab : StatedSurfaceTangle I S → List ℤˣ → StatedSurfaceTangle I S :=
    fun T s => if h : s.length = (word T).length then (hword T s h).choose else T
  have hrelab : ∀ T s, s.length = (word T).length →
      StatedTangle.IsRelabelAt C T (relab T s) (word T) s := by
    intro T s h
    simp only [relab, dif_pos h]
    exact (hword T s h).choose_spec
  have hself : ∀ T, StatedTangle.IsRelabelAt C T (relab T (word T)) (word T) (word T) :=
    fun T => hrelab T _ rfl
  have key : ∀ T T' μ s, StatedTangle.IsRelabelAt C T T' μ s → word T = μ ∧ relab T s = T' := by
    intro T T' μ s h
    have h1 : word T = μ := ((hself T).unique hC h).1
    have h2 : s.length = (word T).length := by rw [h1]; exact h.length_eq
    exact ⟨h1, ((hrelab T s h2).unique hC h).2 rfl⟩
  let f : StatedSurfaceTangle I S → StatedSkein o R r ⊗[R] OqSL2 R (r ^ 4) :=
    fun T => edgeCoactionSum o R r (word T) (relab T)
  have hiso : ∀ T T' : StatedSurfaceTangle I S, T.IsotopicB T' → f T = f T' := by
    intro T T' hT
    have hw : word T = word T' := ((hself T).isotopicB hC hT (hself T')).1
    change edgeCoactionSum o R r (word T) (relab T) = edgeCoactionSum o R r (word T') (relab T')
    rw [← hw]
    refine edgeCoactionSum_congr fun s hs => StatedSkein.mk_eq_of_isotopic ?_
    exact ((hrelab T s hs).isotopicB hC hT (hrelab T' s (hw ▸ hs))).2 rfl
  have hskein : ∀ Tp T0 Ti : StatedSurfaceTangle I S, StatedTangle.IsSkeinTriple o Tp T0 Ti →
      f Tp = ((r ^ 2 : Rˣ) : R) • f T0 + (((r ^ 2)⁻¹ : Rˣ) : R) • f Ti := by
    intro Tp T0 Ti h
    obtain ⟨h0, hi⟩ := (hself Tp).eq_of_isSkeinTriple hC h (hself T0) (hself Ti)
    change edgeCoactionSum o R r (word Tp) (relab Tp) =
      _ • edgeCoactionSum o R r (word T0) (relab T0) +
        _ • edgeCoactionSum o R r (word Ti) (relab Ti)
    rw [← h0, ← hi]
    refine edgeCoactionSum_eq_smul_add_smul _ _ fun s hs => StatedSkein.mk_skein ?_
    exact (hrelab Tp s hs).isSkeinTriple hC h (h0 ▸ hrelab T0 s (h0 ▸ hs))
      (hi ▸ hrelab Ti s (hi ▸ hs))
  have hloop : ∀ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialLoopUnion o T T' →
      f T' = -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • f T) := by
    intro T T' h
    have hw : word T = word T' := ((hself T).isTrivialLoopUnion hC h (hself T')).1
    change edgeCoactionSum o R r (word T') (relab T') =
      -(_ • edgeCoactionSum o R r (word T) (relab T))
    rw [← hw, ← neg_smul]
    refine edgeCoactionSum_eq_smul _ fun s hs => ?_
    rw [neg_smul]
    exact StatedSkein.mk_loop
      (((hrelab T s hs).isTrivialLoopUnion hC h (hrelab T' s (hw ▸ hs))).2 rfl)
  have harc : ∀ (u l : ℤˣ) (T T' : StatedSurfaceTangle I S),
      StatedTangle.IsTrivialArcUnion o u l T T' → f T' = arcValue r u l • f T := by
    intro u l T T' h
    change edgeCoactionSum o R r (word T') (relab T') = _ • edgeCoactionSum o R r (word T) (relab T)
    rcases (hself T).isTrivialArcUnion hC h (hself T') with ⟨hw, hs⟩ | ⟨k, hk, hw, hs⟩
    · rw [hw]
      refine edgeCoactionSum_eq_smul _ fun s hs' => StatedSkein.mk_trivialArcUnion_eq_arcValue ?_
      exact hs s _ _ (hrelab T s hs') (hw ▸ hrelab T' s (hw ▸ hs'))
    · rw [hw]
      refine edgeCoactionSum_insertTwo_of_arc hk l u fun s hs' b b' =>
        StatedSkein.mk_trivialArcUnion_eq_arcValue ?_
      refine hs s b b' _ _ (hrelab T s hs') (hrelab T' _ ?_)
      rw [hw, length_insertTwo _ hk, length_insertTwo _ (hs' ▸ hk), hs']
  have hexch : ∀ T₁ T₂ T₃ : StatedSurfaceTangle I S,
      StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ →
      f T₁ = ((r ^ 4 : Rˣ) : R) • f T₂ + ((r⁻¹ : Rˣ) : R) • f T₃ := by
    intro T₁ T₂ T₃ h
    change edgeCoactionSum o R r (word T₁) (relab T₁) =
      _ • edgeCoactionSum o R r (word T₂) (relab T₂) +
        _ • edgeCoactionSum o R r (word T₃) (relab T₃)
    rcases (hself T₁).isStateExchange hC h (hself T₃) with ⟨hw, h2, hs⟩ | ⟨k, hk, hw, h2, hs⟩
    · have hw2 : word T₂ = word T₁ := (key _ _ _ _ h2).1
      rw [hw2, ← hw]
      refine edgeCoactionSum_eq_smul_add_smul _ _ fun s hs' => StatedSkein.mk_stateExchange ?_
      exact hs s _ _ _ (hrelab T₁ s hs') (hw2 ▸ hrelab T₂ s (hw2 ▸ hs'))
        (hw ▸ hrelab T₃ s (hw ▸ hs'))
    · -- the word of `T₂` and its relabellings
      have hlen2 : (word T₃).take k ++ (-1 : ℤˣ) :: 1 :: (word T₃).drop k = word T₂ := by
        obtain ⟨T'', h', -⟩ := h2.exists_relabel _ rfl
        exact ((key _ _ _ _ h').1).symm
      have hrel2 : ∀ s, s.length = (word T₂).length → relab T₂ s = relab T₁ s := by
        intro s hs'
        obtain ⟨T'', h', h''⟩ := h2.exists_relabel s (by rw [hs', ← hlen2])
        rw [(key _ _ _ _ h').2, (key _ _ _ _ h'').2]
      rw [hw, ← hlen2]
      have e2 : edgeCoactionSum o R r ((word T₃).take k ++ (-1 : ℤˣ) :: 1 :: (word T₃).drop k)
          (relab T₂) = edgeCoactionSum o R r
            ((word T₃).take k ++ (-1 : ℤˣ) :: 1 :: (word T₃).drop k) (relab T₁) :=
        edgeCoactionSum_congr fun s hs' => by rw [hrel2 s (by rw [hs', hlen2])]
      rw [e2]
      refine edgeCoactionSum_insertTwo_of_exchange hk fun s hs' =>
        StatedSkein.mk_stateExchange ?_
      have hl : ∀ b b' : ℤˣ, (s.take k ++ b' :: b :: s.drop k).length = (word T₁).length := by
        intro b b'
        rw [hw, length_insertTwo _ hk, length_insertTwo _ (hs' ▸ hk), hs']
      exact hs s (-1) 1 _ _ _ (hrelab T₁ _ (hl _ _)) (hrelab T₁ _ (hl _ _)) (hrelab T₃ s hs')
  obtain ⟨Δ, hΔ⟩ := StatedSkein.exists_lift o R r f hiso hskein hloop
    (fun T T' h => by rw [harc 1 (-1) T T' h, arcValue_one_neg_one])
    (fun T T' h => by
      rcases h with h | h
      · rw [harc 1 1 T T' h, arcValue_one_one, zero_smul]
      · rw [harc (-1) (-1) T T' h, arcValue_neg_one_neg_one, zero_smul])
    hexch
  refine ⟨Δ, fun T n μ Ts hTs => ?_⟩
  rw [hΔ]
  change edgeCoactionSum o R r (word T) (relab T) = _
  have hw : word T = List.ofFn μ := (key _ _ _ _ (hTs fun _ => 1)).1
  rw [hw]
  unfold edgeCoactionSum
  rw [List.length_ofFn, sum_signWords]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(key _ _ _ _ (hTs s)).2, listWord_ofFn]

end Skein
