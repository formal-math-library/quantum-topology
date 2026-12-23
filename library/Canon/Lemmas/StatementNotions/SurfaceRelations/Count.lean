/-
The number of parameters of solutions of the surface relation.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.Commutator
import Canon.Lemmas.StatementNotions.SurfaceRelations.Pairs

/-!
# Counting the solutions of the surface relation

Let `X i` be invertible matrices over `K`, points of a linear group with Lie algebra `𝔤`, whose
entries determine every derivation of `K`.  Suppose that two commutators `[X a, X b]` and
`[X c, X d]` are constant whenever the other matrices are.  Then `K` has at most
`card ι * dim 𝔤 - dim L` independent derivations, and fewer if `X a` and `X b` are related.

## Main results

* `StatementNotions.SurfaceRelations.finrank_derivation_add_le`: the bound.
-/

noncomputable section

open Module
open scoped commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {N : ℕ} {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The logarithmic derivative of a product. -/
theorem logDerivative_mul (X Y : GL (Fin N) K) (D : Derivation k K K) :
    logDerivative (X * Y) D =
      (Y⁻¹).val * logDerivative X D * Y.val + logDerivative Y D := by
  change ((X * Y)⁻¹).val * ((X.val * Y.val).map D : Matrix (Fin N) (Fin N) K) =
    (Y⁻¹).val * ((X⁻¹).val * X.val.map D) * Y.val + (Y⁻¹).val * Y.val.map D
  rw [map_mul_derivation, mul_inv_rev, Units.val_mul, mul_add]
  congr 1
  · simp only [mul_assoc]
  · rw [mul_assoc, ← mul_assoc _ X.val, X.inv_mul, one_mul]

theorem logDerivative_eq_zero_iff {X : GL (Fin N) K} {D : Derivation k K K} :
    logDerivative X D = 0 ↔ (X.val.map D : Matrix (Fin N) (Fin N) K) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← one_mul (X.val.map D : Matrix (Fin N) (Fin N) K), ← X.mul_inv, mul_assoc]
    exact (congrArg (X.val * ·) h).trans (mul_zero _)
  · exact (congrArg ((X⁻¹).val * ·) h).trans (mul_zero _)

/-- The equation between the logarithmic derivatives of two matrices with a constant commutator. -/
theorem logDerivative_of_commutator {X Y : GL (Fin N) K} {D : Derivation k K K}
    (h : ((⁅X, Y⁆ : GL (Fin N) K).val.map D : Matrix (Fin N) (Fin N) K) = 0) :
    (Y⁻¹).val * logDerivative X D * Y.val - logDerivative X D =
      (X⁻¹).val * logDerivative Y D * X.val - logDerivative Y D := by
  have h1 : X * Y = ⁅X, Y⁆ * (Y * X) := by
    rw [commutatorElement_def]
    group
  have h2 := congrArg (logDerivative · D) h1
  rw [logDerivative_mul ⁅X, Y⁆, logDerivative_eq_zero_iff.2 h, mul_zero, zero_mul, zero_add,
    logDerivative_mul, logDerivative_mul] at h2
  rw [sub_eq_sub_iff_add_eq_add, h2]

/-- The count with two pairs, of which the second has a constant commutator. -/
theorem finrank_derivation_add_le_of_pairs {ι : Type*} [Fintype ι]
    {𝔤 : Submodule K (Matrix (Fin N) (Fin N) K)} {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)}
    [LieAlgebra.IsKilling K L] (h : L.toSubmodule ≤ 𝔤) (X : ι → GL (Fin N) K)
    (hX : ∀ i, ∀ D : Derivation k K K, logDerivative (X i) D ∈ 𝔤)
    (hXL : ∀ i, ∀ y ∈ L, ((X i)⁻¹).val * y * (X i).val ∈ L)
    (hinj : ∀ D : Derivation k K K, (∀ i, (X i).val.map D = 0) → D = 0)
    {a b c d : ι} (hne : Function.Injective ![a, b, c, d])
    (hcd : ∀ D : Derivation k K K, (∀ i, i ≠ c → i ≠ d → (X i).val.map D = 0) →
      (⁅X c, X d⁆ : GL (Fin N) K).val.map D = 0) :
    finrank K (Derivation k K K) + finrank K L + 2 * finrank K 𝔤 ≤
      finrank K (LinearMap.range ((logDerivative (k := k) (X a)).prod (logDerivative (X b)))) +
        Fintype.card ι * finrank K 𝔤 + finrank K (fixedPart L.toSubmodule (X c) (X d)) := by
  classical
  set s : Finset ι := Finset.univ.image ![a, b, c, d]
  have hs : s.card = 4 := by rw [Finset.card_image_of_injective _ hne, Finset.card_fin]
  have hmem : ∀ i, i ∉ s ↔ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := fun i => by
    simp [s, Fin.exists_fin_succ, eq_comm]
  have hfin : FiniteDimensional K (Derivation k K K) := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun i => logDerivative (k := k) (X i))
      ((injective_iff_map_eq_zero _).2 fun D hD => hinj D fun i => ?_)
    exact logDerivative_eq_zero_iff.1 (congrFun hD i)
  set p := (logDerivative (k := k) (X a)).prod (logDerivative (X b))
  let q : LinearMap.ker p →ₗ[K] {i // i ∉ s} → 𝔤 :=
    LinearMap.pi fun i => ((logDerivative (k := k) (X i)).codRestrict 𝔤 (hX i)).domRestrict _
  let u := (logDerivative (k := k) (X c)).prod (logDerivative (X d))
  let v := u.comp ((LinearMap.ker p).subtype.comp (LinearMap.ker q).subtype)
  have h0 : ∀ D : LinearMap.ker q, ∀ i, i ≠ c → i ≠ d → (X i).val.map D.1.1 = 0 := by
    intro D i hc hd
    rw [← logDerivative_eq_zero_iff]
    by_cases ha : i = a
    · exact ha ▸ congrArg Prod.fst D.1.2
    by_cases hb : i = b
    · exact hb ▸ congrArg Prod.snd D.1.2
    exact congrArg Subtype.val (congrFun D.2 ⟨i, (hmem i).2 ⟨ha, hb, hc, hd⟩⟩)
  have hv : Function.Injective v := (injective_iff_map_eq_zero _).2 fun D hD => by
    refine Subtype.ext (Subtype.ext (hinj _ fun i => ?_))
    by_cases hc : i = c
    · exact hc ▸ logDerivative_eq_zero_iff.1 (congrArg Prod.fst hD)
    by_cases hd : i = d
    · exact hd ▸ logDerivative_eq_zero_iff.1 (congrArg Prod.snd hD)
    exact h0 D i hc hd
  have h1 := finrank_add_finrank_le h (X c) (X d) (hXL c) (hXL d) (LinearMap.range v) <| by
    rintro _ ⟨D, rfl⟩
    exact ⟨hX c _, hX d _, logDerivative_of_commutator (hcd _ (h0 D))⟩
  have h2 := p.finrank_range_add_finrank_ker
  have h3 := q.finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_le (LinearMap.range q)
  rw [LinearMap.finrank_range_of_inj hv] at h1
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
    smul_eq_mul, Fintype.card_coe, hs] at h4
  have h5 : (Fintype.card ι - 4) * finrank K 𝔤 + 4 * finrank K 𝔤 =
      Fintype.card ι * finrank K 𝔤 := by
    rw [← add_mul, Nat.sub_add_cancel (hs ▸ s.card_le_univ)]
  omega

theorem injective_swap_pairs {ι : Type*} {a b c d : ι} (h : Function.Injective ![a, b, c, d]) :
    Function.Injective ![c, d, a, b] := by
  convert h.comp (finRotate 4 ^ 2).injective using 1
  ext i
  fin_cases i <;> rfl

/-- **The count of the solutions of the surface relation.** -/
theorem finrank_derivation_add_le [CharZero K] {ι : Type*} [Fintype ι]
    {𝔤 : Submodule K (Matrix (Fin N) (Fin N) K)} {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)}
    [LieAlgebra.IsKilling K L] (h : IsTangentPair k 𝔤 L) (X : ι → GL (Fin N) K)
    (hX : ∀ i, ∀ D : Derivation k K K, logDerivative (X i) D ∈ 𝔤)
    (hXL : ∀ i, ∀ y ∈ L, ((X i)⁻¹).val * y * (X i).val ∈ L)
    (hinj : ∀ D : Derivation k K K, (∀ i, (X i).val.map D = 0) → D = 0)
    {a b c d : ι} (hne : Function.Injective ![a, b, c, d])
    (hab : ∀ D : Derivation k K K, (∀ i, i ≠ a → i ≠ b → (X i).val.map D = 0) →
      (⁅X a, X b⁆ : GL (Fin N) K).val.map D = 0)
    (hcd : ∀ D : Derivation k K K, (∀ i, i ≠ c → i ≠ d → (X i).val.map D = 0) →
      (⁅X c, X d⁆ : GL (Fin N) K).val.map D = 0) :
    finrank K (Derivation k K K) + finrank K L ≤ Fintype.card ι * finrank K 𝔤 ∧
      (finrank K (LinearMap.range ((logDerivative (k := k) (X a)).prod (logDerivative (X b)))) <
          2 * finrank K 𝔤 →
        finrank K (Derivation k K K) + finrank K L < Fintype.card ι * finrank K 𝔤) := by
  have h1 := finrank_derivation_add_le_of_pairs h.le X hX hXL hinj hne hcd
  have h2 := finrank_derivation_add_le_of_pairs h.le X hX hXL hinj (injective_swap_pairs hne) hab
  have h3 : ∀ i j, finrank K (fixedPart L.toSubmodule (X i) (X j)) = 0 ∨
      finrank K (LinearMap.range ((logDerivative (k := k) (X i)).prod (logDerivative (X j)))) +
        finrank K (fixedPart L.toSubmodule (X i) (X j)) < 2 * finrank K 𝔤 := fun i j => by
    by_cases h0 : fixedPart L.toSubmodule (X i) (X j) = ⊥
    · exact .inl (h0 ▸ finrank_bot K _)
    · exact .inr (finrank_range_add_finrank_fixedPart_lt h _ _ (hX i) (hX j) h0)
  have h4 : ∀ i j,
      finrank K (LinearMap.range ((logDerivative (k := k) (X i)).prod (logDerivative (X j)))) ≤
        2 * finrank K 𝔤 := fun i j => by
    rw [two_mul, ← finrank_prod]
    refine (Submodule.finrank_mono ?_).trans (LinearMap.finrank_range_le
      (𝔤.subtype.prodMap 𝔤.subtype))
    rintro _ ⟨D, rfl⟩
    exact ⟨(⟨_, hX i D⟩, ⟨_, hX j D⟩), rfl⟩
  have h5 := h3 a b
  have h6 := h3 c d
  have h7 := h4 a b
  have h8 := h4 c d
  omega

end StatementNotions.SurfaceRelations

end
