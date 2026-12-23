import Canon.LinearAlgebra.QuadraticForm.Space
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.RingTheory.Finiteness.Cardinality

open QuadraticMap

/-- The polar form of a diagonal form, `B(x, y) = ∑ aᵢ · 2 xᵢ yᵢ`. -/
theorem spaceSanity_polar_weightedSumSquares {K ι : Type*} [Field K] [Fintype ι] (a : ι → K)
    (x y : ι → K) :
    polar (weightedSumSquares K a) x y = ∑ i, a i * (2 * (x i * y i)) := by
  simp only [polar, weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The polar form of the hyperbolic form `X₀X₁` on `K²`. -/
theorem spaceSanity_polar_proj {K : Type*} [Field K] (x y : Fin 2 → K) :
    polar (proj (R := K) (A := K) (0 : Fin 2) 1) x y = x 0 * y 1 + x 1 * y 0 := by
  simp only [polar, proj_apply, Pi.add_apply]
  ring

namespace QuadraticMap

/-- The diagonal form `a₁X₁² + ⋯ + aₙXₙ²` has `B(eᵢ, eⱼ) = 0` for `i ≠ j`, where
`B(v, w) = Q(v + w) - Q(v) - Q(w)`. Catches a reading of Milne's `B` with cross terms (for
instance `Q(v + w) + Q(v) - Q(w)`). This holds over every field.
Catalogue: nt-def-quadratic-form. -/
theorem polarBilin_weightedSumSquares_single_of_ne {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (a : ι → K) {i j : ι} (hij : i ≠ j) :
    polarBilin (weightedSumSquares K a) (Pi.single i 1) (Pi.single j 1) = 0 := by
  rw [polarBilin_apply_apply, spaceSanity_polar_weightedSumSquares]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · subst hk
    simp [hij]
  · simp [Pi.single_apply, hk]

/-- The hyperbolic form `X₀X₁` on `K²` is nondegenerate over every field, although it is
isotropic. Catches a definition that confuses nondegenerate with anisotropic, or that is never
satisfied.
Catalogue: nt-def-nondegenerate-quadratic-form. -/
theorem polarBilinNondegenerate_proj (K : Type*) [Field K] :
    (proj (R := K) (A := K) (0 : Fin 2) 1).PolarBilinNondegenerate := by
  unfold PolarBilinNondegenerate LinearMap.Nondegenerate
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h0 := hx ![1, 0]
    have h1 := hx ![0, 1]
    simp only [polarBilin_apply_apply, spaceSanity_polar_proj] at h0 h1
    simp at h0 h1
    funext k
    fin_cases k <;> simp [h0, h1]
  · have h0 := hy ![1, 0]
    have h1 := hy ![0, 1]
    simp only [polarBilin_apply_apply, spaceSanity_polar_proj] at h0 h1
    simp at h0 h1
    funext k
    fin_cases k <;> simp [h0, h1]

/-- Characteristic `2`: the form `X²` on `K` is degenerate in Milne's sense, since its polar form
`2XY` vanishes. Catches Mathlib's `QuadraticMap.Nondegenerate` (Elman–Karpenko–Merkurjev), which
calls it nondegenerate.
Catalogue: nt-def-nondegenerate-quadratic-form. -/
theorem not_polarBilinNondegenerate_sq_of_two_eq_zero {K : Type*} [Field K]
    (h2 : (2 : K) = 0) : ¬ (sq (R := K) (A := K)).PolarBilinNondegenerate := by
  intro h
  have h1 : (1 : K) = 0 := h.1 1 fun y => by
    simp only [polarBilin_apply_apply, polar, sq_apply]
    have e : (1 + y) * (1 + y) - 1 * 1 - y * y = 2 * y := by ring
    rw [e, h2, zero_mul]
  exact one_ne_zero h1

/-- The zero form on a nonzero space is not nondegenerate. Catches a definition that holds for
every form.
Catalogue: nt-def-nondegenerate-quadratic-form. -/
theorem not_polarBilinNondegenerate_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] : ¬ (0 : QuadraticForm K V).PolarBilinNondegenerate := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (h.1 v fun y => by simp [polar])

/-- When `2` is invertible, Milne's nondegeneracy is Mathlib's `QuadraticMap.Nondegenerate`.
Catches a definition that disagrees with Mathlib's notion away from characteristic `2`.
Catalogue: nt-def-nondegenerate-quadratic-form. -/
theorem polarBilinNondegenerate_iff_nondegenerate {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Invertible (2 : R)] (Q : QuadraticMap R M N) :
    Q.PolarBilinNondegenerate ↔ Q.Nondegenerate :=
  nondegenerate_polar_iff

/-- Test (Milne, Prop. 3.7(a)): `X²` does not represent `0`, since `x² = 0` forces `x = 0`.
Catches a definition that allows the zero vector.
Catalogue: nt-def-quadratic-form-represents-c. -/
theorem not_represents_sq_zero (K : Type*) [Field K] :
    ¬ (sq (R := K) (A := K)).Represents 0 := by
  rintro ⟨v, hv, h⟩
  exact hv (mul_self_eq_zero.mp (by simpa using h))

/-- A form represents `0` exactly when it is isotropic. Catches a definition that allows the zero
vector (then every form represents `0`).
Catalogue: nt-def-quadratic-form-represents-c. -/
theorem represents_zero_iff_not_anisotropic {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N) :
    Q.Represents 0 ↔ ¬ Q.Anisotropic :=
  (not_anisotropic_iff_exists Q).symm

/-- The hyperbolic form `X₀X₁` represents every `c`, at the nonzero vector `(c, 1)`. Catches a
definition that is never satisfied, or that asks `Q(v) = c` for every nonzero `v`.
Catalogue: nt-def-quadratic-form-represents-c. -/
theorem represents_proj (K : Type*) [Field K] (c : K) :
    (proj (R := K) (A := K) (0 : Fin 2) 1).Represents c :=
  ⟨![c, 1], fun h => by simpa using congrFun h 1, by simp⟩

/-- Dimension zero: a form on the zero space represents nothing, not even `0`. Catches a
definition that allows the zero vector.
Catalogue: nt-def-quadratic-form-represents-c. -/
theorem not_represents_of_fin_zero {K : Type*} [Field K] (Q : QuadraticForm K (Fin 0 → K))
    (c : K) : ¬ Q.Represents c := by
  rintro ⟨v, hv, -⟩
  exact hv (Subsingleton.elim _ _)

/-- The external orthogonal sum `X² ⊕ Y²` on `K × K` is the internal orthogonal direct sum of the
two coordinate axes. Catches a definition that is never satisfied.
Catalogue: nt-not-notation-v-u1-u2-and-v-u1-u2-for-subspaces-of-a-quadratic-sp. -/
theorem isOrthogonalDirectSum_prod_sq (K : Type*) [Field K] :
    ((sq (R := K) (A := K)).prod (sq (R := K) (A := K))).IsOrthogonalDirectSum
      (LinearMap.range (LinearMap.inl K K K)) (LinearMap.range (LinearMap.inr K K K)) := by
  refine ⟨LinearMap.isCompl_range_inl_inr, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp [polar]

/-- The two axes of the hyperbolic plane `X₀X₁` are complements but not orthogonal:
`B(e₀, e₁) = 1`. Catches a definition that drops orthogonality (plain `U₁ ⊕ U₂`).
Catalogue: nt-not-notation-v-u1-u2-and-v-u1-u2-for-subspaces-of-a-quadratic-sp. -/
theorem not_isOrthogonalDirectSum_proj (K : Type*) [Field K] :
    ¬ (proj (R := K) (A := K) (0 : Fin 2) 1).IsOrthogonalDirectSum
      (Submodule.span K {![1, 0]}) (Submodule.span K {![0, 1]}) := by
  intro h
  have := h.2 _ (Submodule.mem_span_singleton_self _) _ (Submodule.mem_span_singleton_self _)
  rw [spaceSanity_polar_proj] at this
  simp at this

/-- `0 ⊥ 0` is not an orthogonal decomposition of a nonzero space. Catches a definition that
drops `V = U₁ ⊕ U₂` (orthogonal summands that need not span).
Catalogue: nt-not-notation-v-u1-u2-and-v-u1-u2-for-subspaces-of-a-quadratic-sp. -/
theorem not_isOrthogonalDirectSum_bot_bot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (Q : QuadraticForm K V) : ¬ Q.IsOrthogonalDirectSum ⊥ ⊥ := by
  intro h
  have := h.1.sup_eq_top
  rw [bot_sup_eq] at this
  exact bot_ne_top this

/-- Characterisation for diagonal forms: over a field of characteristic `≠ 2` the rank of
`∑ wᵢXᵢ²` plus the number of zero coefficients is the number of variables, i.e. the rank is the
number of nonzero coefficients. Catches the nullity or the dimension in place of the rank.
Catalogue: nt-def-rank-of-a-quadratic-form. -/
theorem rank_weightedSumSquares_add_ncard {K ι : Type*} [Field K] [NeZero (2 : K)] [Fintype ι]
    (w : ι → K) : (weightedSumSquares K w).rank + {i | w i = 0}.ncard = Fintype.card ι := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h := LinearMap.finrank_range_add_finrank_ker (polarBilin (weightedSumSquares K w))
  rw [← radical_eq_ker_polarBilin, QuadraticForm.radical_weightedSumSquares, Pi.dim_spanSubset,
    Module.finrank_fintype_fun_eq_card] at h
  exact h

/-- `a₁X₁² + ⋯ + a_rX_r²` with every `aᵢ ≠ 0` has rank `r` (characteristic `≠ 2`).
Catches the nullity in place of the rank.
Catalogue: nt-def-rank-of-a-quadratic-form. -/
theorem rank_weightedSumSquares_of_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] {r : ℕ}
    (a : Fin r → K) (ha : ∀ i, a i ≠ 0) : (weightedSumSquares K a).rank = r := by
  have h := rank_weightedSumSquares_add_ncard a
  have h0 : {i | a i = 0} = ∅ := by
    ext i
    simp [ha i]
  rwa [h0, Set.ncard_empty, add_zero, Fintype.card_fin] at h

/-- The zero form has rank `0`, whatever the dimension of the space. Catches the
dimension of `V` or the nullity in place of the rank.
Catalogue: nt-def-rank-of-a-quadratic-form. -/
theorem rank_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    (0 : QuadraticForm K V).rank = 0 := by
  have h : polarBilin (0 : QuadraticForm K V) = 0 := by
    ext
    simp [polar]
  rw [QuadraticMap.rank, h, LinearMap.range_zero, finrank_bot]

/-- On a finite-dimensional space a form is nondegenerate exactly when its rank is the
dimension, in every characteristic. Catches a rank that ignores the form.
Catalogue: nt-def-rank-of-a-quadratic-form. -/
theorem polarBilinNondegenerate_iff_rank_eq_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) :
    Q.PolarBilinNondegenerate ↔ Q.rank = Module.finrank K V := by
  have hrefl : (polarBilin Q).IsRefl := fun x y h => by
    rw [polarBilin_apply_apply] at h ⊢
    rw [polar_comm]
    exact h
  rw [PolarBilinNondegenerate, hrefl.nondegenerate_iff_separatingLeft,
    LinearMap.separatingLeft_iff_ker_eq_bot, QuadraticMap.rank,
    ← LinearMap.finrank_range_add_finrank_ker (polarBilin Q), ← Submodule.finrank_eq_zero]
  omega

end QuadraticMap

namespace QuadraticSpace

/-- Dimension zero: the zero space with the zero form is a quadratic space. Catches a structure
that asks for a nonzero space or a nonzero form.
Catalogue: nt-def-quadratic-space. -/
theorem nonempty_fin_zero (K : Type*) [Field K] [NeZero (2 : K)] :
    Nonempty (QuadraticSpace K (Fin 0 → K)) := by
  refine ⟨⟨0, ?_, inferInstance⟩⟩
  unfold PolarBilinNondegenerate LinearMap.Nondegenerate
  exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- Dimension zero over `ℚ`: the zero space with the zero form is a quadratic space.
Catalogue: nt-def-quadratic-space. -/
theorem nonempty_fin_zero_rat : Nonempty (QuadraticSpace ℚ (Fin 0 → ℚ)) :=
  nonempty_fin_zero ℚ

/-- Non-instance: the zero form on `K` does not make `K` a quadratic space. Catches a structure
that drops nondegeneracy.
Catalogue: nt-def-quadratic-space. -/
theorem form_ne_zero_of_line {K : Type*} [Field K] [NeZero (2 : K)] (S : QuadraticSpace K K) :
    S.form ≠ 0 := fun h =>
  not_polarBilinNondegenerate_zero (h ▸ S.nondegenerate)

/-- Non-instance: an infinite-dimensional space carries no quadratic space structure. Catches a
structure that drops finite-dimensionality.
Catalogue: nt-def-quadratic-space. -/
theorem isEmpty_finsupp_nat (K : Type*) [Field K] [NeZero (2 : K)] :
    IsEmpty (QuadraticSpace K (ℕ →₀ K)) :=
  ⟨fun S => Module.not_finite_of_infinite_basis Finsupp.basisSingleOne S.finiteDimensional⟩

/-- Milne's formula: in a basis `(eᵢ)` the quadratic form of `(V, Q)` is
`q(X) = ∑ᵢ ∑ⱼ B(eᵢ, eⱼ) XᵢXⱼ` with `B` the symmetric bilinear form of `Q` (characteristic `≠ 2`).
Catches a mismatch between Mathlib's `basisRepr` and Milne's `∑ aᵢⱼXᵢXⱼ`.
Catalogue: nt-con-quadratic-form-associated-to-a-basis-and-the-converse-constr. -/
theorem basisRepr_apply_eq_sum_associated {K V ι : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [Fintype ι] (Q : QuadraticForm K V) (b : Module.Basis ι K V)
    (X : ι → K) :
    Q.basisRepr b X = ∑ i, ∑ j, associated Q (b i) (b j) * X i * X j := by
  rw [basisRepr_apply, ← associated_eq_self_apply K Q]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [associated_isSymm K Q (b j) (b i)]
  ring

/-- The two constructions are inverse: the form of `(Kⁿ, q)` in the standard basis is `q`.
Catches `ofForm` attaching a different form (a sign or a scaling) to `Kⁿ`.
Catalogue: nt-con-quadratic-form-associated-to-a-basis-and-the-converse-constr. -/
theorem basisRepr_ofForm {K ι : Type*} [Field K] [NeZero (2 : K)] [Fintype ι]
    (q : QuadraticForm K (ι → K)) (hq : q.PolarBilinNondegenerate) :
    (ofForm q hq).form.basisRepr (Pi.basisFun K ι) = q := by
  ext X
  simp [basisRepr, ofForm, Pi.basisFun_equivFun]

/-- The hyperbolic plane `(ℚ², X₀X₁)`: a nondegenerate (isotropic) form on a two-dimensional
space over a field of characteristic `0`.
Catalogue: nt-def-quadratic-space. -/
def hyperbolicPlane : QuadraticSpace ℚ (Fin 2 → ℚ) :=
  ofForm (proj (R := ℚ) (A := ℚ) (0 : Fin 2) 1) (polarBilinNondegenerate_proj ℚ)

/-- The hyperbolic plane is a genuine (nonzero) quadratic space: its form represents `1`.
Catches `ofForm` replacing the form by the zero form.
Catalogue: nt-con-quadratic-form-associated-to-a-basis-and-the-converse-constr. -/
theorem hyperbolicPlane_form_represents_one : hyperbolicPlane.form.Represents 1 :=
  QuadraticMap.represents_proj ℚ 1

end QuadraticSpace
