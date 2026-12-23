/-
Upper cluster algebras without coefficients over a ground ring.
-/
import Canon.Cluster.LogCanonical
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.GroundRing
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Upper cluster algebras without coefficients over a ground ring

Without coefficients a seed is no more than the pair of its cluster and its exchange matrix. Such
pairs can be mutated in every field, and the pairs reached from the values of a seed are the values
of the seeds reached from it, as long as no variable has the value zero.

## Main definition

* `StatementNotions.UpperClusterAlgebra.valuePair`: the pair of the values of a seed.

## Main results

* `StatementNotions.UpperClusterAlgebra.algebraicIndependent_value`: the values of all clusters are
  algebraically independent if those of one cluster are.
* `StatementNotions.UpperClusterAlgebra.mem_iff_labelledReachable`: the upper cluster algebra in terms
  of pairs.
-/

noncomputable section

namespace StatementNotions.UpperClusterAlgebra

open Cluster ClusterAlgebra

section

variable {ι R K : Type*} [CommRing R] [Field K] [Algebra R K] {x y : ι → K}

/-- Algebraic independence is kept when a member `x k` is replaced by a quotient `u / x k`, with `u`
a nonzero polynomial in the others. -/
theorem algebraicIndependent_of_mul_mem (hx : AlgebraicIndependent R x) {k : ι}
    (hy : ∀ i ≠ k, y i = x i) (hk : y k * x k ∈ Algebra.adjoin R (x '' {k}ᶜ)) (h0 : y k ≠ 0) :
    AlgebraicIndependent R y := by
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image k] at hx ⊢
  have h1 : (fun i : {i // i ≠ k} => y i) = fun i : {i // i ≠ k} => x i :=
    funext fun i => hy i i.2
  have h2 : y '' {k}ᶜ = x '' {k}ᶜ := Set.image_congr hy
  rw [h1, h2]
  refine ⟨hx.1, fun h => hx.2 ?_⟩
  rw [← inv_mul_cancel_left₀ h0 (x k)]
  exact h.inv.mul (isAlgebraic_algebraMap (⟨_, hk⟩ : Algebra.adjoin R (x '' {k}ᶜ)))

/-- Two different monomials in an algebraically independent family have nonzero sum. -/
theorem prod_add_prod_ne_zero [Fintype ι] (hx : AlgebraicIndependent R x) {b : ι → ℤ}
    (h : (2 : R) ≠ 0 ∨ ∃ i, b i ≠ 0) :
    ∏ i, x i ^ (b i).toNat + ∏ i, x i ^ (-b i).toNat ≠ 0 := by
  classical
  let s : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (b i).toNat
  let t : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (-b i).toNat
  intro h0
  have h1 : MvPolynomial.monomial s (1 : R) + MvPolynomial.monomial t 1 = 0 := hx (by
    simpa [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, s, t] using h0)
  have h2 := congrArg (MvPolynomial.coeff s) h1
  have := (algebraMap R K).domain_nontrivial
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at h2
  split_ifs at h2 with hst
  · refine h.elim (fun h => h (by rw [← h2, one_add_one_eq_two])) fun ⟨i, hi⟩ => hi ?_
    have := DFunLike.congr_fun hst i
    simp only [s, t, Finsupp.equivFunOnFinite_symm_apply_apply] at this
    omega
  · simp at h2

end

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Type*} (K : Type*) [CommRing R] [Field K] [Algebra R K]
  {S T : SemifieldSeed P F ι} [Algebra S.laurentRing K]

/-- Mutation keeps the other variables. -/
theorem value_mutate_of_ne (hT : S.Reachable T) {k i : ι} (hi : i ≠ k) :
    value K (hT.trans (T.reachable_mutate k)) i = value K hT i :=
  congrArg _ (Subtype.ext (Function.update_of_ne hi _ _))

/-- The exchange relation for values, without coefficients. -/
theorem value_mutate_mul [Subsingleton P] (hT : S.Reachable T) (k : ι) :
    value K (hT.trans (T.reachable_mutate k)) k * value K hT k =
      ∏ i, value K hT i ^ (T.B i k).toNat + ∏ i, value K hT i ^ (-T.B i k).toNat := by
  have h1 : ∀ p : P, (SemifieldSeed.coeff p : F) = 1 := fun p => by
    rw [Subsingleton.elim p 1, map_one]
  have h : (T.mutate k).x k * T.x k =
      ∏ i, T.x i ^ (T.B i k).toNat + ∏ i, T.x i ^ (-T.B i k).toNat := by
    rw [show (T.mutate k).x k = T.exchangeVariable k from Function.update_self _ _ _,
      SemifieldSeed.exchangeVariable, h1, h1, one_mul, one_mul,
      div_mul_cancel₀ _ (T.algebraicIndependent.ne_zero k)]
  simp only [value, ← map_mul, ← map_pow, ← map_prod, ← map_add]
  exact congrArg _ (Subtype.ext (by simpa using h))

/-- **The values of every cluster are algebraically independent** if those of the first one are and
the exchange relations do not say that a product is `1 + 1 = 0`. -/
theorem algebraicIndependent_value [Subsingleton P]
    (hS : AlgebraicIndependent R (value K (.refl S))) (h : (2 : R) ≠ 0 ∨ ∀ j, ∃ i, S.B i j ≠ 0)
    (hT : S.Reachable T) : AlgebraicIndependent R (value K hT) := by
  suffices H : ∃ hT : S.Reachable T, AlgebraicIndependent R (value K hT) ∧
      ((2 : R) ≠ 0 ∨ ∀ j, ∃ i, T.B i j ≠ 0) from H.2.1
  induction hT with
  | refl => exact ⟨.refl S, hS, h⟩
  | @tail U _ hU hs ih =>
    obtain ⟨k, rfl⟩ := hs
    obtain ⟨hU, hx, h⟩ := ih
    have h1 := value_mutate_mul K hU k
    have hm : ∀ b : ι → ℕ, b k = 0 → ∏ i, value K hU i ^ b i ∈
        Algebra.adjoin R (value K hU '' {k}ᶜ) := fun b hb => prod_mem fun i _ => by
      rcases eq_or_ne i k with rfl | hi
      · rw [hb, pow_zero]
        exact one_mem _
      · exact pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ hi)) _
    have h2 := prod_add_prod_ne_zero hx (b := fun i => U.B i k) (h.imp_right fun h => h k)
    rw [← h1] at h2
    refine ⟨hU.trans (U.reachable_mutate k), algebraicIndependent_of_mul_mem hx
      (fun i hi => value_mutate_of_ne K hU hi) ?_ (left_ne_zero_of_mul h2),
      h.imp_right fun h j => ?_⟩
    · rw [h1]
      exact add_mem (hm _ (by simp [U.B_self])) (hm _ (by simp [U.B_self]))
    · by_contra! h0
      obtain ⟨i, hi⟩ := h j
      refine hi ((congrFun₂ (congrArg SemifieldSeed.B (U.mutate_mutate k)) i j).symm.trans ?_)
      change matrixMutation id (U.mutate k).B k i j = 0
      simp [matrixMutation, h0]

section Pairs

variable {m : ℕ} {S T : SemifieldSeed P F (Fin m)} [Algebra S.laurentRing K]

/-- The pair of the values of a cluster and the exchange matrix. All labels are exchangeable. -/
def valuePair (hT : S.Reachable T) :
    (Fin m → K) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ :=
  (value K hT, T.B.submatrix id Subtype.val)

/-- Without coefficients, mutation of seeds is mutation of their pairs. -/
theorem mutationAt_valuePair [Subsingleton P] (hT : S.Reachable T) {k : Fin m}
    (h : value K hT k ≠ 0) :
    SkewSymmetrizableSeed.mutationAt ⟨k, Finset.mem_univ k⟩ (valuePair K hT).1
      (valuePair K hT).2 = valuePair K (hT.trans (T.reachable_mutate k)) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · rcases eq_or_ne i k with rfl | hi
    · exact (Function.update_self _ _ _).trans
        (eq_div_of_mul_eq h (value_mutate_mul K hT i)).symm
    · exact (Function.update_of_ne hi _ _).trans (value_mutate_of_ne K hT hi).symm
  · ext i j
    simp [SkewSymmetrizableSeed.mutationAt, valuePair, SemifieldSeed.mutate, matrixMutation,
      Subtype.ext_iff]

/-- Without coefficients, the pairs reached from the pair of a seed are those of the seeds reached
from it. -/
theorem labelledReachable_valuePair_iff [Subsingleton P]
    (h : ∀ T (hT : S.Reachable T) i, value K hT i ≠ 0)
    {U : (Fin m → K) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ} :
    SkewSymmetrizableSeed.LabelledReachable (valuePair K (.refl S)) U ↔
      ∃ T, ∃ hT : S.Reachable T, valuePair K hT = U := by
  constructor
  · intro hU
    induction hU with
    | refl => exact ⟨S, .refl S, rfl⟩
    | tail _ hs ih =>
      obtain ⟨k, rfl⟩ := hs
      obtain ⟨T, hT, rfl⟩ := ih
      exact ⟨_, _, (mutationAt_valuePair K hT (h T hT k)).symm⟩
  · rintro ⟨T, hT, rfl⟩
    suffices H : ∃ hT : S.Reachable T,
      SkewSymmetrizableSeed.LabelledReachable (valuePair K (.refl S)) (valuePair K hT) from H.2
    induction hT with
    | refl => exact ⟨.refl S, .refl⟩
    | tail _ hs ih =>
      obtain ⟨k, rfl⟩ := hs
      obtain ⟨hT, ih⟩ := ih
      exact ⟨_, ih.tail ⟨_, (mutationAt_valuePair K hT (h _ hT k)).symm⟩⟩

/-- **Without coefficients**, the upper cluster algebra over `R` is the intersection of the rings
`R[y₁^±1, …, yₘ^±1]` over all pairs `(y, C)` that mutations in the field `K` lead to. -/
theorem mem_iff_labelledReachable [Subsingleton P] {c : P →* R}
    {hx : AlgebraicIndependent R (value K (.refl S))}
    {hK : Subfield.closure (Set.range (algebraMap R K) ∪ Set.range (value K (.refl S))) = ⊤}
    {hB : S.B.IsSkewSymmetrizable}
    (h : ∀ T (hT : S.Reachable T) i, value K hT i ≠ 0) {z : K} :
    z ∈ (upperClusterAlgebra c hx hK S.y hB : Subalgebra R K) ↔
      ∀ U, SkewSymmetrizableSeed.LabelledReachable (valuePair K (.refl S)) U →
        z ∈ Algebra.adjoin R (Set.range U.1 ∪ Set.range fun i => (U.1 i)⁻¹) := by
  have hc : ∀ p : P, algebraMap R K (c p) = 1 := fun p => by
    rw [Subsingleton.elim p 1, map_one, map_one]
  have hm : ∀ (T : SemifieldSeed P F (Fin m)) (hT : S.Reachable T) (k : Fin m),
      upperClusterAlgebra.mutate c (value K hT, T.y, T.B) k =
        (value K (hT.trans (T.reachable_mutate k)), (T.mutate k).y, (T.mutate k).B) := by
    intro T hT k
    refine Prod.ext (funext fun i => ?_) (Prod.ext (Subsingleton.elim _ _) rfl)
    change Function.update (value K hT) k
      ((algebraMap R K (c (T.y k)) * ∏ j, value K hT j ^ (T.B j k).toNat +
        ∏ j, value K hT j ^ (-T.B j k).toNat) /
        (algebraMap R K (c (T.y k + 1)) * value K hT k)) i =
      value K (hT.trans (T.reachable_mutate k)) i
    rcases eq_or_ne i k with rfl | hi
    · simp only [Function.update_self, hc, one_mul]
      exact (eq_div_of_mul_eq (h T hT i) (value_mutate_mul K hT i)).symm
    · exact (Function.update_of_ne hi _ _).trans (value_mutate_of_ne K hT hi).symm
  have h1 : ∀ (ks : List (Fin m)) (T : SemifieldSeed P F (Fin m)) (hT : S.Reachable T),
      ∃ U, ∃ hU : S.Reachable U,
        ks.foldl (upperClusterAlgebra.mutate c) (value K hT, T.y, T.B) =
          (value K hU, U.y, U.B) := by
    intro ks
    induction ks with
    | nil => exact fun T hT => ⟨T, hT, rfl⟩
    | cons k ks ih =>
      intro T hT
      rw [List.foldl_cons, hm]
      exact ih _ _
  have h3 : ∀ (T : SemifieldSeed P F (Fin m)) (hT : S.Reachable T), ∃ ks : List (Fin m),
      ks.foldl (upperClusterAlgebra.mutate c) (value K (.refl S), S.y, S.B) =
        (value K hT, T.y, T.B) := by
    intro T hT
    suffices H : ∃ hT : S.Reachable T, ∃ ks : List (Fin m),
      ks.foldl (upperClusterAlgebra.mutate c) (value K (.refl S), S.y, S.B) =
        (value K hT, T.y, T.B) from H.2
    induction hT with
    | refl => exact ⟨.refl S, [], rfl⟩
    | tail _ hs ih =>
      obtain ⟨k, rfl⟩ := hs
      obtain ⟨hT, ks, hks⟩ := ih
      refine ⟨hT.trans (SemifieldSeed.reachable_mutate _ k), ks ++ [k], ?_⟩
      rw [List.foldl_append, hks]
      exact hm _ hT k
  have h2 := fun U => labelledReachable_valuePair_iff K h (U := U)
  rw [upperClusterAlgebra, Algebra.mem_iInf]
  constructor
  · intro H U hU
    obtain ⟨T, hT, rfl⟩ := (h2 U).1 hU
    obtain ⟨ks, hks⟩ := h3 T hT
    have h4 := H ks
    rw [hks] at h4
    exact h4
  · intro H ks
    obtain ⟨T, hT, hks⟩ := h1 ks S (.refl S)
    rw [hks]
    exact H (valuePair K hT) ((h2 _).2 ⟨T, hT, rfl⟩)

end Pairs

end StatementNotions.UpperClusterAlgebra
