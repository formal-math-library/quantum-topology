/-
Upper cluster algebras without coefficients.
-/
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.Clusters
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.ValuePair

/-!
# The upper cluster algebra of a cluster and its exchange matrix

Moon and Wong have no coefficients: a seed is a cluster with an exchange matrix, and a mutation is
given by the exchange relation.

## Main results

* `StatementNotions.UpperClusterAlgebra.mem_upperClusterAlgebra_one_iff`
-/

open Cluster ClusterAlgebra Relation

namespace StatementNotions.UpperClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K} {y : ι → P} {B : Matrix ι ι ℤ}

/-- If the steps of a relation are those of a family of maps, then repeated steps are those of a
list. -/
theorem reflTransGen_iff_exists_foldl {α β γ : Type*} {r : β → β → Prop} {f : α → β}
    {m : α → γ → α} {p : α → Prop} (hp : ∀ a k, p a → p (m a k))
    (hr : ∀ a b, p a → (r (f a) b ↔ ∃ k, f (m a k) = b)) {a : α} (ha : p a) {b : β} :
    ReflTransGen r (f a) b ↔ ∃ ks : List γ, f (ks.foldl m a) = b := by
  refine ⟨fun h => ?_, ?_⟩
  · suffices h : ∃ ks : List γ, p (ks.foldl m a) ∧ f (ks.foldl m a) = b from h.imp fun _ h => h.2
    induction h with
    | refl => exact ⟨[], ha, rfl⟩
    | tail _ h ih =>
      obtain ⟨ks, hks, rfl⟩ := ih
      obtain ⟨k, rfl⟩ := (hr _ _ hks).1 h
      exact ⟨ks ++ [k], by simpa using hp _ k hks, by simp⟩
  · rintro ⟨ks, rfl⟩
    induction ks generalizing a with
    | nil => exact .refl
    | cons k ks ih => exact .head ((hr _ _ ha).2 ⟨k, rfl⟩) (ih (hp _ k ha))

omit [DecidableEq ι] in
/-- The powers with positive exponents. -/
theorem prod_pow_toNat (x : ι → K) (b : ι → ℤ) :
    ∏ i, x i ^ (b i).toNat = ∏ i with 0 < b i, x i ^ b i := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [← zpow_natCast, Int.toNat_of_nonneg h.le]
  · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]

/-- **The upper cluster algebra of Moon and Wong.** Without coefficients a seed is a cluster `x`
with a matrix `B`, and a mutation in direction `k` is given by the exchange relation and by the
mutation of `B`. The upper cluster algebra of `(x, B)` is the intersection of the rings of Laurent
polynomials in the clusters of all seeds to which repeated mutations lead. In characteristic two no
column of `B` may be zero, as the exchange relation would then make a variable zero. -/
theorem mem_upperClusterAlgebra_one_iff {hx : AlgebraicIndependent R x}
    {hK : Subfield.closure (Set.range (algebraMap R K) ∪ Set.range x) = ⊤}
    {hB : B.IsSkewSymmetrizable} (h2 : (2 : R) ≠ 0 ∨ ∀ k, ∃ j, B j k ≠ 0) {z : K} :
    z ∈ upperClusterAlgebra (1 : P →* R) hx hK y hB ↔ ∀ (x' : ι → K) (B' : Matrix ι ι ℤ),
      ReflTransGen (fun S T : (ι → K) × Matrix ι ι ℤ => ∃ k,
          S.1 k * T.1 k = ∏ j with 0 < S.2 j k, S.1 j ^ S.2 j k +
            ∏ j with S.2 j k < 0, S.1 j ^ (-S.2 j k) ∧
          (∀ i ≠ k, T.1 i = S.1 i) ∧
          ∀ i j, T.2 i j = if i = k ∨ j = k then -S.2 i j else
            S.2 i j + (|S.2 i k| * S.2 k j + S.2 i k * |S.2 k j|) / 2) (x, B) (x', B') →
        z ∈ Algebra.adjoin R (Set.range x' ∪ Set.range fun i => (x' i)⁻¹) := by
  have := (algebraMap R K).domain_nontrivial
  have key (x' : ι → K) (B' : Matrix ι ι ℤ) :=
    reflTransGen_iff_exists_foldl (γ := ι) (b := (x', B'))
      (r := fun S T : (ι → K) × Matrix ι ι ℤ => ∃ k,
          S.1 k * T.1 k = ∏ j with 0 < S.2 j k, S.1 j ^ S.2 j k +
            ∏ j with S.2 j k < 0, S.1 j ^ (-S.2 j k) ∧
          (∀ i ≠ k, T.1 i = S.1 i) ∧
          ∀ i j, T.2 i j = if i = k ∨ j = k then -S.2 i j else
            S.2 i j + (|S.2 i k| * S.2 k j + S.2 i k * |S.2 k j|) / 2)
      (f := fun t : (ι → K) × (ι → P) × Matrix ι ι ℤ => (t.1, t.2.2))
      (m := upperClusterAlgebra.mutate (1 : P →* R)) (p := fun t => AlgebraicIndependent R t.1 ∧
        t.2.2.IsSkewSymmetrizable ∧ ((2 : R) ≠ 0 ∨ ∀ k, ∃ j, t.2.2 j k ≠ 0)) ?_ ?_ (a := (x, y, B))
      ⟨hx, hB, h2⟩
  · simp only [key, upperClusterAlgebra, Algebra.mem_iInf]
    refine ⟨fun h x' B' ⟨ks, hks⟩ => ?_, fun h ks => h _ _ ⟨ks, rfl⟩⟩
    cases hks
    exact h ks
  · rintro ⟨x, y, B⟩ k ⟨hx, hB, h⟩
    refine ⟨algebraicIndependent_mutate hx hB k ?_, isSkewSymmetrizable_matrixMutation hB k,
      h.imp_right fun h j => ?_⟩
    · simpa using prod_add_prod_ne_zero hx (h.imp_right fun h => h k)
    · by_contra! h0
      obtain ⟨i, hi⟩ := h j
      have h0 (i) : matrixMutation id B k i j = 0 := h0 i
      rw [← matrixMutation_matrixMutation id B k] at hi
      generalize matrixMutation id B k = B' at hi h0
      simp [matrixMutation, h0] at hi
  · rintro ⟨x, y, B⟩ ⟨x', B'⟩ ⟨hx, hB, h⟩
    refine exists_congr fun k => ?_
    have hk := hx.ne_zero k
    simp only [upperClusterAlgebra.mutate, Prod.mk.injEq, prod_pow_toNat, MonoidHom.one_apply,
      map_one, one_mul, Function.update_eq_iff, Left.neg_pos_iff, and_assoc, ← Matrix.ext_iff]
    refine and_congr ?_ (and_congr (forall₂_congr fun _ _ => eq_comm)
      (forall₂_congr fun _ _ => eq_comm))
    rw [div_eq_iff hk, mul_comm, eq_comm]

end StatementNotions.UpperClusterAlgebra
