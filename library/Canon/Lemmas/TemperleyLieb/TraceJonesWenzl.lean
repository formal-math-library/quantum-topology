import Canon.Lemmas.TemperleyLieb.CapAt
import Canon.Lemmas.TemperleyLieb.FusionStep
import Canon.Lemmas.TemperleyLieb.GenericClassification
import Canon.Lemmas.TemperleyLieb.GramNondegenerate
import Canon.Lemmas.TemperleyLieb.IdealTop

/-!
# Traces of the Jones–Wenzl elements against families of central elements

Let `τ n` be a linear form on the combinations of Temperley–Lieb diagrams on `n` strands, for
every `n`, such that the family does not see the order of a product with a generator and lets a
cup pass from one side of a product to the other.  Then the value of `τ n` on the Jones–Wenzl
element is the combination of the values `τ j 1` with the coefficients of the Chebyshev
polynomial `S n` (`TemperleyLiebB.trace_jonesWenzl`): Wenzl's recursion for the elements becomes
the recursion `S (n + 2) = X * S (n + 1) - S n` for the values.

For a family `T n` of combinations of diagrams through which cups and caps pass, the linear
forms `x ↦ markovTrace (x * T n)` are of this kind, and the Jones–Wenzl element absorbs `T n`
into the coefficient of its identity diagram.  So the combination of the Markov traces of the
`T j` with the coefficients of `S N` is that coefficient times the Chebyshev value `Δ N`
(`TemperleyLiebB.traceSum_markovTrace_of_slides`); over a domain no denominator is needed.  This
is the algebra behind the fact that the Kauffman bracket of a knot cabled by `S N` is divisible
by the bracket of the unknot cabled by `S N`.

## Main statements

* `TemperleyLiebB.Diagram.cupAt_tensor_id`, `TemperleyLiebB.Diagram.cupAt_self`: the cup at a
  place with one more strand on its right, and the cup at the right end as the bent identity;
* `TemperleyLiebB.traceSum`: the linear form on polynomials with prescribed values on the powers
  of the variable;
* `TemperleyLiebB.trace_jonesWenzl`: the value of a family of linear forms on the Jones–Wenzl
  elements;
* `TemperleyLiebB.compose_capAt_cupAt`: a cap under a cup is a generator;
* `TemperleyLiebB.traceSum_markovTrace_of_isUnit`,
  `TemperleyLiebB.traceSum_markovTrace_of_slides_of_isUnit`,
  `TemperleyLiebB.traceSum_markovTrace_of_slides`: the Markov traces of a central family against
  the Chebyshev polynomial;
* `TemperleyLiebB.markovTrace_mapRange`: change of coefficients.
-/

namespace TemperleyLiebB

open Polynomial

universe u v

variable {k : Type u} [CommRing k] {δ : k}

section CupAt

open Sum

variable {n : ℕ}

/-- The pairing of a cap with one more strand on its right is the pairing of the cap at the same
place. -/
theorem capAtPartner_tensorPartner_idPartner {j : ℕ} (hj : j ≤ n) :
    tensorPartner (capAtPartner j hj) (idPartner 1) =
      capAtPartner j (Nat.le_succ_of_le hj) := by
  funext w
  obtain ⟨w, rfl⟩ := (tensorEquiv (n + 2) n 1 1).surjective w
  rw [tensorPartner_apply]
  rcases w with (i | i) | (i | i)
  · rw [Sum.map_inl, tensorEquiv_inl_inl]
    rcases eq_or_eq_or_exists_skipTwo hj i with rfl | rfl | ⟨i, rfl⟩
    · rw [capAtPartner_inl_left, tensorEquiv_inl_inl]
      exact (capAtPartner_inl_left (Nat.le_succ_of_le hj)).symm
    · rw [capAtPartner_inl_right, tensorEquiv_inl_inl]
      exact (capAtPartner_inl_right (Nat.le_succ_of_le hj)).symm
    · rw [capAtPartner_inl_skipTwo, tensorEquiv_inl_inr]
      have e : (Fin.castAdd 1 (skipTwo j i) : Fin (n + 2 + 1)) =
          skipTwo j (Fin.castAdd 1 i : Fin (n + 1)) := by
        apply Fin.ext
        simp only [Fin.val_castAdd, skipTwo_val]
      rw [e]
      exact (capAtPartner_inl_skipTwo (Nat.le_succ_of_le hj) _).symm
  · rw [Sum.map_inl, tensorEquiv_inl_inr, capAtPartner_inr, tensorEquiv_inl_inl,
      capAtPartner_inr]
    refine congrArg inl (Fin.ext ?_)
    simp only [Fin.val_castAdd, skipTwo_val]
  · rw [Sum.map_inr, tensorEquiv_inr_inl]
    have e : (Fin.natAdd (n + 2) i : Fin (n + 2 + 1)) =
        skipTwo j (Fin.natAdd n i : Fin (n + 1)) := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_natAdd, skipTwo_val]
      rw [if_neg (by omega)]
      omega
    rw [e, capAtPartner_inl_skipTwo]
    rfl
  · rw [Sum.map_inr, tensorEquiv_inr_inr, capAtPartner_inr]
    have e : (skipTwo j (Fin.natAdd n i : Fin (n + 1)) : Fin (n + 1 + 2)) =
        Fin.natAdd (n + 2) i := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_natAdd, skipTwo_val]
      rw [if_neg (by omega)]
      omega
    rw [e]
    rfl

namespace Diagram

/-- The cap with one more strand on its right is the cap at the same place. -/
theorem capAt_tensor_id (j : ℕ) (hj : j ≤ n) :
    (capAt j hj).tensor (Diagram.id 1) = capAt j (Nat.le_succ_of_le hj) :=
  Subtype.ext (capAtPartner_tensorPartner_idPartner hj)

/-- The cup with one more strand on its right is the cup at the same place. -/
theorem cupAt_tensor_id (j : ℕ) (hj : j ≤ n) :
    (cupAt j hj).tensor (Diagram.id 1) = cupAt j (Nat.le_succ_of_le hj) := by
  have h := congrArg Diagram.flip (capAt_tensor_id j hj)
  rw [Diagram.flip_tensor, Diagram.flip_id] at h
  exact h

/-- The cup at the right end is the bent identity diagram. -/
theorem cupAt_self (n : ℕ) : cupAt n (le_refl n) = (Diagram.id (n + 1)).bend := by
  apply Subtype.ext
  funext w
  show Sum.swap (capAtPartner n (le_refl n) (Sum.swap w)) = bendPartner (idPartner (n + 1)) w
  rcases w with i | k
  · have h1 : bendPartner (idPartner (n + 1)) (inl i : Fin n ⊕ Fin (n + 1 + 1)) =
        inr i.castSucc.castSucc := by
      simp only [bendPartner, bendEquiv_symm_inl, idPartner, Sum.swap_inl, bendEquiv_inr]
    rw [h1, Sum.swap_inl, capAtPartner_inr, Sum.swap_inl]
    refine congrArg inr (Fin.ext ?_)
    have := i.isLt
    simp only [skipTwo_val, Fin.val_castSucc]
    rw [if_pos this]
  · induction k using Fin.lastCases with
    | last =>
      have h1 : bendPartner (idPartner (n + 1)) (inr (Fin.last (n + 1)) : Fin n ⊕ Fin (n + 1 + 1)) =
          inr (Fin.last n).castSucc := by
        simp only [bendPartner, bendEquiv_symm_inr_last, idPartner, Sum.swap_inl, bendEquiv_inr]
      rw [h1, Sum.swap_inr]
      have h2 := capAtPartner_inl_right (le_refl n)
      exact congrArg Sum.swap h2
    | cast k =>
      induction k using Fin.lastCases with
      | last =>
        have h1 : bendPartner (idPartner (n + 1))
            (inr (Fin.last n).castSucc : Fin n ⊕ Fin (n + 1 + 1)) = inr (Fin.last (n + 1)) := by
          simp only [bendPartner, bendEquiv_symm_inr_castSucc, idPartner, Sum.swap_inr,
            bendEquiv_inl_last]
        rw [h1, Sum.swap_inr]
        have h2 := capAtPartner_inl_left (le_refl n)
        exact congrArg Sum.swap h2
      | cast i =>
        have h1 : bendPartner (idPartner (n + 1))
            (inr i.castSucc.castSucc : Fin n ⊕ Fin (n + 1 + 1)) = inl i := by
          simp only [bendPartner, bendEquiv_symm_inr_castSucc, idPartner, Sum.swap_inr,
            bendEquiv_inl_castSucc]
        rw [h1, Sum.swap_inr]
        have e : (i.castSucc.castSucc : Fin (n + 2)) = skipTwo n i := by
          apply Fin.ext
          have := i.isLt
          simp only [skipTwo_val, Fin.val_castSucc]
          rw [if_pos this]
        rw [e, capAtPartner_inl_skipTwo]
        rfl

end Diagram

end CupAt

/-- The cup with one more strand on its right, as a juxtaposition of combinations of
diagrams. -/
theorem tensorLin_single_cupAt {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    tensorLin (Finsupp.single (Diagram.cupAt j hj) (1 : k)) (Finsupp.single (Diagram.id 1) 1) =
      Finsupp.single (Diagram.cupAt j (Nat.le_succ_of_le hj)) 1 := by
  rw [tensorLin_single_single, mul_one, Diagram.cupAt_tensor_id]

/-- A cap under the cup at the same place is the diagram of a generator. -/
theorem compose_capAt_cupAt (δ : k) {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    compose δ (Finsupp.single (Diagram.capAt j hj) (1 : k))
        (Finsupp.single (Diagram.cupAt j hj) 1) =
      Finsupp.single (Diagram.cupCap j (Nat.add_lt_add_right (Nat.lt_succ_of_le hj) 1)) 1 := by
  rw [compose_single_single, (Diagram.capAt_comp_cupAt j hj).1, (Diagram.capAt_comp_cupAt j hj).2,
    pow_zero, mul_one, mul_one]

/-- Adding a strand on the right commutes with composition. -/
theorem tensorLin_compose_id (δ : k) {l m p : ℕ} (a : Diagram l m →₀ k) (b : Diagram m p →₀ k) :
    tensorLin (compose δ a b) (Finsupp.single (Diagram.id 1) 1) =
      compose δ (tensorLin a (Finsupp.single (Diagram.id 1) 1))
        (tensorLin b (Finsupp.single (Diagram.id 1) 1)) := by
  rw [compose_tensorLin, compose_id_left]

/-- The linear form on polynomials with the value `t j` on `X ^ j`. -/
noncomputable def traceSum (t : ℕ → k) : k[X] →ₗ[k] k :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton k k (t j)

/-- The linear form `traceSum t` as a sum over the coefficients of the polynomial. -/
theorem traceSum_apply (t : ℕ → k) (p : k[X]) : traceSum t p = p.sum fun j c => c * t j := by
  simp [traceSum, Polynomial.lsum_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- The linear form `traceSum t` on a monomial. -/
theorem traceSum_monomial (t : ℕ → k) (j : ℕ) (a : k) :
    traceSum t (monomial j a) = a * t j := by
  rw [traceSum_apply, Polynomial.sum_monomial_index]
  simp

/-- Multiplying the polynomial by the variable shifts the values by one. -/
theorem traceSum_X_mul (t : ℕ → k) (p : k[X]) :
    traceSum t (X * p) = traceSum (fun j => t (j + 1)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial j a =>
    rw [X_mul_monomial, traceSum_monomial, traceSum_monomial]

/-- The set of generators of the Temperley–Lieb algebra on `n` strands. -/
def genSet (k : Type u) [CommRing k] (δ : k) (n : ℕ) : Set (TL k δ n) :=
  {g | ∃ (i : ℕ) (hi : i + 1 < n), g = TL.gen k δ i hi}

/-- A linear form that does not see the order of a product with a generator does not see the
order of a product with an element of the subalgebra of the generators. -/
theorem map_mul_comm_of_mem_adjoin {n : ℕ} (τ : TL k δ n →ₗ[k] k)
    (hgen : ∀ (i : ℕ) (hi : i + 1 < n) (x : TL k δ n),
      τ (x * TL.gen k δ i hi) = τ (TL.gen k δ i hi * x))
    {y : TL k δ n} (hy : y ∈ Algebra.adjoin k (genSet k δ n)) (x : TL k δ n) :
    τ (x * y) = τ (y * x) := by
  induction hy using Algebra.adjoin_induction generalizing x with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact hgen i hi x
  | algebraMap r => rw [Algebra.commutes]
  | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add, add_mul, map_add, map_add, h₁, h₂]
  | mul y₁ y₂ _ _ h₁ h₂ =>
    rw [← mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]

/-- Adding a strand maps the subalgebra of the generators into the subalgebra of the
generators. -/
theorem addStrand_mem_adjoin {n : ℕ} {y : TL k δ n} (hy : y ∈ Algebra.adjoin k (genSet k δ n)) :
    TL.addStrand k δ n y ∈ Algebra.adjoin k (genSet k δ (n + 1)) := by
  induction hy using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    rw [TL.addStrand_gen]
    exact Algebra.subset_adjoin ⟨i, _, rfl⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, TL.addStrand_one]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) r
  | add y₁ y₂ _ _ h₁ h₂ => rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂
  | mul y₁ y₂ _ _ h₁ h₂ => rw [TL.addStrand_mul]; exact Subalgebra.mul_mem _ h₁ h₂

/-- The elements of Wenzl's recursion lie in the subalgebra of the generators. -/
theorem jonesWenzl_mem_adjoin (δ : k) :
    ∀ n : ℕ, jonesWenzl k δ n ∈ Algebra.adjoin k (genSet k δ n) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [jonesWenzl_zero]; exact Subalgebra.one_mem _
  | one => rw [jonesWenzl_one]; exact Subalgebra.one_mem _
  | more n _ ih =>
    rw [jonesWenzl_add_two]
    have hJ := addStrand_mem_adjoin ih
    have he : TL.gen k δ n (Nat.lt_succ_self (n + 1)) ∈ Algebra.adjoin k (genSet k δ (n + 2)) :=
      Algebra.subset_adjoin ⟨n, _, rfl⟩
    exact Subalgebra.sub_mem _ hJ
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hJ he) hJ) _)

/-- One step of Wenzl's recursion under a linear form that does not see the order of a product
with a generator: the term `J * e * J` contributes the value on `e * J`. -/
theorem map_jonesWenzl_add_two (n : ℕ)
    (hΔ : ∀ j : ℕ, j < n + 1 → IsUnit ((Chebyshev.S k j).eval δ))
    (T : TL k δ (n + 2) →ₗ[k] k)
    (hT : ∀ (i : ℕ) (hi : i + 1 < n + 2) (x : TL k δ (n + 2)),
      T (x * TL.gen k δ i hi) = T (TL.gen k δ i hi * x)) :
    T (jonesWenzl k δ (n + 2)) = T (TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1))) -
      ((Chebyshev.S k n).eval δ * Ring.inverse ((Chebyshev.S k (n + 1)).eval δ)) *
        T (TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
          TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1))) := by
  have hJJ : TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) *
      TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) =
      TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) := by
    rw [← TL.addStrand_mul, jonesWenzl_mul_self hΔ]
  have hJmem := addStrand_mem_adjoin (jonesWenzl_mem_adjoin δ (n + 1))
  have hτJ := map_mul_comm_of_mem_adjoin T hT hJmem
  rw [jonesWenzl_add_two, map_sub, map_smul, smul_eq_mul, hτJ, ← mul_assoc, hJJ, hT]

/-- A linear form that lets the last cup pass from one side of a product to the other takes the
same value on the last generator times a morphism with a strand added and on the partial trace
of the morphism. -/
theorem map_compose_tensorLin_cupCap (τ : ∀ n : ℕ, (Diagram n n →₀ k) →ₗ[k] k) (n : ℕ)
    (hcup : ∀ a : Diagram (n + 2) n →₀ k,
      τ (n + 2) (compose δ a (Finsupp.single (Diagram.id (n + 1)).bend 1)) =
        τ n (compose δ (Finsupp.single (Diagram.id (n + 1)).bend 1) a))
    (z : Diagram (n + 1) (n + 1) →₀ k) :
    τ (n + 2) (compose δ (tensorLin z (Finsupp.single (Diagram.id 1) 1))
        (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1)) =
      τ n (ptrace δ n z) := by
  rw [ptrace_eq_compose]
  have h := hcup (compose δ (tensorLin z (Finsupp.single (Diagram.id 1) 1))
    (Finsupp.single (Diagram.id (n + 1)).bend.flip 1))
  rw [compose_assoc, compose_bend_id_flip_bend_id] at h
  exact h

/-- **Traces of the Jones–Wenzl elements.**  Let `τ` be a family of linear forms on the
Temperley–Lieb algebras which does not see the order of a product with a generator and which
lets a cup pass from one side of a product to the other.  When the Chebyshev values
`Δ 0, …, Δ (n - 1)` at the loop value are units, the value of `τ` on the Jones–Wenzl element on
`n` strands is the combination of the values `τ j 1` with the coefficients of the Chebyshev
polynomial `S n`. -/
theorem trace_jonesWenzl :
    ∀ (n : ℕ) (τ : ∀ n : ℕ, (Diagram n n →₀ k) →ₗ[k] k),
      (∀ (n i : ℕ) (hi : i + 1 < n) (x : Diagram n n →₀ k),
        τ n (compose δ (Finsupp.single (Diagram.cupCap i hi) 1) x) =
          τ n (compose δ x (Finsupp.single (Diagram.cupCap i hi) 1))) →
      (∀ (n j : ℕ) (hj : j ≤ n) (a : Diagram (n + 2) n →₀ k),
        τ (n + 2) (compose δ a (Finsupp.single (Diagram.cupAt j hj) 1)) =
          τ n (compose δ (Finsupp.single (Diagram.cupAt j hj) 1) a)) →
      (∀ j : ℕ, j < n → IsUnit ((Chebyshev.S k j).eval δ)) →
      τ n (jonesWenzl k δ n) =
        traceSum (fun j => τ j (Finsupp.single (Diagram.id j) 1)) (Chebyshev.S k n) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro τ _ _ _
    rw [Nat.cast_zero, Chebyshev.S_zero, ← monomial_zero_one, traceSum_monomial, one_mul]
    rfl
  | one =>
    intro τ _ _ _
    rw [Nat.cast_one, Chebyshev.S_one, ← monomial_one_one_eq_X, traceSum_monomial, one_mul]
    rfl
  | more n ih0 ih1 =>
    intro τ hgen hcup hΔ
    have hΔ1 : ∀ j : ℕ, j < n + 1 → IsUnit ((Chebyshev.S k j).eval δ) :=
      fun j hj => hΔ j (by omega)
    -- the family shifted by one strand
    let τ' : ∀ m : ℕ, (Diagram m m →₀ k) →ₗ[k] k := fun m =>
      (τ (m + 1)).comp ((tensorLin (k := k)).flip (Finsupp.single (Diagram.id 1) 1))
    have hτ' : ∀ (m : ℕ) (x : Diagram m m →₀ k),
        τ' m x = τ (m + 1) (tensorLin x (Finsupp.single (Diagram.id 1) 1)) := fun m x => rfl
    have hgen' : ∀ (m i : ℕ) (hi : i + 1 < m) (x : Diagram m m →₀ k),
        τ' m (compose δ (Finsupp.single (Diagram.cupCap i hi) 1) x) =
          τ' m (compose δ x (Finsupp.single (Diagram.cupCap i hi) 1)) := by
      intro m i hi x
      have h := hgen (m + 1) i (Nat.lt_succ_of_lt hi)
        (tensorLin x (Finsupp.single (Diagram.id 1) 1))
      have hc : tensorLin (Finsupp.single (Diagram.cupCap i hi) (1 : k))
          (Finsupp.single (Diagram.id 1) 1) =
          Finsupp.single (Diagram.cupCap i (Nat.lt_succ_of_lt hi)) 1 := by
        rw [tensorLin_single_single, Diagram.cupCap_tensor_id, mul_one]
      rw [hτ', hτ', tensorLin_compose_id, tensorLin_compose_id, hc]
      exact h
    have hcup' : ∀ (m j : ℕ) (hj : j ≤ m) (a : Diagram (m + 2) m →₀ k),
        τ' (m + 2) (compose δ a (Finsupp.single (Diagram.cupAt j hj) 1)) =
          τ' m (compose δ (Finsupp.single (Diagram.cupAt j hj) 1) a) := by
      intro m j hj a
      rw [hτ', hτ', tensorLin_compose_id, tensorLin_compose_id, tensorLin_single_cupAt]
      exact hcup (m + 1) j (Nat.le_succ_of_le hj) (tensorLin a (Finsupp.single (Diagram.id 1) 1))
    have h1 := ih1 τ' hgen' hcup' hΔ1
    have h0 := ih0 τ hgen hcup (fun j hj => hΔ j (by omega))
    have hτ'1 : (fun j => τ' j (Finsupp.single (Diagram.id j) 1)) =
        fun j => τ (j + 1) (Finsupp.single (Diagram.id (j + 1)) 1) := by
      funext j
      rw [hτ', tensorLin_id_id]
    rw [hτ'1] at h1
    -- the recursion
    have hT : ∀ (i : ℕ) (hi : i + 1 < n + 2) (x : TL k δ (n + 2)),
        (τ (n + 2) : TL k δ (n + 2) →ₗ[k] k) (x * TL.gen k δ i hi) =
          (τ (n + 2) : TL k δ (n + 2) →ₗ[k] k) (TL.gen k δ i hi * x) := by
      intro i hi x
      rw [TL.mul_def, TL.mul_def, TL.gen_eq, TL.basis_apply]
      exact hgen (n + 2) i hi x
    have hE : (TL.gen k δ n (Nat.lt_succ_self (n + 1)) : TL k δ (n + 2)) =
        (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) (1 : k) :
          Diagram (n + 2) (n + 2) →₀ k) := TL.basis_apply _
    have e2 : (τ (n + 2) : TL k δ (n + 2) →ₗ[k] k) (TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
          TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1))) =
        τ n (ptrace δ n (jonesWenzl k δ (n + 1))) :=
      (congrArg (fun y => τ (n + 2) (compose δ (tensorLin (jonesWenzl k δ (n + 1))
        (Finsupp.single (Diagram.id 1) 1)) y)) hE).trans
        (map_compose_tensorLin_cupCap τ n
          (fun a => by
            have h := hcup n n (le_refl n) a
            rw [Diagram.cupAt_self] at h
            exact h)
          (jonesWenzl k δ (n + 1)))
    have hrec : τ (n + 2) (jonesWenzl k δ (n + 2)) = τ' (n + 1) (jonesWenzl k δ (n + 1)) -
        ((Chebyshev.S k n).eval δ * Ring.inverse ((Chebyshev.S k (n + 1)).eval δ)) *
          τ n (ptrace δ n (jonesWenzl k δ (n + 1))) :=
      (map_jonesWenzl_add_two n hΔ1 (τ (n + 2)) hT).trans
        (congrArg (fun y => τ' (n + 1) (jonesWenzl k δ (n + 1)) -
          ((Chebyshev.S k n).eval δ * Ring.inverse ((Chebyshev.S k (n + 1)).eval δ)) * y) e2)
    have hS : Chebyshev.S k ((n + 2 : ℕ) : ℤ) =
        X * Chebyshev.S k ((n + 1 : ℕ) : ℤ) - Chebyshev.S k (n : ℤ) := by
      push_cast
      exact Chebyshev.S_add_two k n
    rw [hS, map_sub, traceSum_X_mul, ← h1, ← h0, hrec]
    congr 1
    have hu1 := hΔ (n + 1) (by omega)
    have hu0 := hΔ n (by omega)
    have hq : τ n (ptrace δ n (jonesWenzl k δ (n + 1))) =
        ((Chebyshev.S k (n + 1)).eval δ * Ring.inverse ((Chebyshev.S k n).eval δ)) *
          τ n (jonesWenzl k δ n) :=
      (congrArg (τ n) (ptrace_jonesWenzl_succ hΔ1)).trans ((τ n).map_smul _ _)
    rw [hq, ← mul_assoc]
    push_cast at hu1
    have key : (Chebyshev.S k (n : ℤ)).eval δ *
        Ring.inverse ((Chebyshev.S k ((n : ℤ) + 1)).eval δ) *
        ((Chebyshev.S k ((n : ℤ) + 1)).eval δ * Ring.inverse ((Chebyshev.S k (n : ℤ)).eval δ)) =
        1 := by
      rw [mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hu1, one_mul,
        Ring.mul_inverse_cancel _ hu0]
    rw [key, one_mul]

/-- The Markov traces of a family of central elements against the Chebyshev polynomial.  Let
`T n` be a combination of diagrams on `n` strands, for every `n`, such that `T n` commutes with
the generators and a cup passes through the family: `T (n + 2)` above the cup at a place `j` is
the cup above `T n`.  When the Chebyshev values `Δ 0, …, Δ (N - 1)` at the loop value are
units, the combination of the Markov traces of the `T j` with the coefficients of the Chebyshev
polynomial `S N` is the coefficient of the identity diagram in `T N` times `Δ N`. -/
theorem traceSum_markovTrace_of_isUnit (δ : k) (T : ∀ n : ℕ, Diagram n n →₀ k)
    (hgen : ∀ (n i : ℕ) (hi : i + 1 < n),
      compose δ (Finsupp.single (Diagram.cupCap i hi) 1) (T n) =
        compose δ (T n) (Finsupp.single (Diagram.cupCap i hi) 1))
    (hcup : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (Finsupp.single (Diagram.cupAt j hj) 1) (T (n + 2)) =
        compose δ (T n) (Finsupp.single (Diagram.cupAt j hj) 1))
    (N : ℕ) (hΔ : ∀ j : ℕ, j < N → IsUnit ((Chebyshev.S k j).eval δ)) :
    traceSum (fun j => markovTrace k δ j (T j)) (Chebyshev.S k N) =
      TL.eps k δ N (T N) * (Chebyshev.S k N).eval δ := by
  let tr : ∀ n : ℕ, (Diagram n n →₀ k) →ₗ[k] k := fun n => markovTrace k δ n
  have htr : ∀ {m n : ℕ} (x : Diagram m n →₀ k) (y : Diagram n m →₀ k),
      tr m (compose δ x y) = tr n (compose δ y x) := fun x y => markovTrace_compose_comm x y
  let τ : ∀ n : ℕ, (Diagram n n →₀ k) →ₗ[k] k := fun n => (tr n).comp ((compose δ).flip (T n))
  have hτ : ∀ (n : ℕ) (x : Diagram n n →₀ k), τ n x = tr n (compose δ x (T n)) := fun n x => rfl
  have h := trace_jonesWenzl (δ := δ) N τ
    (by
      intro n i hi x
      rw [hτ, hτ, compose_assoc, compose_assoc, hgen n i hi, ← compose_assoc δ x (T n),
        htr (compose δ x (T n))])
    (by
      intro n j hj a
      rw [hτ, hτ, compose_assoc, hcup n j hj, ← compose_assoc, htr, compose_assoc])
    hΔ
  have h2 : (fun j => τ j (Finsupp.single (Diagram.id j) 1)) = fun j => tr j (T j) := by
    funext j
    rw [hτ, compose_id_left]
  rw [h2] at h
  have h3 : compose δ (jonesWenzl k δ N) (T N) = TL.eps k δ N (T N) • jonesWenzl k δ N :=
    mul_jonesWenzl hΔ (T N)
  have h4 : τ N (jonesWenzl k δ N) = TL.eps k δ N (T N) * (Chebyshev.S k N).eval δ :=
    calc τ N (jonesWenzl k δ N) = tr N (TL.eps k δ N (T N) • jonesWenzl k δ N) :=
          congrArg (tr N) h3
      _ = TL.eps k δ N (T N) * tr N (jonesWenzl k δ N) := (tr N).map_smul _ _
      _ = _ := congrArg (fun y => TL.eps k δ N (T N) * y) (markovTrace_jonesWenzl N hΔ)
  exact h.symm.trans h4

/-- The Markov traces of a family through which cups and caps pass, against the Chebyshev
polynomial.  Let `T n` be a combination of diagrams on `n` strands, for every `n`, such that
`T (n + 2)` above the cup at a place `j` is the cup above `T n`, and the cap at `j` above
`T (n + 2)` is `T n` above the cap.  When the Chebyshev values `Δ 0, …, Δ (N - 1)` at the loop
value are units, the combination of the Markov traces of the `T j` with the coefficients of the
Chebyshev polynomial `S N` is the coefficient of the identity diagram in `T N` times `Δ N`. -/
theorem traceSum_markovTrace_of_slides_of_isUnit (δ : k) (T : ∀ n : ℕ, Diagram n n →₀ k)
    (hcup : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (Finsupp.single (Diagram.cupAt j hj) 1) (T (n + 2)) =
        compose δ (T n) (Finsupp.single (Diagram.cupAt j hj) 1))
    (hcap : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (T (n + 2)) (Finsupp.single (Diagram.capAt j hj) 1) =
        compose δ (Finsupp.single (Diagram.capAt j hj) 1) (T n))
    (N : ℕ) (hΔ : ∀ j : ℕ, j < N → IsUnit ((Chebyshev.S k j).eval δ)) :
    traceSum (fun j => markovTrace k δ j (T j)) (Chebyshev.S k N) =
      TL.eps k δ N (T N) * (Chebyshev.S k N).eval δ := by
  refine traceSum_markovTrace_of_isUnit δ T ?_ hcup N hΔ
  intro n i hi
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hj : i ≤ m := by omega
  rw [← compose_capAt_cupAt δ i hj, compose_assoc, hcup m i hj, ← compose_assoc, ← hcap m i hj,
    compose_assoc]

section mapRange

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] (φ : R →+* S)

/-- The Markov trace of a combination of diagrams, as a sum over all diagrams. -/
theorem markovTrace_eq_sum (δ : k) {n : ℕ} (x : Diagram n n →₀ k) :
    markovTrace k δ n x = ∑ a : Diagram n n, x a * δ ^ a.closureLoops :=
  (Finsupp.lift_apply (M := k) (R := k) (X := Diagram n n) (fun a => δ ^ a.closureLoops) x).trans
    (Finsupp.sum_fintype _ _ fun _ => zero_smul _ _)

/-- Change of coefficients commutes with the Markov trace. -/
theorem markovTrace_mapRange (δ : R) {n : ℕ} (x : Diagram n n →₀ R) :
    markovTrace S (φ δ) n (Finsupp.mapRange φ (map_zero φ) x : Diagram n n →₀ S) =
      φ (markovTrace R δ n x) := by
  refine (markovTrace_eq_sum (φ δ) _).trans (Eq.trans ?_ (congrArg φ (markovTrace_eq_sum δ x)).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.mapRange_apply, map_mul, map_pow]

/-- Change of coefficients of the linear form `traceSum`. -/
theorem traceSum_map (t : ℕ → R) (p : R[X]) :
    traceSum (fun j => φ (t j)) (p.map φ) = φ (traceSum t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
  | monomial j a => rw [map_monomial, traceSum_monomial, traceSum_monomial, map_mul]

end mapRange

/-- The Markov traces of a family through which cups and caps pass, against the Chebyshev
polynomial, over a domain.  Let `T n` be a combination of diagrams on `n` strands with
coefficients in a domain, for every `n`, such that `T (n + 2)` above the cup at a place `j` is
the cup above `T n`, and the cap at `j` above `T (n + 2)` is `T n` above the cap.
When the Chebyshev values `Δ 0, …, Δ (N - 1)` at the loop value are not zero, the combination of
the Markov traces of the `T j` with the coefficients of the Chebyshev polynomial `S N` is the
coefficient of the identity diagram in `T N` times `Δ N`; no denominator is needed. -/
theorem traceSum_markovTrace_of_slides {R : Type u} [CommRing R] [IsDomain R] (δ : R)
    (T : ∀ n : ℕ, Diagram n n →₀ R)
    (hcup : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (Finsupp.single (Diagram.cupAt j hj) 1) (T (n + 2)) =
        compose δ (T n) (Finsupp.single (Diagram.cupAt j hj) 1))
    (hcap : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (T (n + 2)) (Finsupp.single (Diagram.capAt j hj) 1) =
        compose δ (Finsupp.single (Diagram.capAt j hj) 1) (T n))
    (N : ℕ) (hΔ : ∀ j : ℕ, j < N → (Chebyshev.S R j).eval δ ≠ 0) :
    traceSum (fun j => markovTrace R δ j (T j)) (Chebyshev.S R N) =
      TL.eps R δ N (T N) * (Chebyshev.S R N).eval δ := by
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hS : ∀ j : ℕ,
      (Chebyshev.S (FractionRing R) j).eval (φ δ) = φ ((Chebyshev.S R j).eval δ) := by
    intro j
    rw [← Chebyshev.map_S φ, eval_map, eval₂_at_apply]
  have hsingle : ∀ {m n : ℕ} (a : Diagram m n),
      Finsupp.mapRange φ (map_zero φ) (Finsupp.single a (1 : R)) = Finsupp.single a 1 := by
    intro m n a
    rw [Finsupp.mapRange_single, map_one]
  have key := traceSum_markovTrace_of_slides_of_isUnit (φ δ)
    (fun n => Finsupp.mapRange φ (map_zero φ) (T n))
    (by
      intro n j hj
      have h := congrArg (Finsupp.mapRange φ (map_zero φ)) (hcup n j hj)
      rw [mapRange_compose, mapRange_compose, hsingle] at h
      exact h)
    (by
      intro n j hj
      have h := congrArg (Finsupp.mapRange φ (map_zero φ)) (hcap n j hj)
      rw [mapRange_compose, mapRange_compose, hsingle] at h
      exact h)
    N (fun j hj => by
      rw [hS]
      exact ((map_ne_zero_iff φ hφ).2 (hΔ j hj)).isUnit)
  apply hφ
  have e1 : φ (traceSum (fun j => markovTrace R δ j (T j)) (Chebyshev.S R N)) =
      traceSum (fun j => markovTrace (FractionRing R) (φ δ) j
        (Finsupp.mapRange φ (map_zero φ) (T j) : Diagram j j →₀ FractionRing R))
        (Chebyshev.S (FractionRing R) N) := by
    rw [← Chebyshev.map_S φ, ← traceSum_map]
    exact congrArg (fun t => traceSum t ((Chebyshev.S R N).map φ))
      (funext fun j => (markovTrace_mapRange φ δ (T j)).symm)
  have e2 : φ (TL.eps R δ N (T N) * (Chebyshev.S R N).eval δ) =
      TL.eps (FractionRing R) (φ δ) N
          (Finsupp.mapRange φ (map_zero φ) (T N) : Diagram N N →₀ FractionRing R) *
        (Chebyshev.S (FractionRing R) N).eval (φ δ) := by
    rw [map_mul, hS]
    rfl
  exact e1.trans (key.trans e2.symm)

end TemperleyLiebB
