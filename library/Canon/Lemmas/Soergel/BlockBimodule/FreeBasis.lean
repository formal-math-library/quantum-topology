import Canon.Lemmas.Soergel.BlockBimodule.Staircase
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The polynomials are free over those symmetric in blocks

For a colouring `c` of the variables whose colours are intervals, the polynomial ring `R` over a
domain is free over the polynomials `R^P` symmetric in each colour on the monomials in which the
exponent of a variable is at most the number of earlier variables of its colour.

Independence holds for any colouring, in the stronger form that no combination of these monomials
with polynomial coefficients vanishes together with all its transforms by permutations that fix
`R^P`: grouped by the exponent of the least variable involved, it is a polynomial in that variable
of degree less than the number of its values. The monomials span because they occur as the right
factors of the central class `blockDiagonal k c`, whose top divided difference is `1 ⊗ 1`.

## Main results

* `Soergel.blockBasis`: the basis.
* `Soergel.blockBasis_repr_mem`: its coordinates respect the grading.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type*}

open scoped Classical in
/-- The number of earlier variables of the colour of the variable `b`. -/
def earlierCount (c : Fin n → ι) (b : Fin n) : ℕ :=
  (Finset.univ.filter fun a => a < b ∧ c a = c b).card

open scoped Classical in
/-- The exponents supported on a set of variables, each at most the number of earlier variables
of its colour. -/
def boxExponents (c : Fin n → ι) (s : Finset (Fin n)) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun b => if b ∈ s then Finset.range (earlierCount c b + 1) else {0}

/-- Membership in `boxExponents`. -/
theorem mem_boxExponents {c : Fin n → ι} {s : Finset (Fin n)} {e : Fin n → ℕ} :
    e ∈ boxExponents c s ↔ ∀ b, e b ≤ earlierCount c b ∧ (b ∉ s → e b = 0) := by
  classical
  simp only [boxExponents, Fintype.mem_piFinset]
  refine forall_congr' fun b => ?_
  by_cases hb : b ∈ s <;> simp [hb]
  omega

/-- The exponents of the monomials of the basis of `R` over `R^P`. -/
def blockExponents (c : Fin n → ι) : Finset (Fin n → ℕ) := boxExponents c Finset.univ

/-- Membership in `blockExponents`. -/
theorem mem_blockExponents {c : Fin n → ι} {e : Fin n → ℕ} :
    e ∈ blockExponents c ↔ ∀ b, e b ≤ earlierCount c b := by
  simp [blockExponents, mem_boxExponents]

/-- The monomial of a sum of exponents. -/
theorem monomialOf_add (e f : Fin n → ℕ) :
    (monomialOf (e + f) : MvPolynomial (Fin n) k) = monomialOf e * monomialOf f := by
  simp [monomialOf, pow_add, Finset.prod_mul_distrib]

/-- The monomial of exponent zero. -/
theorem monomialOf_zero : (monomialOf 0 : MvPolynomial (Fin n) k) = 1 := by simp [monomialOf]

/-- The monomial with one exponent is a power of the variable. -/
theorem monomialOf_single (a : Fin n) (i : ℕ) :
    (monomialOf (Pi.single a i) : MvPolynomial (Fin n) k) = X a ^ i := by
  classical
  rw [monomialOf, Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A monomial is homogeneous of twice the sum of its exponents. -/
theorem monomialOf_mem_polyPiece (e : Fin n → ℕ) :
    (monomialOf e : MvPolynomial (Fin n) k) ∈ polyPiece k n (2 * ∑ b, (e b : ℤ)) := by
  unfold monomialOf polyPiece
  rw [mem_weightedHomogeneousSubmodule, Finset.mul_sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun b _ => ?_
  have := (isWeightedHomogeneous_X k (fun _ : Fin n => (2 : ℤ)) b).pow (e b)
  rwa [nsmul_eq_mul, mul_comm] at this

/-- The exponents on one more variable, grouped by the exponent of that variable. -/
theorem sum_boxExponents_insert {M : Type*} [AddCommMonoid M] (c : Fin n → ι)
    {s : Finset (Fin n)} {a : Fin n} (has : a ∉ s) (F : (Fin n → ℕ) → M) :
    ∑ e ∈ boxExponents c (insert a s), F e =
      ∑ i ∈ Finset.range (earlierCount c a + 1), ∑ e ∈ boxExponents c s,
        F (e + Pi.single a i) := by
  classical
  rw [← Finset.sum_product']
  refine (Finset.sum_bij' (fun p _ => p.2 + Pi.single a p.1)
    (fun f _ => (f a, Function.update f a 0)) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, mem_boxExponents] at hp
    refine mem_boxExponents.2 fun x => ?_
    by_cases hx : x = a
    · subst hx
      simp only [Pi.add_apply, Pi.single_eq_same, (hp.2 x).2 has, zero_add,
        Finset.mem_insert_self, not_true_eq_false, false_imp_iff, and_true]
      omega
    · simpa [hx] using hp.2 x
  · intro f hf
    rw [mem_boxExponents] at hf
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hf a).1),
      mem_boxExponents.2 fun x => ?_⟩
    by_cases hx : x = a
    · subst hx
      simp
    · simpa [hx] using hf x
  · intro p hp
    rw [Finset.mem_product, mem_boxExponents] at hp
    refine Prod.ext (by simp [(hp.2 a).2 has]) (funext fun x => ?_)
    by_cases hx : x = a
    · subst hx
      simp [(hp.2 x).2 has]
    · simp [hx]
  · intro f _
    funext x
    by_cases hx : x = a
    · subst hx
      simp
    · simp [hx]

section Independence

variable [IsDomain k]

/-- If the combinations of the monomials on `a` and `s` vanish with all their transforms, so do
those with a fixed exponent of `a`, the least of these variables. -/
theorem sum_mul_rename_eq_zero_of_insert (c : Fin n → ι) {s : Finset (Fin n)} {a : Fin n}
    (ha : ∀ x ∈ s, a < x) (d : (Fin n → ℕ) → MvPolynomial (Fin n) k)
    (h : ∀ τ : Equiv.Perm (Fin n), (∀ f ∈ blockInvariants k c, rename τ f = f) →
      ∑ e ∈ boxExponents c (insert a s), d e * rename τ (monomialOf e) = 0)
    {i : ℕ} (hi : i ∈ Finset.range (earlierCount c a + 1)) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ f ∈ blockInvariants k c, rename τ f = f) :
    ∑ e ∈ boxExponents c s, d (e + Pi.single a i) * rename τ (monomialOf e) = 0 := by
  classical
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  obtain ⟨q, hq⟩ : ∃ q : Polynomial (MvPolynomial (Fin n) k),
      q = ∑ i ∈ Finset.range (earlierCount c a + 1), Polynomial.C
        (∑ e ∈ boxExponents c s, d (e + Pi.single a i) * rename τ (monomialOf e)) *
          Polynomial.X ^ i := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin n),
      V = Finset.univ.filter fun b => b ≤ a ∧ c b = c a := ⟨_, rfl⟩
  have hVcard : V.card = earlierCount c a + 1 := by
    have : V = insert a (Finset.univ.filter fun b => b < a ∧ c b = c a) := by
      ext b
      rw [hV]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1.eq_or_lt with h3 | h3
        · exact Or.inl h3
        · exact Or.inr ⟨h3, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, rfl⟩
        · exact ⟨h1.le, h2⟩
    rw [this, Finset.card_insert_of_notMem (by simp), earlierCount]
  have hroot : ∀ b ∈ V, q.eval (X (τ b)) = 0 := by
    intro b hb
    rw [hV, Finset.mem_filter] at hb
    have hτ' : ∀ f ∈ blockInvariants k c,
        rename (Equiv.swap a b |>.trans τ) f = f := fun f hf => by
      rw [Equiv.coe_trans, ← rename_rename, hf a b hb.2.2.symm, hτ f hf]
    have h1 := h _ hτ'
    rw [← h1, sum_boxExponents_insert c has, hq, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have hlow : rename (Equiv.swap a b |>.trans τ) (monomialOf e : MvPolynomial (Fin n) k) =
        rename τ (monomialOf e) := by
      simp only [monomialOf, map_prod, map_pow, rename_X]
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx : e x = 0
      · simp [hx]
      · have hxs : x ∈ s := by
          by_contra hxs
          exact hx ((mem_boxExponents.1 he x).2 hxs)
        rw [Equiv.trans_apply,
          Equiv.swap_apply_of_ne_of_ne (ha x hxs).ne' (lt_of_le_of_lt hb.2.1 (ha x hxs)).ne']
    rw [monomialOf_add, map_mul, hlow, monomialOf_single, map_pow, rename_X,
      Equiv.trans_apply, Equiv.swap_apply_left, mul_assoc]
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q
      (V.image fun b => X (τ b)) ?_ ?_
    · intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨b, hb, rfl⟩ := hr
      exact hroot b hb
    · rw [Finset.card_image_of_injective _
        (fun x y hxy => τ.injective (MvPolynomial.X_injective hxy)), hVcard, hq]
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
  have h2 := congrArg (Polynomial.coeff · i) hq0
  simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, if_pos hi, Polynomial.coeff_zero] at h2
  exact h2

/-- **Independence.** Coefficients `d e` are zero if the combinations `∑ d e τ(x^e)` vanish for
all the permutations `τ` of the variables that fix the symmetric polynomials. -/
theorem eq_zero_of_sum_mul_rename_eq_zero (c : Fin n → ι) (s : Finset (Fin n))
    (d : (Fin n → ℕ) → MvPolynomial (Fin n) k)
    (h : ∀ τ : Equiv.Perm (Fin n), (∀ f ∈ blockInvariants k c, rename τ f = f) →
      ∑ e ∈ boxExponents c s, d e * rename τ (monomialOf e) = 0) :
    ∀ e ∈ boxExponents c s, d e = 0 := by
  induction s using Finset.induction_on_min generalizing d with
  | empty =>
    intro e he
    have he0 : e = 0 := funext fun b => (mem_boxExponents.1 he b).2 (Finset.notMem_empty b)
    have hbox : boxExponents c (∅ : Finset (Fin n)) = {(0 : Fin n → ℕ)} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_boxExponents.2 fun b => by simp, ?_⟩
      exact fun f hf => funext fun b => (mem_boxExponents.1 hf b).2 (Finset.notMem_empty b)
    have h1 := h 1 fun f _ => by simp
    rw [hbox, Finset.sum_singleton, monomialOf_zero, map_one, mul_one] at h1
    rw [he0, h1]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    intro e he
    have hcoeff : ∀ i ∈ Finset.range (earlierCount c a + 1), ∀ τ : Equiv.Perm (Fin n),
        (∀ f ∈ blockInvariants k c, rename τ f = f) →
        ∑ e ∈ boxExponents c s, d (e + Pi.single a i) * rename τ (monomialOf e) = 0 :=
      fun i hi τ hτ => sum_mul_rename_eq_zero_of_insert c ha d h hi τ hτ
    rw [mem_boxExponents] at he
    have he' : Function.update e a 0 ∈ boxExponents c s := by
      refine mem_boxExponents.2 fun x => ?_
      by_cases hx : x = a
      · subst hx
        simp
      · simpa [hx] using he x
    obtain ⟨i, hi⟩ : ∃ i, i = e a := ⟨_, rfl⟩
    have hmem : i ∈ Finset.range (earlierCount c a + 1) :=
      Finset.mem_range.2 (hi ▸ Nat.lt_succ_of_le (he a).1)
    have h3 : d (Function.update e a 0 + Pi.single a i) = 0 :=
      ih (fun f => d (f + Pi.single a i))
        (fun τ hτ => by
          have hh := hcoeff i hmem τ hτ
          exact hh)
        (Function.update e a 0) he'
    rw [hi] at h3
    have h4 : Function.update e a 0 + Pi.single a (e a) = e := by
      funext x
      by_cases hx : x = a
      · subst hx
        simp
      · simp [hx]
    rwa [h4] at h3

end Independence

section Spanning

/-- The diagonal class is a combination of the monomials of the basis on the right. -/
theorem exists_blockDiagonal_eq_sum (c : Fin n → ι) :
    ∃ u : (Fin n → ℕ) → MvPolynomial (Fin n) k,
      blockDiagonal k c = ∑ e ∈ blockExponents c,
        (u e ⊗ₜ[blockInvariants k c] monomialOf e : BlockRing k c) := by
  classical
  have hexp : ∀ t ⊆ colourPairs c, (fun b => (t.filter fun q => q.2 = b).card) ∈
      blockExponents c := fun t ht => mem_blockExponents.2 fun b => by
    refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q hq q' hq' h => ?_
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq
      have := ht hq.1
      simp only [colourPairs, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [← hq.2, this.1, this.2]
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq hq'
      exact Prod.ext h (hq.2.trans hq'.2.symm)
  have hmon : ∀ t : Finset (Fin n × Fin n), (∏ q ∈ t, (X q.2 : MvPolynomial (Fin n) k)) =
      monomialOf fun b => (t.filter fun q => q.2 = b).card := fun t => by
    unfold monomialOf
    rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Finset.prod_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2], Finset.prod_const]
  let P : BlockRing k c → Prop := fun z => ∃ u : (Fin n → ℕ) → MvPolynomial (Fin n) k,
    z = ∑ e ∈ blockExponents c, u e ⊗ₜ[blockInvariants k c] monomialOf e
  have h0 : P 0 := ⟨0, by simp⟩
  have hadd : ∀ z z', P z → P z' → P (z + z') := by
    rintro z z' ⟨u, rfl⟩ ⟨u', rfl⟩
    exact ⟨u + u', by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
  have hterm : ∀ t ⊆ colourPairs c, ∀ g : MvPolynomial (Fin n) k,
      P (g ⊗ₜ[blockInvariants k c] ∏ q ∈ t, (X q.2 : MvPolynomial (Fin n) k)) := by
    intro t ht g
    refine ⟨fun e => if e = fun b => (t.filter fun q => q.2 = b).card then g else 0, ?_⟩
    rw [Finset.sum_eq_single (fun b => (t.filter fun q => q.2 = b).card)
      (fun e _ hne => by simp [hne]) (fun hne => absurd (hexp t ht) hne)]
    simp only [↓reduceIte, hmon]
  show P (blockDiagonal k c)
  have hsplit : blockDiagonal k c = ∑ t ∈ (colourPairs c).powerset,
      ((∏ q ∈ t, (X q.1 : MvPolynomial (Fin n) k)) *
          ∏ _q ∈ colourPairs c \ t, (-1 : MvPolynomial (Fin n) k))
        ⊗ₜ[blockInvariants k c]
        ∏ q ∈ colourPairs c \ t, (X q.2 : MvPolynomial (Fin n) k) := by
    simp only [blockDiagonal, sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hl : ∀ (t : Finset (Fin n × Fin n)) (f g : Fin n × Fin n → MvPolynomial (Fin n) k),
        ∏ q ∈ t, (f q ⊗ₜ[blockInvariants k c] g q : BlockRing k c) =
          (∏ q ∈ t, f q) ⊗ₜ[blockInvariants k c] ∏ q ∈ t, g q := by
      intro t f g
      induction t using Finset.induction_on with
      | empty => simp [Algebra.TensorProduct.one_def]
      | insert q t hq ih =>
        rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.prod_insert hq, ih,
          Algebra.TensorProduct.tmul_mul_tmul]
    simp only [← TensorProduct.neg_tmul]
    rw [hl, hl, Algebra.TensorProduct.tmul_mul_tmul, Finset.prod_const_one, one_mul]
  rw [hsplit]
  exact Finset.sum_induction _ P hadd h0 fun t _ => hterm _ Finset.sdiff_subset _

/-- Multiplication by a polynomial on the left of the diagonal class is multiplication on the
right. -/
theorem tmul_one_mul_blockDiagonal (c : Fin n → ι) (f : MvPolynomial (Fin n) k) :
    (f ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k) : BlockRing k c) *
        blockDiagonal k c =
      (1 ⊗ₜ[blockInvariants k c] f) * blockDiagonal k c := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have : (C r : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k) =
        1 ⊗ₜ[blockInvariants k c] C r := by
      have h := TensorProduct.smul_tmul (R := blockInvariants k c)
        (algebraMap k (blockInvariants k c) r) (1 : MvPolynomial (Fin n) k)
        (1 : MvPolynomial (Fin n) k)
      simpa [Subalgebra.smul_def, MvPolynomial.algebraMap_eq, Algebra.smul_def] using h
    rw [this]
  | add p q hp hq => rw [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, add_mul, hp, hq]
  | mul_X p x hp =>
    have hx := sub_mul_blockDiagonal (k := k) c x
    rw [sub_mul, sub_eq_zero] at hx
    rw [show (p * X x) ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k) =
        (p ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * (X x ⊗ₜ 1) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
      show (1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] (p * X x) =
        (1 ⊗ₜ[blockInvariants k c] X x) * ((1 : MvPolynomial (Fin n) k) ⊗ₜ p) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm p], mul_assoc, hx, mul_left_comm,
      hp, ← mul_assoc]

variable [IsDomain k]

/-- **Spanning.** For colours that are intervals every polynomial is a combination of the
monomials of the basis with symmetric coefficients. -/
theorem exists_eq_sum_blockExponents {c : Fin n → ι} (hc : HasIntervalFibres c)
    (f : MvPolynomial (Fin n) k) :
    ∃ a : (Fin n → ℕ) → MvPolynomial (Fin n) k,
      (∀ e ∈ blockExponents c, a e ∈ blockInvariants k c) ∧
        f = ∑ e ∈ blockExponents c, a e * monomialOf e := by
  classical
  obtain ⟨u, hu⟩ := exists_blockDiagonal_eq_sum (k := k) c
  obtain ⟨w, hw, -, hw1⟩ := exists_foldr_blockDemazure_blockDiagonal (k := k) hc
  obtain ⟨D, hD⟩ : ∃ D : MvPolynomial (Fin n) k →ₗ[blockInvariants k c] MvPolynomial (Fin n) k,
      ∀ t : BlockRing k c, TensorProduct.map D LinearMap.id t =
        w.foldr (fun i t => blockDemazure k c i t) t := by
    clear hw1
    induction w with
    | nil => exact ⟨LinearMap.id, fun t => by simp⟩
    | cons i w ih =>
      obtain ⟨D, hD⟩ := ih fun j hj => hw j (List.mem_cons_of_mem i hj)
      refine ⟨demazureOver (blockInvariants k c) (lo_ne_hi n i)
        (fun _ hs => hs _ _ (hw i List.mem_cons_self)) ∘ₗ D, fun t => ?_⟩
      rw [List.foldr_cons, ← hD, blockDemazure, dif_pos (hw i List.mem_cons_self),
        LinearMap.restrictScalars_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
        ← TensorProduct.map_comp, LinearMap.comp_id]
  obtain ⟨T, hT⟩ : ∃ T : BlockRing k c →ₗ[blockInvariants k c] BlockRing k c,
      T = TensorProduct.map D LinearMap.id := ⟨_, rfl⟩
  have hTmul : ∀ p q : MvPolynomial (Fin n) k,
      T (p ⊗ₜ[blockInvariants k c] q) = D p ⊗ₜ[blockInvariants k c] q := fun p q => by
    rw [hT]
    exact TensorProduct.map_tmul _ _ _ _
  have hright : ∀ t : BlockRing k c, T ((1 ⊗ₜ[blockInvariants k c] f) * t) =
      (1 ⊗ₜ[blockInvariants k c] f) * T t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [hTmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        hTmul, one_mul]
    | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  have key : (1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] f =
      ∑ e ∈ blockExponents c, D (f * u e) ⊗ₜ[blockInvariants k c] monomialOf e := by
    have h1 : T ((f ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * blockDiagonal k c) =
        ∑ e ∈ blockExponents c, D (f * u e) ⊗ₜ[blockInvariants k c] monomialOf e := by
      rw [hu, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun e _ => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hTmul]
    have hdelta : T (blockDiagonal k c) =
        (1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k) := by
      rw [hT]
      exact (hD _).trans hw1
    rw [← h1, tmul_one_mul_blockDiagonal, hright, hdelta,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
  refine ⟨fun e => D (f * u e), ?_, ?_⟩
  · -- the coefficients are symmetric
    have heval : ∀ τ : Equiv.Perm (Fin n), (∀ g ∈ blockInvariants k c, rename τ g = g) →
        rename τ f = ∑ e ∈ blockExponents c, D (f * u e) * rename τ (monomialOf e) := by
      intro τ hτ
      let φ : MvPolynomial (Fin n) k →ₐ[blockInvariants k c] MvPolynomial (Fin n) k :=
        { (rename τ).toRingHom with commutes' := fun g => hτ g.1 g.2 }
      have h1 := congrArg (Algebra.TensorProduct.lift (AlgHom.id (blockInvariants k c)
        (MvPolynomial (Fin n) k)) φ fun _ _ => Commute.all _ _) key
      simp only [map_sum, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul] at h1
      exact h1
    intro e he a b hab
    have hzero := eq_zero_of_sum_mul_rename_eq_zero (k := k) c Finset.univ
      (fun e => rename (Equiv.swap a b) (D (f * u e)) - D (f * u e)) (fun τ hτ => ?_) e he
    · exact sub_eq_zero.1 hzero
    have hσ : ∀ g ∈ blockInvariants k c, rename (Equiv.swap a b) g = g := fun g hg => hg a b hab
    have hτ' : ∀ g ∈ blockInvariants k c, rename (τ.trans (Equiv.swap a b)) g = g := fun g hg => by
      rw [Equiv.coe_trans, ← rename_rename, hτ g hg, hσ g hg]
    have h2 : rename (Equiv.swap a b) (rename (τ.trans (Equiv.swap a b)) f) = rename τ f := by
      rw [rename_rename]
      congr 2
      funext x
      simp
    rw [heval τ hτ, heval _ hτ', map_sum] at h2
    simp only [map_mul] at h2
    have hm : ∀ g : MvPolynomial (Fin n) k,
        rename (Equiv.swap a b) (rename (τ.trans (Equiv.swap a b)) g) = rename τ g := fun g => by
      rw [rename_rename]
      congr 2
      funext x
      simp
    simp only [hm] at h2
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h2
  · have h1 := congrArg (Algebra.TensorProduct.lift (AlgHom.id (blockInvariants k c)
      (MvPolynomial (Fin n) k)) (AlgHom.id (blockInvariants k c) (MvPolynomial (Fin n) k))
      fun _ _ => Commute.all _ _) key
    simpa using h1

/-- Symmetric coefficients of the monomials of the basis are determined by the combination. -/
theorem eq_zero_of_sum_mul_monomialOf_eq_zero (c : Fin n → ι)
    (a : (Fin n → ℕ) → MvPolynomial (Fin n) k)
    (ha : ∀ e ∈ blockExponents c, a e ∈ blockInvariants k c)
    (h : ∑ e ∈ blockExponents c, a e * monomialOf e = 0) :
    ∀ e ∈ blockExponents c, a e = 0 :=
  eq_zero_of_sum_mul_rename_eq_zero c Finset.univ a fun τ hτ => by
    have := congrArg (rename τ) h
    rw [map_sum, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun e he => by rw [map_mul, hτ _ (ha e he)]

/-- **The basis of `R` over `R^P`.** -/
def blockBasis {c : Fin n → ι} (hc : HasIntervalFibres c) :
    Module.Basis (blockExponents c) (blockInvariants k c) (MvPolynomial (Fin n) k) :=
  Module.Basis.mk (v := fun e => monomialOf e.1)
    (Fintype.linearIndependent_iff.2 fun g hg e => by
      classical
      have := eq_zero_of_sum_mul_monomialOf_eq_zero c
        (fun e => if h : e ∈ blockExponents c then (g ⟨e, h⟩).1 else 0)
        (fun e he => by rw [dif_pos he]; exact (g ⟨e, he⟩).2)
        (by
          rw [← Finset.sum_coe_sort]
          simpa [Subalgebra.smul_def] using hg) e.1 e.2
      rw [dif_pos e.2] at this
      exact Subtype.ext this)
    (fun f _ => by
      obtain ⟨a, ha, hf⟩ := exists_eq_sum_blockExponents hc f
      rw [hf]
      refine Submodule.sum_mem _ fun e he => ?_
      exact Submodule.smul_mem _ (⟨a e, ha e he⟩ : blockInvariants k c)
        (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩))

/-- The vectors of the basis are the monomials. -/
theorem blockBasis_apply {c : Fin n → ι} (hc : HasIntervalFibres c) (e : blockExponents c) :
    blockBasis (k := k) hc e = monomialOf e.1 :=
  Module.Basis.mk_apply _ _ e

/-- The coordinates of a homogeneous polynomial are homogeneous. -/
theorem blockBasis_repr_mem {c : Fin n → ι} (hc : HasIntervalFibres c) {p : ℤ}
    {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n p) (e : blockExponents c) :
    ((blockBasis hc).repr f e).1 ∈ polyPiece k n (p - 2 * ∑ b, (e.1 b : ℤ)) := by
  classical
  let pr := Internal.proj (polyPiece k n) (isInternal_polyPiece k n)
  let g : blockExponents c → blockInvariants k c := fun e =>
    ⟨pr (p - 2 * ∑ b, (e.1 b : ℤ)) ((blockBasis hc).repr f e).1,
      isGradedSubalgebra_blockInvariants k c _ _ ((blockBasis hc).repr f e).2⟩
  have hsum : f = ∑ e, g e • blockBasis hc e := by
    conv_lhs => rw [← Internal.proj_of_mem _ (isInternal_polyPiece k n) hf,
      ← (blockBasis hc).sum_repr f, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Subalgebra.smul_def, smul_eq_mul, blockBasis_apply, g, pr]
    obtain ⟨F, hF⟩ := Internal.exists_finset_sum_proj (polyPiece k n) (isInternal_polyPiece k n)
      ((blockBasis hc).repr f e).1
    have hm := monomialOf_mem_polyPiece (k := k) e.1
    have hterm : ∀ q : ℤ, Internal.proj (polyPiece k n) (isInternal_polyPiece k n) p
        (Internal.proj (polyPiece k n) (isInternal_polyPiece k n) q
          ((blockBasis hc).repr f e).1 * monomialOf e.1) =
        if q = p - 2 * ∑ b, (e.1 b : ℤ) then
          Internal.proj (polyPiece k n) (isInternal_polyPiece k n) q
            ((blockBasis hc).repr f e).1 * monomialOf e.1 else 0 := by
      intro q
      have hq := mul_mem_polyPiece k n _ _ _ _ (Internal.proj_mem (polyPiece k n)
        (isInternal_polyPiece k n) q ((blockBasis hc).repr f e).1) hm
      split_ifs with h
      · subst h
        rw [sub_add_cancel] at hq
        exact Internal.proj_of_mem _ _ hq
      · exact Internal.proj_of_mem_ne _ _ (by omega) hq
    conv_lhs => rw [hF, Finset.sum_mul, map_sum, Finset.sum_congr rfl fun q _ => hterm q,
      Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have : Internal.proj (polyPiece k n) (isInternal_polyPiece k n)
          (p - 2 * ∑ b, (e.1 b : ℤ)) ((blockBasis hc).repr f e).1 = 0 := by
        conv_lhs => rw [hF, map_sum]
        refine Finset.sum_eq_zero fun q hq => Internal.proj_of_mem_ne _ _
          (fun h => hmem (by rw [h]; exact hq))
          (Internal.proj_mem _ _ _ _)
      rw [this, zero_mul]
  have hcoord : (blockBasis hc).repr f e = g e := by
    conv_lhs => rw [hsum, Module.Basis.repr_sum_self]
  rw [hcoord]
  exact Internal.proj_mem _ _ _ _

end Spanning

end Soergel
