import Canon.Lemmas.Soergel.BlockBimodule.FreeBasis
import Canon.Lemmas.Soergel.RightBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Splitting off the variables of a block one by one

For a colouring `c` of the variables and a number `N`, the colouring `Soergel.splitFrom c N` keeps
the colours of the variables before `N` and gives each of the others a colour of its own.  The
basis of `R` over the symmetric polynomials of one step of this chain is the product of the basis
for the step before with the powers of the variable `N`, so the polynomials symmetric for the step
before are the polynomials in this variable over those of the step
(`Soergel.exists_eq_sum_pow_of_mem_splitFrom`).  The bimodule `R ⊗_{R^P} R` has the monomials of
the basis as a basis on the right (`Soergel.hasRightBasis_blockBimodule`).
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type*}

section Count

/-- The colouring that keeps the colours of the variables before `N` and gives every other
variable a colour of its own. -/
def splitFrom (c : Fin n → ι) (N : ℕ) : Fin n → ι ⊕ Fin n :=
  fun a => if (a : ℕ) < N then Sum.inl (c a) else Sum.inr a

/-- Two variables have one colour after splitting when they are equal, or both come before `N` and
have one colour. -/
theorem splitFrom_eq_iff {c : Fin n → ι} {N : ℕ} {a b : Fin n} :
    splitFrom c N a = splitFrom c N b ↔
      a = b ∨ ((a : ℕ) < N ∧ (b : ℕ) < N ∧ c a = c b) := by
  unfold splitFrom
  constructor
  · intro h
    split_ifs at h with ha hb hb
    · exact Or.inr ⟨ha, hb, Sum.inl_injective h⟩
    · exact Or.inl (Sum.inr_injective h)
  · rintro (rfl | ⟨ha, hb, h⟩)
    · rfl
    · rw [if_pos ha, if_pos hb, h]

/-- The earlier variables of one colour after splitting off the variables from `N` on. -/
theorem earlierCount_splitFrom (c : Fin n → ι) (N : ℕ) (a : Fin n) :
    earlierCount (splitFrom c N) a = if (a : ℕ) < N then earlierCount c a else 0 := by
  classical
  unfold earlierCount
  split_ifs with ha
  · congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitFrom_eq_iff]
    constructor
    · rintro ⟨hb, rfl | ⟨-, -, h⟩⟩
      · exact absurd hb (lt_irrefl b)
      · exact ⟨hb, h⟩
    · exact fun ⟨hb, h⟩ => ⟨hb, Or.inr ⟨lt_trans hb ha, ha, h⟩⟩
  · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun b hb => ?_)
    simp only [Finset.mem_filter] at hb
    obtain ⟨-, hb, h⟩ := hb
    rcases splitFrom_eq_iff.1 h with rfl | ⟨-, h', -⟩
    · exact lt_irrefl b hb
    · exact ha h'

/-- An exponent for the colouring split from `N + 1` on, as an exponent of the variable `N` and
one for the colouring split from `N` on. -/
theorem mem_blockExponents_splitFrom_succ {c : Fin n → ι} {v : Fin n} {e : Fin n → ℕ} :
    e ∈ blockExponents (splitFrom c (v + 1)) ↔
      e v ≤ earlierCount c v ∧ Function.update e v 0 ∈ blockExponents (splitFrom c v) := by
  simp only [mem_blockExponents, earlierCount_splitFrom]
  constructor
  · intro h
    refine ⟨by simpa using h v, fun a => ?_⟩
    rcases eq_or_ne a v with rfl | ha
    · simp
    · rw [Function.update_of_ne ha]
      have hav : (a : ℕ) ≠ v := fun hh => ha (Fin.ext hh)
      have := h a
      split_ifs at this ⊢ <;> omega
  · rintro ⟨hv, h⟩ a
    rcases eq_or_ne a v with rfl | ha
    · simpa using hv
    · have hav : (a : ℕ) ≠ v := fun hh => ha (Fin.ext hh)
      have := h a
      rw [Function.update_of_ne ha] at this
      split_ifs at this ⊢ <;> omega

/-- The exponents for the colouring split from `N` on vanish at the variable `N`. -/
theorem apply_eq_zero_of_mem_blockExponents_splitFrom {c : Fin n → ι} {v : Fin n} {e : Fin n → ℕ}
    (he : e ∈ blockExponents (splitFrom c v)) : e v = 0 := by
  have := mem_blockExponents.1 he v
  rw [earlierCount_splitFrom, if_neg (lt_irrefl _)] at this
  omega

/-- Sums over the exponents for the colouring split from `N + 1` on. -/
theorem sum_blockExponents_splitFrom_succ {A : Type*} [AddCommMonoid A] (c : Fin n → ι) (v : Fin n)
    (f : (Fin n → ℕ) → A) :
    ∑ e ∈ blockExponents (splitFrom c (v + 1)), f e =
      ∑ g ∈ blockExponents (splitFrom c v), ∑ j ∈ Finset.range (earlierCount c v + 1),
        f (Function.update g v j) := by
  classical
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun gj _ => Function.update gj.1 v gj.2)
    (fun e _ => (Function.update e v 0, e v)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨g, j⟩ h
    obtain ⟨hg, hj⟩ := Finset.mem_product.1 h
    refine mem_blockExponents_splitFrom_succ.2 ⟨?_, ?_⟩
    · rw [Function.update_self]
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    · rw [Function.update_idem, show Function.update g v 0 = g from
        Function.update_eq_self_iff.2 (apply_eq_zero_of_mem_blockExponents_splitFrom hg).symm]
      exact hg
  · intro e he
    obtain ⟨h1, h2⟩ := mem_blockExponents_splitFrom_succ.1 he
    exact Finset.mem_product.2 ⟨h2, Finset.mem_range.2 (Nat.lt_succ_of_le h1)⟩
  · rintro ⟨g, j⟩ h
    obtain ⟨hg, -⟩ := Finset.mem_product.1 h
    refine Prod.ext ?_ (Function.update_self ..)
    change Function.update (Function.update g v j) v 0 = g
    rw [Function.update_idem]
    exact Function.update_eq_self_iff.2 (apply_eq_zero_of_mem_blockExponents_splitFrom hg).symm
  · intro e _
    simp

/-- The number of exponents grows by the factor of the new variable. -/
theorem card_blockExponents_splitFrom_succ (c : Fin n → ι) (v : Fin n) :
    (blockExponents (splitFrom c (v + 1))).card =
      (earlierCount c v + 1) * (blockExponents (splitFrom c v)).card := by
  rw [Finset.card_eq_sum_ones, sum_blockExponents_splitFrom_succ, Finset.card_eq_sum_ones,
    Finset.mul_sum]
  simp

/-- The monomial of an exponent with one entry changed from zero. -/
theorem monomialOf_update {v : Fin n} {g : Fin n → ℕ} (hg : g v = 0) (j : ℕ) :
    (monomialOf (Function.update g v j) : MvPolynomial (Fin n) k) = X v ^ j * monomialOf g := by
  classical
  rw [← monomialOf_single, ← monomialOf_add]
  congr 1
  funext a
  rcases eq_or_ne a v with rfl | ha
  · simp [hg]
  · simp [ha]

/-- The colours stay intervals when the variables from `N` on are split off. -/
theorem HasIntervalFibres.splitFrom {c : Fin n → ι} (hc : HasIntervalFibres c) (N : ℕ) :
    HasIntervalFibres (splitFrom c N) := fun a b e hab hbe h => by
  rcases splitFrom_eq_iff.1 h with rfl | ⟨ha, he, h⟩
  · rw [le_antisymm hbe hab]
  · refine splitFrom_eq_iff.2 (Or.inr ⟨lt_of_le_of_lt ?_ he, ha, hc a b e hab hbe h⟩)
    exact hbe

end Count

/-- The symmetric polynomials of a colouring are symmetric for one with finer colours. -/
theorem blockInvariants_mono {κ : Type*} {c : Fin n → ι} {c' : Fin n → κ}
    (h : ∀ a b, c' a = c' b → c a = c b) : blockInvariants k c ≤ blockInvariants k c' :=
  fun _ hf a b hab => hf a b (h a b hab)

/-- Splitting off fewer variables gives fewer symmetric polynomials. -/
theorem blockInvariants_splitFrom_succ_le (c : Fin n → ι) (N : ℕ) :
    blockInvariants k (splitFrom c (N + 1)) ≤ blockInvariants k (splitFrom c N) :=
  blockInvariants_mono fun a b h => by
    rcases splitFrom_eq_iff.1 h with h | ⟨ha, hb, h⟩
    · exact splitFrom_eq_iff.2 (Or.inl h)
    · exact splitFrom_eq_iff.2 (Or.inr ⟨by omega, by omega, h⟩)

/-- A variable that is split off is symmetric. -/
theorem X_mem_blockInvariants_splitFrom (c : Fin n → ι) (v : Fin n) :
    (X v : MvPolynomial (Fin n) k) ∈ blockInvariants k (splitFrom c v) := by
  intro a b hab
  rcases splitFrom_eq_iff.1 hab with rfl | ⟨ha, hb, -⟩
  · simp
  · rw [rename_X, Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega)
      fun h => by subst h; omega]

section Basis

variable [IsDomain k]

/-- The bimodule of a colouring has the monomials of the box as a basis on the right. -/
theorem hasRightBasis_blockBimodule {c : Fin n → ι} (hc : HasIntervalFibres c) :
    BimoduleComplex.HasRightBasis (blockBimodule k c) (blockExponents c) := by
  let E := TensorProduct.equivFinsuppOfBasisLeft (blockBasis (k := k) hc)
    (N := MvPolynomial (Fin n) k)
  let e : BlockRing k c ≃ₗ[k] (blockExponents c → MvPolynomial (Fin n) k) :=
    (E.restrictScalars k).trans
      (Finsupp.linearEquivFunOnFinite k (MvPolynomial (Fin n) k) (blockExponents c))
  have he : ∀ (p : Fin n) (t : BlockRing k c) (j : blockExponents c),
      e (((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] X p) * t) j = X p * e t j := by
    intro p t j
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp [e, E]
    | add x y hx hy =>
      rw [mul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, mul_add]
  exact ⟨e, he⟩

/-- A polynomial that is symmetric for the colouring split from `v` on is a polynomial in `v`
over those symmetric for the colouring split from the next variable on. -/
theorem exists_eq_sum_pow_of_mem_splitFrom {c : Fin n → ι} (hc : HasIntervalFibres c) (v : Fin n)
    {f : MvPolynomial (Fin n) k} (hf : f ∈ blockInvariants k (splitFrom c v)) :
    ∃ s : ℕ → MvPolynomial (Fin n) k, (∀ j, s j ∈ blockInvariants k (splitFrom c (v + 1))) ∧
      f = ∑ j ∈ Finset.range (earlierCount c v + 1), s j * X v ^ j := by
  classical
  obtain ⟨σ, hσm, hσ⟩ := exists_eq_sum_blockExponents (hc.splitFrom ((v : ℕ) + 1)) f
  let s : (Fin n → ℕ) → MvPolynomial (Fin n) k := fun g =>
    ∑ j ∈ Finset.range (earlierCount c v + 1),
      σ (Function.update g v j) * X v ^ j
  have hz : (fun _ => 0 : Fin n → ℕ) ∈ blockExponents (splitFrom c v) :=
    mem_blockExponents.2 fun _ => Nat.zero_le _
  refine ⟨fun j => if j ≤ earlierCount c v then σ (Function.update (fun _ => 0) v j) else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · refine hσm _ (mem_blockExponents_splitFrom_succ.2 ⟨by simpa using hj, ?_⟩)
      simpa using hz
    · exact zero_mem _
  let t : (Fin n → ℕ) → MvPolynomial (Fin n) k := fun g =>
    s g - if g = fun _ => 0 then f else 0
  have hsum : ∑ g ∈ blockExponents (splitFrom c v), t g * monomialOf g = 0 := by
    have h1 : ∑ g ∈ blockExponents (splitFrom c v), s g * monomialOf g = f := by
      rw [hσ, sum_blockExponents_splitFrom_succ]
      refine Finset.sum_congr rfl fun g hg => ?_
      simp only [s, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [monomialOf_update (apply_eq_zero_of_mem_blockExponents_splitFrom hg), mul_assoc]
    simp only [t, sub_mul, Finset.sum_sub_distrib, h1, ite_mul, zero_mul, Finset.sum_ite_eq',
      if_pos hz]
    simp [monomialOf]
  have hmem : ∀ g ∈ blockExponents (splitFrom c v), t g ∈ blockInvariants k (splitFrom c v) :=
      fun g hg => by
    refine sub_mem (Subalgebra.sum_mem _ fun j _ => mul_mem
      (blockInvariants_splitFrom_succ_le c _ (hσm _ ?_))
      (pow_mem (X_mem_blockInvariants_splitFrom c v) j)) ?_
    · refine mem_blockExponents_splitFrom_succ.2 ⟨?_, ?_⟩
      · rw [Function.update_self]
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (by assumption))
      · rw [Function.update_idem, show Function.update g v 0 = g from
          Function.update_eq_self_iff.2 (apply_eq_zero_of_mem_blockExponents_splitFrom hg).symm]
        exact hg
    split_ifs
    · exact hf
    · exact zero_mem _
  have := eq_zero_of_sum_mul_monomialOf_eq_zero _ t hmem hsum _ hz
  simp only [t, if_pos, sub_eq_zero] at this
  refine this.symm.trans (Finset.sum_congr rfl fun j hj => ?_)
  dsimp only
  rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

end Basis

end Soergel
