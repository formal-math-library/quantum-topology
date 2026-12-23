import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Polynomial.Monic

/-!
# Degrees in a module of polynomials

In the module `M[X]` of a module over a field, the submodule of the elements of degree below `d`,
multiplication by a monic polynomial, and maps that extend a linear map `M → M[X]` to an
endomorphism over `k[X]`.
-/

noncomputable section

namespace Canon.ComparisonLattice

open Polynomial PolynomialModule

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

variable (k M) in
/-- The elements of degree below `d`. -/
def degreeLT (d : ℕ) : Submodule k (PolynomialModule k M) where
  carrier := {f | ∀ j, d ≤ j → f.coeff j = 0}
  add_mem' hf hg j hj := by simp [hf j hj, hg j hj]
  zero_mem' j _ := by simp
  smul_mem' c f hf j hj := by
    show (c • f.coeff) j = 0
    simp [hf j hj]

lemma mem_degreeLT {d : ℕ} {f : PolynomialModule k M} :
    f ∈ degreeLT k M d ↔ ∀ j, d ≤ j → f.coeff j = 0 :=
  Iff.rfl

lemma degreeLT_mono {d e : ℕ} (h : d ≤ e) : degreeLT k M d ≤ degreeLT k M e :=
  fun _ hf j hj => hf j (h.trans hj)

/-- Every element has some degree. -/
lemma exists_mem_degreeLT (f : PolynomialModule k M) : ∃ d, f ∈ degreeLT k M d := by
  refine ⟨f.coeff.support.sup id + 1, fun j hj => ?_⟩
  by_contra hne
  have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  simp only [id] at this
  omega

lemma degreeLT_zero {f : PolynomialModule k M} (h : f ∈ degreeLT k M 0) : f = 0 :=
  PolynomialModule.ext (Finsupp.ext fun j => h j (Nat.zero_le j))

lemma single_mem_degreeLT {j d : ℕ} (h : j < d) (m : M) : single k j m ∈ degreeLT k M d :=
  fun i hi => by rw [coeff_single, Finsupp.single_apply, if_neg (by omega)]

/-- A polynomial of degree at most `e` times an element of degree below `d` has degree below
`e + d`. -/
lemma smul_mem_degreeLT {p : k[X]} {e d : ℕ} (hp : p.natDegree ≤ e) {f : PolynomialModule k M}
    (hf : f ∈ degreeLT k M d) : p • f ∈ degreeLT k M (e + d) := by
  intro j hj
  rw [PolynomialModule.smul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : d ≤ x.2
  · rw [hf _ h, smul_zero]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]

/-- The top coefficient of the product with a monic polynomial. -/
lemma coeff_monic_smul {p : k[X]} (hp : p.Monic) {d : ℕ} {f : PolynomialModule k M}
    (hf : f ∈ degreeLT k M (d + 1)) : (p • f).coeff (p.natDegree + d) = f.coeff d := by
  rw [PolynomialModule.smul_apply, Finset.sum_eq_single (p.natDegree, d)]
  · rw [hp.coeff_natDegree, one_smul]
  · rintro ⟨a, b⟩ hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only at hx
    by_cases h : d + 1 ≤ b
    · rw [hf _ h, smul_zero]
    · have : p.natDegree < a := by
        rcases Nat.lt_or_ge p.natDegree a with h' | h'
        · exact h'
        · exact absurd (Prod.ext (by omega) (by omega)) hne
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt this, zero_smul]
  · intro h
    simp [Finset.HasAntidiagonal.mem_antidiagonal] at h

/-- Dividing by a monic polynomial lowers the degree. -/
lemma mem_degreeLT_of_monic_smul {p : k[X]} (hp : p.Monic) {d : ℕ} {f : PolynomialModule k M}
    (hf : p • f ∈ degreeLT k M (p.natDegree + d)) : f ∈ degreeLT k M d := by
  obtain ⟨e, he⟩ := exists_mem_degreeLT f
  induction e with
  | zero => rw [degreeLT_zero he]; exact zero_mem _
  | succ e ih =>
    by_cases h : e < d
    · exact degreeLT_mono h he
    · refine ih fun j hj => ?_
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rw [← coeff_monic_smul hp he]
        exact hf _ (by omega)
      · exact he j hj

/-- A multiple of a monic polynomial of degree below it is zero. -/
lemma eq_zero_of_monic_smul {p : k[X]} (hp : p.Monic) {f : PolynomialModule k M}
    (hf : p • f ∈ degreeLT k M p.natDegree) : f = 0 :=
  degreeLT_zero (mem_degreeLT_of_monic_smul hp hf)

/-- The element with constant coefficient `m`. -/
abbrev const (m : M) : PolynomialModule k M := single k 0 m

lemma X_pow_smul_const (l : ℕ) (m : M) : (X : k[X]) ^ l • const m = single k l m := by
  rw [X_pow_eq_monomial, monomial_smul_single, one_smul, add_zero]

/-- The endomorphism over `k[X]` that extends a linear map of the constants. -/
def extend (b : M →ₗ[k] PolynomialModule k M) :
    PolynomialModule k M →ₗ[k[X]] PolynomialModule k M where
  toFun f := f.coeff.sum fun l m => (X : k[X]) ^ l • b m
  map_add' f g := by
    rw [PolynomialModule.coeff_add]
    exact Finsupp.sum_add_index (fun _ _ => by simp) fun _ _ _ _ => by rw [map_add, smul_add]
  map_smul' r f := by
    induction f using PolynomialModule.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [RingHom.id_apply] at hf hg ⊢
      rw [smul_add, PolynomialModule.coeff_add,
        Finsupp.sum_add_index (fun _ _ => by simp) fun _ _ _ _ => by rw [map_add, smul_add],
        PolynomialModule.coeff_add, hf, hg, ← smul_add,
        Finsupp.sum_add_index (fun _ _ => by simp) fun _ _ _ _ => by rw [map_add, smul_add]]
    | single n m =>
      induction r using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [RingHom.id_apply] at hp hq ⊢
        rw [add_smul, PolynomialModule.coeff_add,
          Finsupp.sum_add_index (fun _ _ => by simp) fun _ _ _ _ => by rw [map_add, smul_add],
          hp, hq, ← add_smul]
      | monomial i r =>
        rw [RingHom.id_apply, monomial_smul_single, coeff_single, coeff_single,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), _root_.map_smul,
          smul_smul, ← Polynomial.C_mul_X_pow_eq_monomial, pow_add, mul_assoc,
          ← IsScalarTower.algebraMap_smul k[X] r (b m), smul_smul, algebraMap_eq]
        congr 1
        ring

@[simp] lemma extend_single (b : M →ₗ[k] PolynomialModule k M) (l : ℕ) (m : M) :
    extend b (single k l m) = (X : k[X]) ^ l • b m := by
  show Finsupp.sum (single k l m).coeff (fun i c => (X : k[X]) ^ i • b c) = _
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

lemma extend_const (b : M →ₗ[k] PolynomialModule k M) (m : M) :
    extend b (const m) = b m := by
  rw [const, extend_single, pow_zero, one_smul]

/-- A map of the constants with top coefficient the identity in degree `d` raises degrees by `d`
and keeps top coefficients. -/
lemma extend_top {b : M →ₗ[k] PolynomialModule k M} {d : ℕ}
    (hb : ∀ m, b m ∈ degreeLT k M (d + 1) ∧ (b m).coeff d = m) {e : ℕ}
    {f : PolynomialModule k M} (hf : f ∈ degreeLT k M (e + 1)) :
    extend b f ∈ degreeLT k M (d + e + 1) ∧ (extend b f).coeff (d + e) = f.coeff e := by
  have key : ∀ l m, l ≤ e → extend b (single k l m) ∈ degreeLT k M (d + e + 1) ∧
      (extend b (single k l m)).coeff (d + e) = if l = e then m else 0 := by
    intro l m hl
    rw [extend_single]
    refine ⟨degreeLT_mono (by omega)
      (smul_mem_degreeLT (natDegree_X_pow_le l) (hb m).1), ?_⟩
    split_ifs with h
    · subst h
      have := coeff_monic_smul (monic_X_pow l) (hb m).1
      rw [natDegree_X_pow, (hb m).2] at this
      rwa [add_comm]
    · exact smul_mem_degreeLT (natDegree_X_pow_le l) (hb m).1 _ (by omega)
  have hsum : f = ∑ l ∈ Finset.range (e + 1), single k l (f.coeff l) := by
    refine PolynomialModule.ext (Finsupp.ext fun j => ?_)
    rw [PolynomialModule.coeff_sum, Finsupp.finsetSum_apply]
    simp only [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact hf j (by omega)
  rw [hsum, map_sum]
  refine ⟨Submodule.sum_mem _ fun l hl => (key l _ (Finset.mem_range_succ_iff.1 hl)).1, ?_⟩
  rw [PolynomialModule.coeff_sum, Finsupp.finsetSum_apply, PolynomialModule.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(key l _ (Finset.mem_range_succ_iff.1 hl)).2, coeff_single, Finsupp.single_apply]

end Canon.ComparisonLattice
