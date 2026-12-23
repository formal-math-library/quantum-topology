import Canon.Algebra.Lie.UniversalEnveloping.Filtration
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.PowerFamily
import Canon.Published5.PBWMonomial

/-!
# Normally ordered monomials and ordered monomials in the enveloping algebra of `gl`

The monomial `GarsideBaxter.FiniteGeneration.glMonomial` of the elementary matrices acts on `1` by
a monomial in the coordinates: it is their normally ordered product, in which no letter is
differentiated by another.  `Published5.pbwMonomial` multiplies the same letters in the order of
their indices.

## Main statements

* `Published5.ι_mul_glMonomial`: the product of a letter and a normally ordered monomial, by the
  contractions of a column with the rows.
* `Published5.glMonomial_sub_pbwMonomial_mem`: the two monomials agree up to terms of lower degree.
* `Published5.pbwMonomial_eq_glMonomial`: they are equal if no column meets a later row.
* `Published5.glMonomial_single_two`: in general they are not.
-/

universe u

open MvPolynomial UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published5

open GarsideBaxter.FiniteGeneration

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m]

/-- The standard filtration increases. -/
theorem standardFiltration_mono {d e : ℕ} (h : d ≤ e) :
    standardFiltration k (Matrix m m k) d ≤ standardFiltration k (Matrix m m k) e :=
  pow_le_pow_right' (le_sup_left : (1 : Submodule k (UniversalEnvelopingAlgebra k (Matrix m m k))) ≤
    1 ⊔ LinearMap.range (ι k (L := Matrix m m k)).toLinearMap) h

/-- A word lies in the step of its length. -/
theorem matrixWord_mem_standardFiltration (l : List (m × m)) :
    matrixWord l ∈ standardFiltration k (Matrix m m k) l.length := by
  induction l with
  | nil => simp [matrixWord, standardFiltration]
  | cons v l ih =>
    have hw : matrixWord (k := k) (v :: l) = ι k (Matrix.stdBasis k m m v) * matrixWord l := by
      simp [matrixWord]
    rw [hw, standardFiltration, List.length_cons, pow_succ']
    exact Submodule.mul_mem_mul (Submodule.mem_sup_right ⟨_, rfl⟩) ih

/-- A word with the letters of an exponent acts on `1` by its monomial, up to lower degree. -/
theorem glValue_matrixWord_sub_monomial_mem {l : List (m × m)} {a : m × m →₀ ℕ}
    (hl : (l : Multiset (m × m)) = Finsupp.toMultiset a) :
    glValue k m (matrixWord l) - monomial a 1 ∈ degreeBelow k (m × m) a.degree := by
  have h := (glValue_matrixWord_sub_mem (k := k) l).1
  have hlen : l.length = a.degree := by
    rw [← Multiset.coe_card, hl, Finsupp.card_toMultiset]
    rfl
  have hprod : ((l.map X).prod : MvPolynomial (m × m) k) = monomial a 1 := by
    rw [monomial_eq_prod_toList, Multiset.prod_map_toList, ← hl, Multiset.map_coe,
      Multiset.prod_coe]
  rwa [hlen, hprod] at h

/-- The elements of a step of the standard filtration act on `1` by polynomials of bounded
degree. -/
theorem glValue_mem_degreeBelow {d : ℕ} {u : UniversalEnvelopingAlgebra k (Matrix m m k)}
    (hu : u ∈ standardFiltration k (Matrix m m k) d) :
    glValue k m u ∈ degreeBelow k (m × m) (d + 1) := by
  suffices h : standardFiltration k (Matrix m m k) d ≤
      (degreeBelow k (m × m) (d + 1)).comap (glValue k m) from h hu
  clear hu u
  have hone : ∀ x ∈ (1 : Submodule k (UniversalEnvelopingAlgebra k (Matrix m m k))),
      glValue k m x ∈ degreeBelow k (m × m) 1 := fun x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, glValue_one]
    exact Submodule.smul_mem _ _ (monomial_mem_degreeBelow (a := 0) (by simp) (1 : k))
  induction d with
  | zero =>
    rw [standardFiltration, pow_zero]
    exact hone
  | succ d ih =>
    rw [standardFiltration, pow_succ, Submodule.mul_le]
    intro a ha b hb
    have hb' : glValue k m b ∈ degreeBelow k (m × m) (1 + 1) := by
      obtain ⟨x, hx, _, ⟨Y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
      rw [map_add]
      refine add_mem (degreeBelow_mono (Nat.le_succ _) (hone x hx)) ?_
      exact (glValue_ι Y).symm ▸ entryForm_mem_degreeBelow Y
    have h := add_mem (degreeBelow_mono (Nat.le_succ _) (glValue_mul_sub_mem (ih ha) hb'))
      (mul_mem_degreeBelow (d := d) (e := 1 + 1) (ih ha) hb')
    rwa [sub_add_cancel] at h

/-- The step `d` of the standard filtration consists of the elements that act on `1` by a
polynomial of degree at most `d`. -/
theorem mem_standardFiltration_iff {d : ℕ} {u : UniversalEnvelopingAlgebra k (Matrix m m k)} :
    u ∈ standardFiltration k (Matrix m m k) d ↔
      glValue k m u ∈ degreeBelow k (m × m) (d + 1) := by
  classical
  refine ⟨glValue_mem_degreeBelow, fun hu => ?_⟩
  induction d generalizing u with
  | zero =>
    have h : glValue k m u = glValue k m (coeff 0 (glValue k m u) • 1) := by
      rw [map_smul, glValue_one]
      ext a
      rw [coeff_smul, coeff_one]
      split_ifs with ha
      · rw [← ha, smul_eq_mul, mul_one]
      · rw [smul_zero]
        by_contra hne
        have hlt : a.degree < 0 + 1 := hu (mem_support_iff.2 hne)
        exact ha ((Finsupp.degree_eq_zero_iff a).1 (by omega)).symm
    rw [glValue_bijective.1 h, standardFiltration, pow_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_one.2 ⟨1, map_one _⟩)
  | succ d ih =>
    set f := glValue k m u with hf
    set t : UniversalEnvelopingAlgebra k (Matrix m m k) :=
      ∑ a ∈ f.support, coeff a f • matrixWord (Finsupp.toMultiset a).toList with ht
    have htd : t ∈ standardFiltration k (Matrix m m k) (d + 1) := sum_mem fun a ha =>
      Submodule.smul_mem _ _ (standardFiltration_mono (by
        rw [Multiset.length_toList, Finsupp.card_toMultiset]
        exact Nat.le_of_lt_succ (hu ha)) (matrixWord_mem_standardFiltration _))
    rw [← sub_add_cancel u t]
    refine add_mem (standardFiltration_mono (Nat.le_succ d) (ih ?_)) htd
    rw [map_sub, ← hf, ht, map_sum]
    nth_rw 1 [f.as_sum]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun a ha => ?_
    rw [map_smul, ← mul_one (coeff a f), ← smul_eq_mul, ← smul_monomial, smul_eq_mul, mul_one,
      ← smul_sub, ← neg_sub, smul_neg]
    exact neg_mem (Submodule.smul_mem _ _ (degreeBelow_mono (Nat.le_of_lt_succ (hu ha))
      (glValue_matrixWord_sub_monomial_mem (Multiset.coe_toList _))))

/-- The value of a normally ordered monomial. -/
theorem glValue_glMonomial (a : m × m →₀ ℕ) : glValue k m (glMonomial k m a) = monomial a 1 :=
  (glValueEquiv k m).apply_symm_apply _

/-- The derivation of an elementary matrix on a variable. -/
theorem entryDerivation_single_X (v w : m × m) :
    entryDerivation (Matrix.single v.1 v.2 (1 : k)) (X w) =
      if v.2 = w.1 then X (v.1, w.2) else 0 := by
  rw [entryDerivation_X, Finset.sum_eq_single v.1]
  · rw [Matrix.single_apply]
    by_cases h : v.2 = w.1 <;> simp [h]
  · intro i _ hi
    rw [Matrix.single_apply, if_neg fun h => hi h.1.symm, zero_smul]
  · simp

/-- The product of an elementary matrix and a normally ordered monomial: the contractions of the
column of the matrix with the rows of the monomial are added to the normally ordered product. -/
theorem ι_mul_glMonomial (v : m × m) (a : m × m →₀ ℕ) :
    ι k (Matrix.single v.1 v.2 (1 : k)) * glMonomial k m a =
      glMonomial k m (a + Finsupp.single v 1) + ∑ b, a (v.2, b) •
        glMonomial k m (a - Finsupp.single (v.2, b) 1 + Finsupp.single (v.1, b) 1) := by
  refine glValue_bijective.1 ?_
  rw [← Matrix.stdBasis_eq_single, glValue_stdBasis_mul, Matrix.stdBasis_eq_single, map_add,
    map_sum, glValue_glMonomial, glValue_glMonomial, add_comm]
  congr 1
  · rw [X, monomial_mul, mul_one, add_comm]
  · have h : ∀ w : m × m, (∑ i, Matrix.single v.1 v.2 (1 : k) i w.1 • X (i, w.2) :
        MvPolynomial (m × m) k) = if v.2 = w.1 then X (v.1, w.2) else 0 := fun w =>
      (entryDerivation_X _ w).symm.trans (entryDerivation_single_X v w)
    rw [entryDerivation, mkDerivation_monomial, one_smul, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.sum_eq_single v.2]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [h, if_pos rfl, map_nsmul, glValue_glMonomial, smul_eq_mul, X, monomial_mul, mul_one,
        ← nsmul_one, map_nsmul]
    · intro i _ hi
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [h, if_neg (Ne.symm hi), smul_zero]
    · simp

/-- The empty normally ordered monomial. -/
theorem glMonomial_zero : glMonomial k m 0 = 1 :=
  glValue_bijective.1 (by rw [glValue_glMonomial, glValue_one]; rfl)

/-- A normally ordered monomial of degree one is an elementary matrix. -/
theorem glMonomial_single (v : m × m) :
    glMonomial k m (Finsupp.single v 1) = ι k (Matrix.single v.1 v.2 (1 : k)) := by
  have h := ι_mul_glMonomial (k := k) v 0
  simpa [glMonomial_zero] using h.symm

/-- The normally ordered monomial is the product of its letters in any order, up to lower terms. -/
theorem glMonomial_sub_matrixWord_mem {l : List (m × m)} {a : m × m →₀ ℕ}
    (hl : (l : Multiset (m × m)) = Finsupp.toMultiset a) :
    glMonomial k m a - matrixWord l ∈ standardFiltration k (Matrix m m k) (a.degree - 1) := by
  rcases Nat.eq_zero_or_pos a.degree with ha | ha
  · obtain rfl := (Finsupp.degree_eq_zero_iff a).1 ha
    obtain rfl : l = [] := by simpa using hl
    simp [glMonomial_zero, matrixWord]
  · rw [mem_standardFiltration_iff, Nat.sub_add_cancel ha, map_sub, glValue_glMonomial, ← neg_sub]
    exact neg_mem (glValue_matrixWord_sub_monomial_mem hl)

/-- The normally ordered monomial is the product of its letters in an order in which no column
meets a later row. -/
theorem matrixWord_eq_glMonomial {l : List (m × m)} (hl : l.Pairwise fun v w => v.2 ≠ w.1) :
    matrixWord l = glMonomial k m (Multiset.toFinsupp l) := by
  induction l with
  | nil => simp [matrixWord, glMonomial_zero]
  | cons v l ih =>
    rw [List.pairwise_cons] at hl
    have hw : matrixWord (k := k) (v :: l) =
        ι k (Matrix.single v.1 v.2 (1 : k)) * matrixWord l := by
      rw [← Matrix.stdBasis_eq_single]
      simp [matrixWord]
    rw [hw, ih hl.2, ι_mul_glMonomial, Finset.sum_eq_zero, add_zero, ← Multiset.cons_coe,
      ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, add_comm]
    intro b _
    rw [Multiset.toFinsupp_apply, Multiset.count_eq_zero.2, zero_smul]
    exact fun hb => hl.1 _ hb rfl

section Ordered

variable {σ : Type} [LinearOrder σ] (e : σ → m × m)

/-- An ordered monomial in elementary matrices is the product of its letters. -/
theorem pbwMonomial_eq_matrixWord (a : σ →₀ ℕ) :
    pbwMonomial k (fun i => Matrix.single (e i).1 (e i).2 (1 : k)) a =
      matrixWord (a.support.sort.flatMap fun i => List.replicate (a i) (e i)) := by
  rw [pbwMonomial, matrixWord]
  induction a.support.sort with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, Matrix.stdBasis_eq_single]

omit [Fintype m] [DecidableEq m] in
/-- The letters of an ordered monomial, with their multiplicities. -/
theorem coe_flatMap_replicate (a : σ →₀ ℕ) :
    ((a.support.sort.flatMap fun i => List.replicate (a i) (e i) : List (m × m)) :
      Multiset (m × m)) = Finsupp.toMultiset (a.mapDomain e) := by
  rw [← Finsupp.toMultiset_map, Finsupp.toMultiset_apply, Finsupp.sum, ← Multiset.coe_bind,
    Finset.sort_eq]
  simp only [Multiset.coe_replicate, ← Multiset.nsmul_singleton]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  simp only [Multiset.bind, Multiset.join, Finset.sum_eq_multiset_sum, map_nsmul,
    Multiset.coe_mapAddMonoidHom, Multiset.map_singleton]

/-- **The normally ordered monomial and the ordered monomial agree up to lower terms.** -/
theorem glMonomial_sub_pbwMonomial_mem (a : σ →₀ ℕ) :
    glMonomial k m (a.mapDomain e) -
        pbwMonomial k (fun i => Matrix.single (e i).1 (e i).2 (1 : k)) a ∈
      standardFiltration k (Matrix m m k) (a.degree - 1) := by
  have h := glMonomial_sub_matrixWord_mem (k := k) (coe_flatMap_replicate e a)
  rwa [← pbwMonomial_eq_matrixWord, Finsupp.degree_mapDomain] at h

/-- **The two monomials are equal if no column meets a later row.** -/
theorem pbwMonomial_eq_glMonomial {a : σ →₀ ℕ}
    (ha : ∀ i j, i < j → a i ≠ 0 → a j ≠ 0 → (e i).2 ≠ (e j).1)
    (h : ∀ i, 2 ≤ a i → (e i).2 ≠ (e i).1) :
    pbwMonomial k (fun i => Matrix.single (e i).1 (e i).2 (1 : k)) a =
      glMonomial k m (a.mapDomain e) := by
  rw [pbwMonomial_eq_matrixWord, matrixWord_eq_glMonomial, coe_flatMap_replicate,
    Finsupp.toMultiset_toFinsupp]
  refine List.pairwise_flatMap.2 ⟨fun i _ => List.pairwise_replicate.2 ?_, ?_⟩
  · exact (Nat.lt_or_ge 1 (a i)).symm.imp_right (h i)
  · refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij x hx y hy => ?_)
      (Finset.sortedLT_sort a.support).pairwise
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact ha i j hij (Finsupp.mem_support_iff.1 ((Finset.mem_sort _).1 hi))
      (Finsupp.mem_support_iff.1 ((Finset.mem_sort _).1 hj))

end Ordered

/-- **The two monomials differ**: the normally ordered square of a diagonal matrix is
`E ^ 2 - E`. -/
theorem glMonomial_single_two (i : m) : glMonomial k m (Finsupp.single (i, i) 2) =
    ι k (Matrix.single i i (1 : k)) ^ 2 - ι k (Matrix.single i i (1 : k)) := by
  have h := ι_mul_glMonomial (k := k) (i, i) (Finsupp.single (i, i) 1)
  rw [glMonomial_single, ← Finsupp.single_add, Finset.sum_eq_single i] at h
  · rw [sq, h]
    simp [glMonomial_single]
  · intro b _ hb
    rw [Finsupp.single_eq_of_ne (by simpa using hb), zero_smul]
  · simp

end Published5
