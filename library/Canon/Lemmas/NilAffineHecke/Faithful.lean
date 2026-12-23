/-
The basis theorem and the faithfulness of the polynomial representation of the nil affine Hecke
algebra.
-/
import Canon.RingTheory.NilAffineHecke.PolynomialRep
import Canon.Lemmas.Garside.Inversion
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The nil affine Hecke algebra: basis and faithfulness

For the nil affine Hecke algebra `⁰H_{n+1}` (`NilAffineHeckeRing n`) this file proves:

* the defining relations, as equations between the generators;
* the algebra map `ofPoly` from the polynomial ring, and the commutation rule
  `T_j P = s_j(P) T_j + ∂_j(P)`;
* the elements `permElement w = T_w` for permutations `w`, independent of the reduced word, with
  `T_j T_w = T_{s_j w}` or `0` according to the length;
* that every element is a sum `∑_w P_w T_w` (`exists_eq_polyPermSum`);
* that the divided difference operators `∂_w` are linearly independent over the polynomial ring,
  hence that the polynomial representation is faithful (`polynomialRep_injective`) and that the
  `T_w` are a basis over the polynomial ring (`bijective_polyPermSum`);
* that the polynomial representation is the module induced from the module on which the `T_j`
  are zero: an element kills the polynomial `1` exactly when it lies in the left ideal generated
  by the `T_j` (`polynomialRep_apply_one_eq_zero_iff`).
-/

noncomputable section

open MvPolynomial Equiv

namespace NilAffineHeckeRing

variable {n : ℕ}

/-! ### The defining relations -/

/-- The generators `X_i` of the nil affine Hecke algebra commute. -/
theorem X_mul_X (i k : Fin (n + 1)) : (X i * X k : NilAffineHeckeRing n) = X k * X i := by
  rw [X, X, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℤ (Or.inl ⟨i, k, rfl, rfl⟩)

/-- The square of a generator `T_j` of the nil affine Hecke algebra is zero. -/
theorem T_mul_T (j : Fin n) : (T j * T j : NilAffineHeckeRing n) = 0 := by
  rw [T, ← map_mul, ← map_zero (RingQuot.mkAlgHom ℤ (Rel n))]
  exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inl ⟨j, rfl, rfl⟩))

/-- Generators `T_j`, `T_k` of the nil affine Hecke algebra with `j + 1 < k` commute. -/
theorem T_mul_T_of_lt (j k : Fin n) (h : (j : ℕ) + 1 < k) :
    (T j * T k : NilAffineHeckeRing n) = T k * T j := by
  rw [T, T, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inr (Or.inl ⟨j, k, h, rfl, rfl⟩)))

/-- The braid relation between consecutive generators `T_j`, `T_{j+1}` of the nil affine Hecke
algebra. -/
theorem T_braid (j k : Fin n) (h : (k : ℕ) = j + 1) :
    (T j * T k * T j : NilAffineHeckeRing n) = T k * T j * T k := by
  rw [T, T, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℤ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, h, rfl, rfl⟩))))

/-- The generator `T_j` of the nil affine Hecke algebra commutes with `X_k` for `k` other than
`j` and `j + 1`. -/
theorem T_mul_X_of_ne (j : Fin n) (k : Fin (n + 1)) (h₁ : k ≠ j.castSucc) (h₂ : k ≠ j.succ) :
    (T j * X k : NilAffineHeckeRing n) = X k * T j := by
  rw [T, X, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℤ
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, h₁, h₂, rfl, rfl⟩)))))

/-- The relation `T_j X_{j+1} - X_j T_j = 1` of the nil affine Hecke algebra. -/
theorem T_mul_X_succ_sub (j : Fin n) :
    (T j * X j.succ - X j.castSucc * T j : NilAffineHeckeRing n) = 1 := by
  rw [T, X, X, ← map_mul, ← map_mul, ← map_sub, ← map_one (RingQuot.mkAlgHom ℤ (Rel n))]
  exact RingQuot.mkAlgHom_rel ℤ
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, rfl⟩))))))

/-- The relation `T_j X_j - X_{j+1} T_j = -1` of the nil affine Hecke algebra. -/
theorem T_mul_X_castSucc_sub (j : Fin n) :
    (T j * X j.castSucc - X j.succ * T j : NilAffineHeckeRing n) = -1 := by
  rw [T, X, X, ← map_mul, ← map_mul, ← map_sub, ← map_one (RingQuot.mkAlgHom ℤ (Rel n)),
    ← map_neg]
  exact RingQuot.mkAlgHom_rel ℤ
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl, rfl⟩))))))

/-- An induction principle for the nil affine Hecke algebra: a property of its elements which
holds for the integers and the generators and is stable under sums and products holds for all
elements. -/
theorem induction_on {C : NilAffineHeckeRing n → Prop} (h : NilAffineHeckeRing n)
    (int : ∀ a : ℤ, C (algebraMap ℤ _ a)) (hX : ∀ i, C (X i)) (hT : ∀ j, C (T j))
    (add : ∀ a b, C a → C b → C (a + b)) (mul : ∀ a b, C a → C b → C (a * b)) : C h := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (Rel n) h
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa using int r
  | grade1 x =>
    rcases x with i | j
    · exact hX i
    · exact hT j
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-! ### Polynomials in the nil affine Hecke algebra -/

open scoped IsMulCommutative in
/-- The homomorphism from the polynomial ring `ℤ[X₀, …, Xₙ]` to the nil affine Hecke algebra
sending each variable to the generator `X_i`. -/
def ofPoly : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] NilAffineHeckeRing n :=
  haveI := Algebra.isMulCommutative_adjoin ℤ
    (s := Set.range (X : Fin (n + 1) → NilAffineHeckeRing n))
    (by rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩; exact X_mul_X i k)
  (Subalgebra.val (Algebra.adjoin ℤ (Set.range (X : Fin (n + 1) → NilAffineHeckeRing n)))).comp
    (MvPolynomial.aeval fun i => ⟨X i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- The homomorphism `ofPoly` sends the variable `X_i` to the generator `X_i`. -/
@[simp]
theorem ofPoly_X (i : Fin (n + 1)) : (ofPoly (MvPolynomial.X i) : NilAffineHeckeRing n) = X i := by
  simp [ofPoly]

/-- In the polynomial representation a polynomial acts by multiplication. -/
theorem polynomialRep_ofPoly (p : MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (ofPoly p) = LinearMap.mulLeft ℤ p := by
  have h : (polynomialRep n).comp ofPoly = Algebra.lmul ℤ (MvPolynomial (Fin (n + 1)) ℤ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, ofPoly_X, polynomialRep_X]
    rfl
  exact congrArg (fun φ : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _ => φ p) h

/-- The homomorphism from the polynomial ring to the nil affine Hecke algebra is injective. -/
theorem ofPoly_injective : Function.Injective (ofPoly : _ → NilAffineHeckeRing n) := by
  intro p q h
  have h' := congrArg (fun a => polynomialRep n a 1) h
  simpa [polynomialRep_ofPoly] using h'

/-- The commutation of `T_j` with a generator `X_k` in the nil affine Hecke algebra. -/
theorem T_mul_X (j : Fin n) (k : Fin (n + 1)) :
    (T j * X k : NilAffineHeckeRing n) =
      X (swap j.succ j.castSucc k) * T j + ofPoly (demazure j (MvPolynomial.X k)) := by
  have hne : j.succ ≠ j.castSucc := Fin.castSucc_lt_succ.ne'
  rcases eq_or_ne k j.succ with rfl | h₂
  · rw [swap_apply_left, demazure, Soergel.demazure_X_left hne, map_one,
      ← T_mul_X_succ_sub j]
    abel
  rcases eq_or_ne k j.castSucc with rfl | h₁
  · rw [swap_apply_right, demazure, Soergel.demazure_X_right hne, map_neg, map_one,
      ← T_mul_X_castSucc_sub j]
    abel
  · rw [swap_apply_of_ne_of_ne h₂ h₁, demazure, Soergel.demazure_X_of_ne hne h₂ h₁, map_zero,
      add_zero, T_mul_X_of_ne j k h₁ h₂]

/-- The commutation of `T_j` with a polynomial in the nil affine Hecke algebra:
`T_j P = s_j(P) T_j + ∂_j(P)`. -/
theorem T_mul_ofPoly (j : Fin n) (p : MvPolynomial (Fin (n + 1)) ℤ) :
    (T j * ofPoly p : NilAffineHeckeRing n) =
      ofPoly (rename (swap j.succ j.castSucc) p) * T j + ofPoly (demazure j p) := by
  have hne : j.succ ≠ j.castSucc := Fin.castSucc_lt_succ.ne'
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, demazure, Soergel.demazure_of_invariant hne (rename_C _ _), map_zero, add_zero,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (Algebra.commutes a (T j)).symm
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | mul_X p k hp =>
    rw [map_mul, ← mul_assoc, hp, add_mul, ofPoly_X, mul_assoc, T_mul_X, demazure,
      Soergel.demazure_mul hne, map_mul, rename_X, map_add, map_mul, map_mul, map_mul, ofPoly_X,
      ofPoly_X]
    simp only [mul_add, mul_assoc]
    abel

/-! ### The elements `T_w` -/

open Garside.Perm

/-- The product of the generators `T_j` of the nil affine Hecke algebra along a word. -/
def wordElement (u : List (Fin n)) : NilAffineHeckeRing n :=
  (u.map T).prod

/-- The element `T_w` of the nil affine Hecke algebra attached to a permutation `w`: the product
of the generators `T_j` along a reduced word of `w`. -/
def permElement (w : Perm (Fin (n + 1))) : NilAffineHeckeRing n :=
  wordElement (exists_isReduced w).choose

/-- The product of the `T_j` along the empty word is `1`. -/
@[simp]
theorem wordElement_nil : wordElement ([] : List (Fin n)) = 1 := rfl

/-- The product of the `T_j` along a word with a first letter. -/
@[simp]
theorem wordElement_cons (j : Fin n) (u : List (Fin n)) :
    wordElement (j :: u) = T j * wordElement u := by
  simp [wordElement]

/-- The product of the `T_j` along a concatenation of words. -/
@[simp]
theorem wordElement_append (u v : List (Fin n)) :
    wordElement (u ++ v) = wordElement u * wordElement v := by
  simp [wordElement]

/-- The product of the `T_j` along a reduced word depends only on the permutation of the word. -/
theorem wordElement_eq_permElement {u : List (Fin n)} (hu : Garside.Perm.IsReduced u) :
    wordElement u = permElement (wordPerm u) := by
  have hc := (exists_isReduced (wordPerm u)).choose_spec
  exact matsumoto (σ := T) (fun i j h => T_mul_T_of_lt i j (by omega))
    (fun i j h => T_braid i j h.symm) hu hc.2 hc.1.symm

/-- The element `T_w` of the identity permutation is `1`. -/
@[simp]
theorem permElement_one : permElement (1 : Perm (Fin (n + 1))) = 1 := by
  have h := wordElement_eq_permElement (n := n) isReduced_nil
  rw [wordPerm_nil, wordElement_nil] at h
  exact h.symm

/-- If `s_j w` is longer than `w`, then `T_j T_w = T_{s_j w}`. -/
theorem T_mul_permElement_of_lt {j : Fin n} {w : Perm (Fin (n + 1))}
    (h : w⁻¹ j.castSucc < w⁻¹ j.succ) : T j * permElement w = permElement (adjSwap j * w) := by
  have hc := (exists_isReduced w).choose_spec
  have hred : Garside.Perm.IsReduced (j :: (exists_isReduced w).choose) := by
    have h1 := invCount_adjSwap_mul_of_lt h
    have h2 := hc.2
    rw [Garside.Perm.IsReduced, hc.1] at h2
    rw [Garside.Perm.IsReduced, wordPerm_cons, hc.1, h1, h2, List.length_cons]
  have h3 := wordElement_eq_permElement hred
  rw [wordElement_cons, wordPerm_cons, hc.1] at h3
  exact h3

/-- If `s_j w` is shorter than `w`, then `T_j T_w = 0`. -/
theorem T_mul_permElement_of_gt {j : Fin n} {w : Perm (Fin (n + 1))}
    (h : w⁻¹ j.succ < w⁻¹ j.castSucc) : T j * permElement w = 0 := by
  have hc := (exists_isReduced (adjSwap j * w)).choose_spec
  have hred : Garside.Perm.IsReduced (j :: (exists_isReduced (adjSwap j * w)).choose) := by
    have h1 := invCount_adjSwap_mul_of_gt h
    have h2 := hc.2
    rw [Garside.Perm.IsReduced, hc.1] at h2
    rw [Garside.Perm.IsReduced, wordPerm_cons, hc.1, adjSwap_mul_cancel_left, ← h1, h2,
      List.length_cons]
  have h3 := wordElement_eq_permElement hred
  rw [wordElement_cons, wordPerm_cons, hc.1, adjSwap_mul_cancel_left] at h3
  rw [← h3, ← mul_assoc, T_mul_T, zero_mul]

/-- The product `T_j T_w` is `T_{s_j w}` or `0`. -/
theorem T_mul_permElement (j : Fin n) (w : Perm (Fin (n + 1))) :
    T j * permElement w = permElement (adjSwap j * w) ∨ T j * permElement w = 0 := by
  rcases lt_trichotomy (w⁻¹ j.castSucc) (w⁻¹ j.succ) with h | h | h
  · exact Or.inl (T_mul_permElement_of_lt h)
  · simp [Fin.ext_iff] at h
  · exact Or.inr (T_mul_permElement_of_gt h)

/-! ### Spanning -/

/-- The sum `∑_w P_w T_w` in the nil affine Hecke algebra attached to a family of polynomials
indexed by the permutations, as an additive map. -/
def polyPermSum :
    (Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ) →+ NilAffineHeckeRing n where
  toFun b := ∑ w, ofPoly (b w) * permElement w
  map_zero' := by simp
  map_add' b c := by simp [add_mul, Finset.sum_add_distrib]

/-- The value of `polyPermSum` on a family of polynomials. -/
theorem polyPermSum_apply (b : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ) :
    polyPermSum b = ∑ w, ofPoly (b w) * permElement w :=
  rfl

/-- The sum `∑_w P_w T_w` for a family with a single non-zero member. -/
theorem polyPermSum_single (w : Perm (Fin (n + 1))) (p : MvPolynomial (Fin (n + 1)) ℤ) :
    polyPermSum (Pi.single w p) = ofPoly p * permElement w := by
  rw [polyPermSum_apply, Finset.sum_eq_single w]
  · rw [Pi.single_eq_same]
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ w) h

/-- The sums `∑_w P_w T_w` are stable under left multiplication. -/
theorem mul_mem_range_polyPermSum (h : NilAffineHeckeRing n) :
    ∀ s ∈ (polyPermSum (n := n)).range, h * s ∈ (polyPermSum (n := n)).range := by
  induction h using induction_on with
  | int a =>
    intro s hs
    rw [eq_intCast (algebraMap ℤ (NilAffineHeckeRing n)) a, ← zsmul_eq_mul]
    exact AddSubgroup.zsmul_mem _ hs a
  | hX i =>
    rintro _ ⟨b, rfl⟩
    refine ⟨fun w => MvPolynomial.X i * b w, ?_⟩
    rw [polyPermSum_apply, polyPermSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, ofPoly_X, mul_assoc]
  | hT j =>
    rintro _ ⟨b, rfl⟩
    rw [polyPermSum_apply, Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun w _ => ?_
    rw [← mul_assoc, T_mul_ofPoly, add_mul, mul_assoc]
    refine AddSubgroup.add_mem _ ?_ ⟨Pi.single w (demazure j (b w)), polyPermSum_single _ _⟩
    rcases T_mul_permElement j w with h | h
    · rw [h]
      exact ⟨Pi.single (adjSwap j * w) _, polyPermSum_single _ _⟩
    · rw [h, mul_zero]
      exact AddSubgroup.zero_mem _
  | add a b ha hb =>
    intro s hs
    rw [add_mul]
    exact AddSubgroup.add_mem _ (ha s hs) (hb s hs)
  | mul a b ha hb =>
    intro s hs
    rw [mul_assoc]
    exact ha _ (hb s hs)

/-- Every element of the nil affine Hecke algebra is a sum `∑_w P_w T_w` with polynomials `P_w`.
-/
theorem exists_eq_polyPermSum (h : NilAffineHeckeRing n) : ∃ b, polyPermSum b = h := by
  have h1 : (1 : NilAffineHeckeRing n) ∈ (polyPermSum (n := n)).range :=
    ⟨Pi.single 1 1, by rw [polyPermSum_single, map_one, permElement_one, mul_one]⟩
  have h2 := mul_mem_range_polyPermSum h 1 h1
  rwa [mul_one] at h2

/-! ### The divided difference operators of words -/

/-- The composite of the divided difference operators `∂_j` along a word. -/
def wordOp (u : List (Fin n)) : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ) :=
  (u.map demazure).prod

/-- The operator of the empty word is the identity. -/
@[simp]
theorem wordOp_nil : wordOp ([] : List (Fin n)) = 1 := rfl

/-- The operator of a word with a first letter. -/
@[simp]
theorem wordOp_cons (j : Fin n) (u : List (Fin n)) : wordOp (j :: u) = demazure j * wordOp u := by
  simp [wordOp]

/-- The operator of a concatenation of words. -/
@[simp]
theorem wordOp_append (u v : List (Fin n)) : wordOp (u ++ v) = wordOp u * wordOp v := by
  simp [wordOp]

/-- In the polynomial representation the product of the `T_j` along a word acts as the composite
of the divided difference operators. -/
theorem polynomialRep_wordElement (u : List (Fin n)) :
    polynomialRep n (wordElement u) = wordOp u := by
  induction u with
  | nil => simp
  | cons j u ih => rw [wordElement_cons, map_mul, polynomialRep_T, ih, wordOp_cons]

/-- The operator of a non-empty word kills the polynomial `1`. -/
theorem wordOp_apply_one_of_ne_nil {u : List (Fin n)} (hu : u ≠ []) : wordOp u 1 = 0 := by
  obtain ⟨l, j, rfl⟩ := (List.eq_nil_or_concat u).resolve_left hu
  rw [List.concat_eq_append, wordOp_append, wordOp_cons, wordOp_nil, mul_one,
    Module.End.mul_apply, demazure, Soergel.demazure_one Fin.castSucc_lt_succ.ne', map_zero]

/-- The exchange of the variables `X_j`, `X_{j+1}` as a renaming along `adjSwap j`. -/
theorem swap_succ_castSucc (j : Fin n) : swap j.succ j.castSucc = adjSwap j :=
  swap_comm _ _

/-- After multiplication by a non-zero polynomial, the operator of a word is a combination of
permutations of the variables with polynomial coefficients; the permutations which occur are
shorter than the word, apart from the permutation of the word, which occurs when the word is
reduced. -/
theorem exists_mul_wordOp_eq_sum (u : List (Fin n)) :
    ∃ (d : MvPolynomial (Fin (n + 1)) ℤ) (a : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ),
      d ≠ 0 ∧ (∀ f, d * wordOp u f = ∑ v, a v * rename v f) ∧
      (∀ v, a v ≠ 0 → invCount v < u.length ∨ v = wordPerm u) ∧
      (Garside.Perm.IsReduced u → a (wordPerm u) ≠ 0) := by
  induction u with
  | nil =>
    refine ⟨1, Pi.single 1 1, one_ne_zero, fun f => ?_, fun v hv => Or.inr ?_, fun _ => ?_⟩
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro v _ hv
        rw [Pi.single_eq_of_ne hv, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · by_contra hne
      exact hv (Pi.single_eq_of_ne hne _)
    · rw [wordPerm_nil, Pi.single_eq_same]
      exact one_ne_zero
  | cons j u ih =>
    obtain ⟨d, a, hd, hsum, hsupp, hred⟩ := ih
    have hne : j.succ ≠ j.castSucc := Fin.castSucc_lt_succ.ne'
    have hinj : Function.Injective (rename (adjSwap j) :
        MvPolynomial (Fin (n + 1)) ℤ → MvPolynomial (Fin (n + 1)) ℤ) :=
      rename_injective _ (adjSwap j).injective
    have hσσ : ∀ p : MvPolynomial (Fin (n + 1)) ℤ,
        rename (adjSwap j) (rename (adjSwap j) p) = p := fun p => by
      rw [← swap_succ_castSucc, Soergel.rename_swap_rename_swap]
    have hσd : rename (adjSwap j) d ≠ 0 := fun h => hd (hinj (h.trans (map_zero _).symm))
    have hXne : (MvPolynomial.X j.succ - MvPolynomial.X j.castSucc :
        MvPolynomial (Fin (n + 1)) ℤ) ≠ 0 :=
      sub_ne_zero.2 fun h => hne (X_injective h)
    refine ⟨(MvPolynomial.X j.succ - MvPolynomial.X j.castSucc) * (d * rename (adjSwap j) d),
      fun x => rename (adjSwap j) d * a x - d * rename (adjSwap j) (a (adjSwap j * x)),
      mul_ne_zero hXne (mul_ne_zero hd hσd), fun f => ?_, fun x hx => ?_, fun hr => ?_⟩
    · have hinv : rename (swap j.succ j.castSucc) (d * rename (adjSwap j) d) =
          d * rename (adjSwap j) d := by
        rw [swap_succ_castSucc, map_mul, hσσ, mul_comm]
      have h1 : (MvPolynomial.X j.succ - MvPolynomial.X j.castSucc) *
          (d * rename (adjSwap j) d) * wordOp (j :: u) f =
          rename (adjSwap j) d * (d * wordOp u f) -
            d * rename (adjSwap j) (d * wordOp u f) := by
        rw [wordOp_cons, Module.End.mul_apply, mul_assoc, demazure,
          ← Soergel.demazure_invariant_mul hne hinv, Soergel.demazure_spec, swap_succ_castSucc,
          map_mul, map_mul, hσσ, map_mul]
        ring
      rw [h1, hsum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have h2 : ∑ v, d * rename (adjSwap j) (a v * rename v f) =
          ∑ x, d * rename (adjSwap j) (a (adjSwap j * x)) * rename x f := by
        rw [← Equiv.sum_comp (Equiv.mulLeft (adjSwap j))
          (fun v => d * rename (adjSwap j) (a v * rename v f))]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcomp : (adjSwap j : Fin (n + 1) → Fin (n + 1)) ∘
            ((adjSwap j * v : Perm (Fin (n + 1))) : Fin (n + 1) → Fin (n + 1)) = v := by
          funext i
          simp
        simp only [Equiv.coe_mulLeft, map_mul, rename_rename, hcomp, mul_assoc]
      rw [Finset.sum_sub_distrib, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    · have hx' : a x ≠ 0 ∨ a (adjSwap j * x) ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        exact hx (by simp only [hcon.1, hcon.2, map_zero, mul_zero, sub_zero])
      rw [List.length_cons, wordPerm_cons]
      rcases hx' with h | h
      · rcases hsupp x h with h' | rfl
        · exact Or.inl (by omega)
        · exact Or.inl (Nat.lt_succ_of_le (invCount_wordPerm_le u))
      · rcases hsupp _ h with h' | h'
        · have h3 := invCount_adjSwap_mul_le (adjSwap j * x) j
          rw [adjSwap_mul_cancel_left] at h3
          exact Or.inl (by omega)
        · exact Or.inr (by rw [← h', adjSwap_mul_cancel_left])
    · have hlen : invCount (adjSwap j * wordPerm u) = u.length + 1 := by
        have := hr
        rwa [Garside.Perm.IsReduced, wordPerm_cons, List.length_cons] at this
      have ha0 : a (adjSwap j * wordPerm u) = 0 := by
        by_contra hne0
        rcases hsupp _ hne0 with h' | h'
        · omega
        · have := invCount_wordPerm_le u
          rw [← h', hlen] at this
          omega
      simp only [wordPerm_cons, adjSwap_mul_cancel_left, ha0, mul_zero, zero_sub, ne_eq,
        neg_eq_zero]
      exact mul_ne_zero hd fun h => hred hr.of_cons (hinj (h.trans (map_zero _).symm))

/-- The permutations of the variables are linearly independent over the polynomial ring. -/
theorem eq_zero_of_sum_mul_rename_eq_zero
    (b : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ)
    (h : ∀ f : MvPolynomial (Fin (n + 1)) ℤ, ∑ v, b v * rename v f = 0) : b = 0 := by
  let ι : Perm (Fin (n + 1)) →
      (MvPolynomial (Fin (n + 1)) ℤ →* MvPolynomial (Fin (n + 1)) ℤ) :=
    fun v => (rename v : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ)
  have hι : Function.Injective ι := by
    intro v v' hvv
    ext i
    have h1 := DFunLike.congr_fun hvv (MvPolynomial.X i)
    have h2 : (MvPolynomial.X (v i) : MvPolynomial (Fin (n + 1)) ℤ) = MvPolynomial.X (v' i) := by
      simpa [ι] using h1
    exact congrArg Fin.val (X_injective h2)
  have hli := (linearIndependent_monoidHom (MvPolynomial (Fin (n + 1)) ℤ)
    (MvPolynomial (Fin (n + 1)) ℤ)).comp ι hι
  refine funext fun v => Fintype.linearIndependent_iff.1 hli b (funext fun f => ?_) v
  simpa [ι] using h f

/-! ### Faithfulness and the basis theorem -/

/-- A sum `∑_w P_w T_w` which acts as zero in the polynomial representation has all its
coefficients zero. -/
theorem eq_zero_of_polynomialRep_polyPermSum_eq_zero
    (b : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ)
    (h : polynomialRep n (polyPermSum b) = 0) : b = 0 := by
  have hc := fun w : Perm (Fin (n + 1)) => (exists_isReduced w).choose_spec
  choose d a hd hsum hsupp hred using
    fun w : Perm (Fin (n + 1)) => exists_mul_wordOp_eq_sum (exists_isReduced w).choose
  have hsupp' : ∀ w v, a w v ≠ 0 → invCount v < invCount w ∨ v = w := fun w v hv => by
    have h1 := hsupp w v hv
    have h2 := (hc w).2
    rw [Garside.Perm.IsReduced, (hc w).1] at h2
    rwa [(hc w).1, ← h2] at h1
  have hnz : ∀ w, a w w ≠ 0 := fun w => by
    have h1 := hred w (hc w).2
    rwa [(hc w).1] at h1
  let e : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ :=
    fun w => ∏ w' ∈ Finset.univ.erase w, d w'
  have he : ∀ w, e w ≠ 0 := fun w => Finset.prod_ne_zero_iff.2 fun w' _ => hd w'
  have hde : ∀ w, d w * e w = ∏ w', d w' := fun w =>
    Finset.mul_prod_erase Finset.univ d (Finset.mem_univ w)
  have hzero : ∀ v, ∑ w, b w * e w * a w v = 0 := by
    have hz := eq_zero_of_sum_mul_rename_eq_zero (fun v => ∑ w, b w * e w * a w v) fun f => by
      have h1 : ∑ w, b w * wordOp (exists_isReduced w).choose f = 0 := by
        have h2 := congrArg (fun φ : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ) => φ f) h
        simpa [polyPermSum_apply, map_sum, polynomialRep_ofPoly, permElement,
          polynomialRep_wordElement] using h2
      have h3 : ∑ v, (∑ w, b w * e w * a w v) * rename v f =
          (∏ w', d w') * ∑ w, b w * wordOp (exists_isReduced w).choose f := by
        rw [Finset.mul_sum]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← hde w]
        have h4 := hsum w f
        calc ∑ v, b w * e w * a w v * rename v f
            = b w * e w * ∑ v, a w v * rename v f := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => by ring
          _ = d w * e w * (b w * wordOp (exists_isReduced w).choose f) := by
              rw [← h4]
              ring
      rw [h3, h1, mul_zero]
    exact fun v => congrFun hz v
  by_contra hb
  have hne : (Finset.univ.filter fun w => b w ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact hb (funext fun w => by simpa using hemp (Finset.mem_univ w))
  obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image _ invCount hne
  rw [Finset.mem_filter] at hw₀
  have h5 := hzero w₀
  rw [Finset.sum_eq_single w₀] at h5
  · exact mul_ne_zero (mul_ne_zero hw₀.2 (he w₀)) (hnz w₀) h5
  · intro w _ hw
    by_cases hbw : b w = 0
    · rw [hbw, zero_mul, zero_mul]
    · have h6 := hmax w (Finset.mem_filter.2 ⟨Finset.mem_univ w, hbw⟩)
      have h7 : a w w₀ = 0 := by
        by_contra h8
        rcases hsupp' w w₀ h8 with h9 | h9
        · omega
        · exact hw h9.symm
      rw [h7, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Faithfulness** of the polynomial representation of the nil affine Hecke algebra. -/
theorem polynomialRep_injective : Function.Injective (polynomialRep n) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  obtain ⟨b, rfl⟩ := exists_eq_polyPermSum h
  rw [eq_zero_of_polynomialRep_polyPermSum_eq_zero b hh, map_zero]

/-- **Basis theorem** for the nil affine Hecke algebra: every element is a sum `∑_w P_w T_w` for
exactly one family of polynomials `P_w` indexed by the permutations. -/
theorem bijective_polyPermSum : Function.Bijective (polyPermSum (n := n)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, exists_eq_polyPermSum⟩
  exact eq_zero_of_polynomialRep_polyPermSum_eq_zero b (by rw [hb, map_zero])

/-! ### The polynomial representation as an induced module -/

/-- In the polynomial representation, a sum `∑_w P_w T_w` sends the polynomial `1` to the
coefficient of the identity permutation. -/
theorem polynomialRep_polyPermSum_apply_one
    (b : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) ℤ) :
    polynomialRep n (polyPermSum b) 1 = b 1 := by
  have h1 : ∀ w : Perm (Fin (n + 1)), w ≠ 1 → wordOp (exists_isReduced w).choose 1 = 0 :=
    fun w hw => wordOp_apply_one_of_ne_nil fun hnil => hw (by
      have := (exists_isReduced w).choose_spec.1
      rw [hnil, wordPerm_nil] at this
      exact this.symm)
  rw [polyPermSum_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single 1]
  · rw [permElement_one, mul_one, polynomialRep_ofPoly, LinearMap.mulLeft_apply, mul_one]
  · intro w _ hw
    rw [map_mul, Module.End.mul_apply, permElement, polynomialRep_wordElement, h1 w hw, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The elements `T_w` of non-trivial permutations lie in the left ideal generated by the
`T_j`. -/
theorem permElement_mem_span_T {w : Perm (Fin (n + 1))} (hw : w ≠ 1) :
    permElement w ∈ Ideal.span (Set.range (T : Fin n → NilAffineHeckeRing n)) := by
  have hnil : (exists_isReduced w).choose ≠ [] := fun hnil => hw (by
    have := (exists_isReduced w).choose_spec.1
    rw [hnil, wordPerm_nil] at this
    exact this.symm)
  obtain ⟨l, j, hl⟩ := (List.eq_nil_or_concat _).resolve_left hnil
  rw [permElement, hl, List.concat_eq_append, wordElement_append, wordElement_cons,
    wordElement_nil, mul_one]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- The polynomial representation is the module induced from the module of the nil Hecke algebra
on which every `T_j` is zero: an element of the nil affine Hecke algebra sends the polynomial `1`
to zero exactly when it lies in the left ideal generated by the `T_j`. -/
theorem polynomialRep_apply_one_eq_zero_iff (h : NilAffineHeckeRing n) :
    polynomialRep n h 1 = 0 ↔ h ∈ Ideal.span (Set.range (T : Fin n → NilAffineHeckeRing n)) := by
  constructor
  · intro hh
    obtain ⟨b, rfl⟩ := exists_eq_polyPermSum h
    rw [polynomialRep_polyPermSum_apply_one] at hh
    rw [polyPermSum_apply]
    refine Submodule.sum_mem _ fun w _ => ?_
    by_cases hw : w = 1
    · rw [hw, hh, map_zero, zero_mul]
      exact Ideal.zero_mem _
    · exact Ideal.mul_mem_left _ _ (permElement_mem_span_T hw)
  · intro hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [polynomialRep_T, demazure, Soergel.demazure_one Fin.castSucc_lt_succ.ne']
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

end NilAffineHeckeRing
