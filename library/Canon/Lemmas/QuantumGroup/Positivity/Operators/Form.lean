/-
The dimensions of the spaces of homogeneous operators between two words.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Closure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The graded dimension of the operators between two words

The operators of degree `N` between two words have a basis of monomial multiples of the products
of crossings, indexed by `monomialIndex`.  So their dimension is the coefficient at `q ^ N` of the
expansion of Lusztig's form on the two monomials.

* `QuantumGroup.PositivityRoute.exists_gradedBasis`: the basis.
* `QuantumGroup.PositivityRoute.finiteDimensional_gradedOperators`: finite dimensionality.
* `QuantumGroup.PositivityRoute.form_word_word`: Lusztig's form counts the operators.
-/

open MvPolynomial
open scoped RatFunc

noncomputable section

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ}

/-- The degree in `q` is affine of slope `2` in the degree of polynomials. -/
theorem operatorDegree_add_int (w w' : Word ν) (a b : ℤ) :
    operatorDegree C ν w w' (a + b) = operatorDegree C ν w w' a + 2 * b := by
  simp only [operatorDegree]; ring

/-- The value of an operator of degree `N` has components of the matching degree only. -/
theorem homogeneousComponent_apply_eq_zero {w w' : Word ν} {N : ℤ} {f : Module.End ℝ (Pol ν)}
    (hf : f ∈ shiftMaps C ν w w' N) {n : ℕ} {p : Pol ν} (hp : p.IsHomogeneous n) {k : ℕ}
    (hk : operatorDegree C ν w w' ((k : ℤ) - n) ≠ N) :
    homogeneousComponent k (f p) = 0 := by
  classical
  refine (iSup₂_le fun l hl => ?_ : _ ≤ LinearMap.ker (homogeneousComponent k)) (hf n p hp)
  intro q hq
  rw [LinearMap.mem_ker, homogeneousComponent_of_mem hq, if_neg]
  rintro rfl
  exact hk hl

omit [Fintype I] [LinearOrder I] in
/-- The components of the value of a multiple of an operator that shifts the degree. -/
theorem homogeneousComponent_smul_apply {F : Module.End ℝ (Pol ν)} {m : ℤ}
    (hF : ShiftsDegree F m) (P : Pol ν) {n : ℕ} {p : Pol ν} (hp : p.IsHomogeneous n) (k : ℕ) :
    homogeneousComponent k (P * F p) =
      if 0 ≤ (k : ℤ) - n - m then homogeneousComponent ((k : ℤ) - n - m).toNat P * F p
      else 0 := by
  classical
  rcases hF n p hp with h | ⟨l, hl, h⟩
  · simp [h]
  conv_lhs => rw [← sum_homogeneousComponent P, Finset.sum_mul, map_sum]
  rw [Finset.sum_congr rfl fun i _ => homogeneousComponent_of_mem
    ((homogeneousComponent_isHomogeneous i P).mul h)]
  split_ifs with hk
  · rw [Finset.sum_eq_single ((k : ℤ) - n - m).toNat, if_pos (by omega)]
    · exact fun i _ hi => if_neg (by omega)
    · intro hi
      rw [homogeneousComponent_eq_zero _ _
        (by simp only [Finset.mem_range] at hi; omega), zero_mul, ite_self]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

/-- The operators of degree `N` have a basis indexed by pairs of a colour preserving permutation
and a monomial of total degree `N`. -/
theorem exists_gradedBasis (hC : ∀ i, C.pairing i i = 2) (w w' : Word ν) (N : ℤ) :
    ∃ b : monomialIndex C Sigma.fst (place w) (place w') N → Module.End ℝ (Pol ν),
      LinearIndependent ℝ b ∧
        Submodule.span ℝ (Set.range b) = gradedOperators C ν w w' N := by
  classical
  obtain ⟨ψ, hψ, hspan, huniq⟩ := exists_operatorBasis C hC w w'
  have := Fintype.ofFinite (monomialIndex C Sigma.fst (place w) (place w') N)
  let e (z : monomialIndex C Sigma.fst (place w) (place w') N) : Var ν →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm z.1.2
  let b (z : monomialIndex C Sigma.fst (place w) (place w') N) : Module.End ℝ (Pol ν) :=
    monomial (e z) (1 : ℝ) • ψ z.1.1
  have hdeg : ∀ u (s : Var ν →₀ ℕ) (m : ℤ),
      operatorDegree C ν w w' m = permDegree C Sigma.fst (place w) (place w') u →
        (permDegree C Sigma.fst (place w) (place w') u + 2 * ∑ x, ((s x : ℤ)) = N ↔
          operatorDegree C ν w w' (m + s.degree) = N) := fun u s m h => by
    rw [operatorDegree_add_int, h, Finsupp.degree_eq_sum, Nat.cast_sum]
  refine ⟨b, ?_, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg z
    let P : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} → Pol ν := fun u =>
      ∑ z ∈ Finset.univ.filter (fun z => z.1.1 = u), monomial (e z) (g z)
    have hP : ∑ u, P u • ψ u = 0 := by
      rw [← hg]
      refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ (fun z => z.1.1) fun z => g z • b z)
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [← (Finset.mem_filter.1 hz).2, ← smul_assoc, smul_monomial, smul_eq_mul, mul_one]
    have h := congrArg (coeff (e z)) (congrFun (huniq P hP) z.1.1)
    rw [coeff_sum, Finset.sum_eq_single z] at h
    · simpa using h
    · intro y hy hne
      rw [coeff_monomial, if_neg]
      intro he
      exact hne (Subtype.ext (Prod.ext (Finset.mem_filter.1 hy).2
        (Finsupp.equivFunOnFinite.symm.injective he)))
    · simp
  · rintro _ ⟨z, rfl⟩
    obtain ⟨hop, -, m, hm, hmu⟩ := hψ z.1.1
    refine ⟨smul_mem_operators C hC _ hop, ?_⟩
    have h := mem_shiftMaps_of_shiftsDegree C w w'
      (hm.smul (isHomogeneous_monomial (1 : ℝ) (rfl : (e z).degree = (e z).degree)))
    rwa [add_comm, (hdeg z.1.1.1 (e z) m hmu).1 z.2] at h
  · rintro f ⟨hf, hfN⟩
    obtain ⟨hlin, hdvd⟩ := (mem_operators_iff C hC).1 hf
    obtain ⟨P, hfP⟩ := hspan f hlin hdvd
    let R : {u : Equiv.Perm (Var ν) // ∀ v, (u v).1 = v.1} → Pol ν := fun u =>
      ∑ s ∈ (P u).support.filter (fun s : Var ν →₀ ℕ =>
        permDegree C Sigma.fst (place w) (place w') u.1 + 2 * ∑ x, ((s x : ℤ)) = N),
        monomial s ((P u).coeff s)
    have hR : f = ∑ u, R u • ψ u := by
      refine LinearMap.ext fun q => ?_
      rw [← sum_homogeneousComponent q, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hp := homogeneousComponent_isHomogeneous n q
      refine MvPolynomial.ext _ _ fun t => ?_
      suffices h : homogeneousComponent t.degree (f (homogeneousComponent n q)) =
          homogeneousComponent t.degree ((∑ u, R u • ψ u) (homogeneousComponent n q)) by
        have := congrArg (coeff t) h
        rwa [coeff_homogeneousComponent, coeff_homogeneousComponent, if_pos rfl, if_pos rfl] at this
      generalize t.degree = k
      by_cases hk : operatorDegree C ν w w' ((k : ℤ) - n) = N
      · rw [hfP]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        obtain ⟨-, -, m, hm, hmu⟩ := hψ u
        rw [homogeneousComponent_smul_apply hm _ hp, homogeneousComponent_smul_apply hm _ hp]
        split_ifs with h0
        · congr 1
          refine MvPolynomial.ext _ _ fun s => ?_
          rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
          split_ifs with hs
          · rw [coeff_sum]
            simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
            have hcond : permDegree C Sigma.fst (place w) (place w') u.1 +
                2 * ∑ x, ((s x : ℤ)) = N := by
              rw [hdeg u.1 s m hmu, hs, Int.toNat_of_nonneg h0]
              convert hk using 2
              ring
            simp [hcond, eq_comm]
          · rfl
        · rfl
      · rw [homogeneousComponent_apply_eq_zero C hfN hp hk]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, R,
          Finset.sum_smul]
        refine (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s hs => ?_).symm
        obtain ⟨-, -, m, hm, hmu⟩ := hψ u
        rcases hm n _ hp with h | ⟨l, hl, h⟩
        · simp [h]
        rw [homogeneousComponent_of_mem ((isHomogeneous_monomial _ rfl).mul h), if_neg]
        rintro rfl
        refine hk ?_
        convert (hdeg u.1 s m hmu).1 (Finset.mem_filter.1 hs).2 using 2
        push_cast
        omega
    rw [hR]
    refine Submodule.sum_mem _ fun u _ => ?_
    rw [Finset.sum_smul]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [show monomial s ((P u).coeff s) = (P u).coeff s • monomial s (1 : ℝ) by
      rw [smul_monomial, smul_eq_mul, mul_one], smul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨(u, ⇑s), (Finset.mem_filter.1 hs).2⟩, ?_⟩)
    simp [b, e]

/-- The operators of a given degree form a finite dimensional space. -/
theorem finiteDimensional_gradedOperators (hC : ∀ i, C.pairing i i = 2) (w w' : Word ν) (N : ℤ) :
    FiniteDimensional ℝ (gradedOperators C ν w w' N) := by
  obtain ⟨b, -, hb⟩ := exists_gradedBasis C hC w w' N
  rw [← hb]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range b)

/-- **Lusztig's form counts the operators**: its coefficient at `q ^ N` on the monomials of two
words is the dimension of the space of operators of degree `N` between them. -/
theorem form_word_word (hC : ∀ i, C.pairing i i = 2) (w w' : Word ν) (N : ℤ) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word w.1) (LusztigFree.word w'.1))).coeff N =
      Module.finrank ℝ (gradedOperators C ν w w' N) := by
  classical
  obtain ⟨b, hli, hb⟩ := exists_gradedBasis C hC w w' N
  have := Fintype.ofFinite (monomialIndex C Sigma.fst (place w) (place w') N)
  rw [← hb, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card,
    coeff_form_word C hC Sigma.fst w.1 w'.1
      ((Equiv.ofBijective _ (place_bijective w)).trans (finCongr (length_word w).symm))
      ((Equiv.ofBijective _ (place_bijective w')).trans (finCongr (length_word w').symm))
      (fun x => by simpa [letter] using letter_place w x)
      (fun x => by simpa [letter] using letter_place w' x)]
  rfl

end PositivityRoute

end QuantumGroup

end
