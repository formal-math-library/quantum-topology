import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.KoszulFactorization
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeMorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InternalDivision
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion

/-!
# An arc beside a row with vanishing second entry

Over one internal variable `z`, the factorization of the rows `(A, B)` and `(P, 0)`, where `A`, `B`
are external and `P` has degree `d` in `z` with a non-zero rational as top coefficient, is homotopy
equivalent to the sum of `d` copies of the arc `(A, B)`, moved by `⟨1⟩`, one for each power of `z`
below `d`. This is the decomposition that removes a curl.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

variable {σ : Type} {n d : ℕ} {w : MvPolynomial σ ℚ}

/-- The basis vectors of a Koszul module are monomials on sets of rows. -/
lemma koszulModule_basis {ι : Type} {m : ℕ} {deg : Finset (Fin m) → ℤ}
    (x : Σ _ : Finset (Fin m), ι →₀ ℕ) :
    (koszulModule ι σ deg).basis x = Pi.single x.1 (monomial x.2 (1 : MvPolynomial σ ℚ)) :=
  (Pi.basis_apply _ x).trans (congrArg _ (congrFun (coe_basisMonomials ι _) x.2))

/-- The data of an arc factorization: two external entries of degrees `2 n` and `2` with product
`w`. -/
structure ArcData (n : ℕ) (w : MvPolynomial σ ℚ) where
  /-- The first entry. -/
  first : MvPolynomial σ ℚ
  /-- The second entry. -/
  second : MvPolynomial σ ℚ
  first_degree : HasDegree first (2 * n)
  second_degree : HasDegree second 2
  first_mul_second : first * second = w

namespace ArcData

variable (L : ArcData n w)

/-- The factorization of an arc, with no internal variable. -/
def factorization : MatrixFactorization n w :=
  koszulFactorization (ι := PEmpty) (fun _ : Fin 1 => C L.first) (fun _ => C L.second)
    (fun _ => 1 - (n : ℤ)) 0 (by simp [← map_mul, L.first_mul_second])
    (fun _ => (hasTotalDegree_C_of_forall L.first_degree).congr (by ring))
    (fun _ => (hasTotalDegree_C_of_forall L.second_degree).congr (by ring))

/-- The arc beside the row `(P, 0)`. -/
def withDivisor (P : Divisor σ d) (o : ℤ) : MatrixFactorization n w :=
  koszulFactorization (ι := PUnit) ![C L.first, P.poly] ![C L.second, 0]
    ![1 - (n : ℤ), (n : ℤ) + 1 - 2 * d] o
    (by simp [Fin.sum_univ_two, ← map_mul, L.first_mul_second])
    (fun r => by
      fin_cases r
      · exact (hasTotalDegree_C_of_forall L.first_degree).congr (by simp; ring)
      · exact P.hasTotalDegree.congr (by simp))
    (fun r => by
      fin_cases r
      · exact (hasTotalDegree_C_of_forall L.second_degree).congr (by simp; ring)
      · exact hasTotalDegree_zero _)

/-- The copies of the arc. -/
def copies (d : ℕ) (o : ℤ) : Fin d → MatrixFactorization n w := fun i =>
  L.factorization.shift 1 (o + ((n : ℤ) + 1 - 2 * d) + 2 * (i : ℕ))

end ArcData

/-- The set of rows with the divisor's row that lies over a set of rows of the arc. -/
def upperSet (S : Finset (Fin 1)) : Finset (Fin 2) := if 0 ∈ S then Finset.univ else {1}

/-- The rows of the arc in a set of rows. -/
def lowerSet (T : Finset (Fin 2)) : Finset (Fin 1) := if 0 ∈ T then Finset.univ else ∅

lemma lowerSet_upperSet : ∀ S : Finset (Fin 1), lowerSet (upperSet S) = S := by
  unfold lowerSet upperSet
  decide

namespace ArcData

variable (L : ArcData n w) (P : Divisor σ d) (o : ℤ)

/-- The underlying map of the projection to the copies of the arc. -/
def projectionMap : (Finset (Fin 2) → OneMarkRing σ) →ₗ[MvPolynomial σ ℚ]
    (Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) :=
  LinearMap.pi fun i => LinearMap.pi fun S =>
    Algebra.linearMap (MvPolynomial σ ℚ) _ ∘ₗ LinearMap.proj i ∘ₗ P.rem ∘ₗ
      LinearMap.proj (upperSet S)

lemma projectionMap_apply (v : Finset (Fin 2) → OneMarkRing σ) (i : Fin d)
    (S : Finset (Fin 1)) : projectionMap P v i S = C (P.rem (v (upperSet S)) i) := rfl

/-- The underlying map of the inclusion of the copies of the arc. -/
def inclusionMap (σ : Type) (d : ℕ) :
    (Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) →ₗ[MvPolynomial σ ℚ]
      (Finset (Fin 2) → OneMarkRing σ) :=
  LinearMap.pi fun T => if 1 ∈ T then
    Divisor.ofCoeffs σ d ∘ₗ LinearMap.pi fun i =>
      lcoeff _ (0 : PEmpty →₀ ℕ) ∘ₗ LinearMap.proj (lowerSet T) ∘ₗ LinearMap.proj i
    else 0

lemma inclusionMap_apply
    (y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ))
    (T : Finset (Fin 2)) : inclusionMap σ d y T =
      if 1 ∈ T then Divisor.ofCoeffs σ d fun i => (y i (lowerSet T)).coeff 0 else 0 := by
  by_cases h : (1 : Fin 2) ∈ T
  · simp [inclusionMap, h, LinearMap.pi_apply]
    rfl
  · simp [inclusionMap, h, LinearMap.pi_apply]

/-- The underlying map of the homotopy: the quotient by the divisor. -/
def quotientMap : (Finset (Fin 2) → OneMarkRing σ) →ₗ[MvPolynomial σ ℚ]
    (Finset (Fin 2) → OneMarkRing σ) :=
  LinearMap.pi fun T => if 1 ∈ T then 0 else P.quot ∘ₗ LinearMap.proj (insert 1 T)

lemma quotientMap_apply (v : Finset (Fin 2) → OneMarkRing σ) (T : Finset (Fin 2)) :
    quotientMap P v T = if 1 ∈ T then 0 else P.quot (v (insert 1 T)) := by
  by_cases h : (1 : Fin 2) ∈ T <;> simp [quotientMap, h]

lemma finset_fin_two (T : Finset (Fin 2)) :
    T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by
  revert T
  decide

lemma finset_fin_one (S : Finset (Fin 1)) : S = ∅ ∨ S = {0} := by
  revert S
  decide

lemma withDivisor_differential (v : Finset (Fin 2) → OneMarkRing σ) :
    let D := koszulDifferential (![C L.first, P.poly] : Fin 2 → OneMarkRing σ) ![C L.second, 0] v
    D ∅ = C L.second * v {0} ∧ D {0} = C L.first * v ∅ ∧
      D {1} = -(C L.second * v {0, 1}) + P.poly * v ∅ ∧
      D {0, 1} = -(C L.first * v {1}) + P.poly * v {0} := by
  have h0 : symmDiff (∅ : Finset (Fin 2)) {0} = {0} := by decide
  have h1 : symmDiff ({0} : Finset (Fin 2)) {0} = ∅ := by decide
  have h2 : symmDiff ({1} : Finset (Fin 2)) {0} = {0, 1} := by decide
  have h3 : symmDiff ({0, 1} : Finset (Fin 2)) {0} = {1} := by decide
  have h4 : symmDiff ({1} : Finset (Fin 2)) {1} = ∅ := by decide
  have h5 : symmDiff ({0, 1} : Finset (Fin 2)) {1} = {0} := by decide
  simp +decide [koszulDifferential_eq_sum, Fin.sum_univ_two, koszulTerm, koszulSign,
    Finset.filter_insert, Finset.filter_singleton, h0, h2, h3, h5]
  exact ⟨by ring, by ring⟩

lemma arc_differential (y : Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) :
    let D := koszulDifferential (fun _ : Fin 1 => (C L.first : MvPolynomial PEmpty _))
      (fun _ => C L.second) y
    D ∅ = C L.second * y {0} ∧ D {0} = C L.first * y ∅ := by
  have h0 : symmDiff (∅ : Finset (Fin 1)) {0} = {0} := by decide
  simp +decide [koszulDifferential_eq_sum, koszulTerm, koszulSign, Finset.filter_singleton, h0]

lemma rem_C_mul (c : MvPolynomial σ ℚ) (v : OneMarkRing σ) (i : Fin d) :
    P.rem (C c * v) i = c * P.rem v i := by
  rw [← smul_eq_C_mul, map_smul, Pi.smul_apply, smul_eq_mul]

lemma quot_C_mul (c : MvPolynomial σ ℚ) (v : OneMarkRing σ) :
    P.quot (C c * v) = C c * P.quot v := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

lemma projectionMap_differential (v : Finset (Fin 2) → OneMarkRing σ) (i : Fin d)
    (S : Finset (Fin 1)) :
    -(koszulDifferential (fun _ : Fin 1 => (C L.first : MvPolynomial PEmpty _))
        (fun _ => C L.second) (projectionMap P v i)) S =
      projectionMap P
        (koszulDifferential (![C L.first, P.poly] : Fin 2 → OneMarkRing σ) ![C L.second, 0] v)
        i S := by
  obtain ⟨-, -, d₁, d₀₁⟩ := L.withDivisor_differential P v
  obtain ⟨a₀, a₁⟩ := L.arc_differential (projectionMap P v i)
  rcases finset_fin_one S with rfl | rfl
  · rw [projectionMap_apply, show upperSet ∅ = {1} by decide, d₁, a₀, projectionMap_apply,
      show upperSet {0} = {0, 1} by decide, map_add, map_neg, Pi.add_apply, Pi.neg_apply,
      rem_C_mul, Divisor.rem_mul, Pi.zero_apply, add_zero, map_neg, map_mul]
  · rw [projectionMap_apply, show upperSet {0} = {0, 1} by decide, d₀₁, a₁, projectionMap_apply,
      show upperSet ∅ = {1} by decide, map_add, map_neg, Pi.add_apply, Pi.neg_apply,
      rem_C_mul, Divisor.rem_mul, Pi.zero_apply, add_zero, map_neg, map_mul]

lemma coeff_projectionMap_single (T : Finset (Fin 2)) (e : PUnit →₀ ℕ) (i : Fin d)
    (S : Finset (Fin 1)) (c : PEmpty →₀ ℕ) :
    (projectionMap P (Pi.single T (monomial e (1 : MvPolynomial σ ℚ))) i S).coeff c =
      if upperSet S = T then P.rem (monomial e 1) i else 0 := by
  rw [projectionMap_apply, coeff_C, if_pos (Subsingleton.elim 0 c), Pi.single_apply]
  split <;> simp

/-- The projection onto the copies of the arc. -/
def projection : L.withDivisor P o ⟶ MatrixFactorization.pi (L.copies d o) :=
  ⟨projectionMap P, by
    rintro ⟨T, e⟩ ⟨i, S, c⟩ m h
    change ((projectionMap P ((koszulModule PUnit σ _).basis ⟨T, e⟩) i S).coeff c).coeff m ≠ 0 at h
    rw [koszulModule_basis] at h
    have h' : (if upperSet S = T then P.rem (monomial e 1) i else 0).coeff m ≠ 0 :=
      coeff_projectionMap_single P T e i S c ▸ h
    split at h'
    · next hT =>
      subst hT
      have hd := P.hasDegree_rem (hasTotalDegree_monomial_one (σ := σ) e) i m h'
      refine ⟨?_, ?_⟩
      · show (S.card : ZMod 2) + 1 = ((upperSet S).card : ZMod 2) + 0
        rcases finset_fin_one S with rfl | rfl <;> decide
      · show 2 * (m.degree : ℤ) + (0 + ∑ _r ∈ S, (1 - (n : ℤ)) + 2 * (c.degree : ℤ) +
            (o + ((n : ℤ) + 1 - 2 * d) + 2 * (i : ℕ))) =
          o + (∑ r ∈ upperSet S, ![1 - (n : ℤ), (n : ℤ) + 1 - 2 * d] r) + 2 * (e.degree : ℤ) + 0
        rw [Subsingleton.elim c 0, map_zero]
        rcases finset_fin_one S with rfl | rfl <;>
          simp +decide [upperSet, Fin.sum_univ_two] <;> omega
    · exact absurd (coeff_zero m) h',
    LinearMap.ext fun v => funext fun i => funext fun S =>
      L.projectionMap_differential P v i S⟩

lemma ofCoeffs_C_mul (c : MvPolynomial σ ℚ) (u : Fin d → MvPolynomial σ ℚ) :
    Divisor.ofCoeffs σ d (fun i => c * u i) = C c * Divisor.ofCoeffs σ d u := by
  rw [← smul_eq_C_mul, ← map_smul]
  rfl

lemma coeff_zero_neg (u : MvPolynomial PEmpty (MvPolynomial σ ℚ)) :
    (-u).coeff 0 = -u.coeff 0 := by
  rw [← neg_one_mul u, show (-1 : MvPolynomial PEmpty (MvPolynomial σ ℚ)) = C (-1) by simp,
    coeff_C_mul, neg_one_mul]

lemma inclusionMap_differential
    (y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) (T : Finset (Fin 2)) :
    koszulDifferential (![C L.first, P.poly] : Fin 2 → OneMarkRing σ) ![C L.second, 0]
        (inclusionMap σ d y) T =
      inclusionMap σ d (fun i => -(koszulDifferential
        (fun _ : Fin 1 => (C L.first : MvPolynomial PEmpty _)) (fun _ => C L.second) (y i))) T := by
  obtain ⟨d₀, d₁, d₂, d₃⟩ := L.withDivisor_differential P (inclusionMap σ d y)
  rcases finset_fin_two T with rfl | rfl | rfl | rfl
  · rw [d₀, inclusionMap_apply, inclusionMap_apply, if_neg (by decide), if_neg (by decide),
      mul_zero]
  · rw [d₁, inclusionMap_apply, inclusionMap_apply, if_neg (by decide), if_neg (by decide),
      mul_zero]
  · rw [d₂, inclusionMap_apply, inclusionMap_apply, inclusionMap_apply, if_pos (by decide),
      if_neg (by decide), if_pos (by decide), mul_zero, add_zero,
      show lowerSet {1} = ∅ by decide, show lowerSet {0, 1} = {0} by decide,
      ← ofCoeffs_C_mul, ← map_neg]
    refine congrArg _ (funext fun i => ?_)
    rw [Pi.neg_apply, Pi.neg_apply, (L.arc_differential (y i)).1, coeff_zero_neg, coeff_C_mul]
  · rw [d₃, inclusionMap_apply, inclusionMap_apply, inclusionMap_apply, if_pos (by decide),
      if_neg (by decide), if_pos (by decide), mul_zero, add_zero,
      show lowerSet {1} = ∅ by decide, show lowerSet {0, 1} = {0} by decide,
      ← ofCoeffs_C_mul, ← map_neg]
    refine congrArg _ (funext fun i => ?_)
    rw [Pi.neg_apply, Pi.neg_apply, (L.arc_differential (y i)).2, coeff_zero_neg, coeff_C_mul]

lemma inclusionMap_single (i : Fin d) (S : Finset (Fin 1)) (c : PEmpty →₀ ℕ) (T : Finset (Fin 2)) :
    inclusionMap σ d (Pi.single i (Pi.single S (monomial c (1 : MvPolynomial σ ℚ)))) T =
      if 1 ∈ T ∧ lowerSet T = S then monomial (Finsupp.single PUnit.unit (i : ℕ)) 1 else 0 := by
  classical
  rw [inclusionMap_apply]
  by_cases h1 : (1 : Fin 2) ∈ T
  · rw [if_pos h1]
    by_cases hS : lowerSet T = S
    · rw [if_pos ⟨h1, hS⟩, ← X_pow_eq_monomial, ← Divisor.ofCoeffs_single]
      refine congrArg _ (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp [hS, Subsingleton.elim c 0]
      · simp [Pi.single_eq_of_ne hj]
    · rw [if_neg (fun h => hS h.2), ← map_zero (Divisor.ofCoeffs σ d)]
      refine congrArg _ (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp [hS]
      · simp [Pi.single_eq_of_ne hj]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

/-- The inclusion of the copies of the arc. -/
def inclusion : MatrixFactorization.pi (L.copies d o) ⟶ L.withDivisor P o :=
  ⟨inclusionMap σ d, by
    classical
    rintro ⟨i, S, c⟩ ⟨T, e⟩ m h
    have hb : (MatrixFactorization.pi (L.copies d o)).basis ⟨i, S, c⟩ =
        (Pi.single i (Pi.single S (monomial c (1 : MvPolynomial σ ℚ))) :
          Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) :=
      (Pi.basis_apply _ _).trans (congrArg (Pi.single i)
        (koszulModule_basis (deg := fun S => 0 + ∑ _r ∈ S, (1 - (n : ℤ))) _))
    rw [hb] at h
    change ((inclusionMap σ d (Pi.single i (Pi.single S (monomial c (1 : MvPolynomial σ ℚ))))
      T).coeff e).coeff m ≠ 0 at h
    rw [inclusionMap_single] at h
    split at h
    · next hT =>
      obtain ⟨h1, rfl⟩ := hT
      rw [coeff_monomial] at h
      split at h
      · next he =>
        rw [coeff_one] at h
        split at h
        · next hm =>
          subst he hm
          refine ⟨?_, ?_⟩
          · show (T.card : ZMod 2) = ((lowerSet T).card : ZMod 2) + 1 + 0
            rcases finset_fin_two T with rfl | rfl | rfl | rfl <;>
              first | decide | exact absurd h1 (by decide)
          · show 2 * ((0 : σ →₀ ℕ).degree : ℤ) + (o + (∑ r ∈ T,
                ![1 - (n : ℤ), (n : ℤ) + 1 - 2 * d] r) +
                2 * ((Finsupp.single PUnit.unit (i : ℕ)).degree : ℤ)) =
              0 + ∑ _r ∈ lowerSet T, (1 - (n : ℤ)) + 2 * (c.degree : ℤ) +
                (o + ((n : ℤ) + 1 - 2 * d) + 2 * (i : ℕ)) + 0
            rw [Subsingleton.elim c 0, map_zero, map_zero, Finsupp.degree_single]
            rcases finset_fin_two T with rfl | rfl | rfl | rfl <;>
              first
                | exact absurd h1 (by decide)
                | (simp +decide [lowerSet]; try omega)
        · exact absurd rfl h
      · exact absurd (coeff_zero m) h
    · exact absurd (by simp) h,
    LinearMap.ext fun y => funext fun T => L.inclusionMap_differential P y T⟩

lemma projectionMap_inclusionMap
    (y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) :
    projectionMap P (inclusionMap σ d y) = y := funext fun i => funext fun S => by
  rw [projectionMap_apply, inclusionMap_apply, if_pos (show (1 : Fin 2) ∈ upperSet S by
    rcases finset_fin_one S with rfl | rfl <;> decide), lowerSet_upperSet, Divisor.rem_ofCoeffs]
  exact (eq_C_of_isEmpty _).symm

lemma inclusionMap_projectionMap (v : Finset (Fin 2) → OneMarkRing σ) (T : Finset (Fin 2)) :
    inclusionMap σ d (projectionMap P v) T - v T =
      -(koszulDifferential (![C L.first, P.poly] : Fin 2 → OneMarkRing σ) ![C L.second, 0]
          (quotientMap P v) T) +
        -(quotientMap P (koszulDifferential (![C L.first, P.poly] : Fin 2 → OneMarkRing σ)
          ![C L.second, 0] v) T) := by
  obtain ⟨d₀, d₁, d₂, d₃⟩ := L.withDivisor_differential P v
  obtain ⟨e₀, e₁, e₂, e₃⟩ := L.withDivisor_differential P (quotientMap P v)
  rw [inclusionMap_apply, quotientMap_apply]
  simp only [projectionMap_apply, coeff_zero_C]
  rcases finset_fin_two T with rfl | rfl | rfl | rfl
  · rw [if_neg (by decide), if_neg (by decide), e₀, insert_empty_eq, d₂, quotientMap_apply,
      if_neg (by decide), show insert 1 ({0} : Finset (Fin 2)) = {0, 1} by decide, map_add,
      map_neg, quot_C_mul, P.quot_mul]
    ring
  · rw [if_neg (by decide), if_neg (by decide), e₁,
      show insert 1 ({0} : Finset (Fin 2)) = {0, 1} by decide, d₃, quotientMap_apply,
      if_neg (by decide), insert_empty_eq, map_add, map_neg, quot_C_mul, P.quot_mul]
    ring
  · rw [if_pos (by decide), if_pos (by decide), e₂, quotientMap_apply, quotientMap_apply,
      if_pos (by decide), if_neg (by decide), insert_empty_eq, mul_zero, neg_zero, zero_add,
      add_zero, P.mul_quot, show lowerSet {1} = ∅ by decide, show upperSet ∅ = {1} by decide]
    ring
  · rw [if_pos (by decide), if_pos (by decide), e₃, quotientMap_apply, quotientMap_apply,
      if_pos (by decide), if_neg (by decide),
      show insert 1 ({0} : Finset (Fin 2)) = {0, 1} by decide, mul_zero, neg_zero, zero_add,
      add_zero, P.mul_quot, show lowerSet {0, 1} = {0} by decide,
      show upperSet {0} = {0, 1} by decide]
    ring

lemma coeff_quotientMap_single (T : Finset (Fin 2)) (e : PUnit →₀ ℕ) (U : Finset (Fin 2))
    (c : PUnit →₀ ℕ) :
    (quotientMap P (Pi.single T (monomial e (1 : MvPolynomial σ ℚ))) U).coeff c =
      if 1 ∉ U ∧ insert 1 U = T then (P.quot (monomial e 1)).coeff c else 0 := by
  rw [quotientMap_apply]
  by_cases hU : (1 : Fin 2) ∈ U
  · simp [hU]
  · by_cases hT : insert 1 U = T <;> simp [hU, hT]

lemma inclusion_comp_projection :
    L.inclusion P o ≫ L.projection P o = 𝟙 (MatrixFactorization.pi (L.copies d o)) :=
  MatrixFactorization.hom_ext <| LinearMap.ext fun y => projectionMap_inclusionMap P y

/-- Projecting and including again is homotopic to the identity. -/
lemma homotopic_projection_comp_inclusion :
    homotopic n w (L.projection P o ≫ L.inclusion P o) (𝟙 _) := by
  refine ⟨-(quotientMap P), ?_, LinearMap.ext fun v => funext fun T => ?_⟩
  · refine IsHomogeneousMap.neg ?_
    rintro ⟨T, e⟩ ⟨U, c⟩ m h
    change ((quotientMap P ((koszulModule PUnit σ _).basis ⟨T, e⟩) U).coeff c).coeff m ≠ 0 at h
    rw [koszulModule_basis] at h
    have h' : (if 1 ∉ U ∧ insert 1 U = T then (P.quot (monomial e 1)).coeff c
        else 0).coeff m ≠ 0 := coeff_quotientMap_single P T e U c ▸ h
    split at h'
    · next hT =>
      obtain ⟨hU, rfl⟩ := hT
      have hdeg := P.hasTotalDegree_quot (hasTotalDegree_monomial_one (σ := σ) e) c m h'
      refine ⟨?_, ?_⟩
      · show (U.card : ZMod 2) = ((insert 1 U).card : ZMod 2) + 1
        rw [Finset.card_insert_of_notMem hU, Nat.cast_add, Nat.cast_one, add_assoc,
          show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
      · show 2 * (m.degree : ℤ) + (o + (∑ r ∈ U, ![1 - (n : ℤ), (n : ℤ) + 1 - 2 * d] r) +
            2 * (c.degree : ℤ)) =
          o + (∑ r ∈ insert 1 U, ![1 - (n : ℤ), (n : ℤ) + 1 - 2 * d] r) +
            2 * (e.degree : ℤ) + -((n : ℤ) + 1)
        rw [Finset.sum_insert hU, show (![1 - (n : ℤ), (n : ℤ) + 1 - 2 * d] : Fin 2 → ℤ) 1 =
          (n : ℤ) + 1 - 2 * d from rfl]
        omega
    · exact absurd (coeff_zero m) h'
  · refine (L.inclusionMap_projectionMap P v T).trans ?_
    exact congrArg (fun u : OneMarkRing σ => u + _) (congrFun (map_neg
      (koszulDifferential (![C L.first, P.poly] : Fin 2 → OneMarkRing σ) ![C L.second, 0])
      (quotientMap P v)) T).symm

/-- The arc beside the row of a divisor of degree `d` is `d` copies of the arc. -/
def divisorIso :
    (CategoryTheory.Quotient.functor (homotopic n w)).obj (L.withDivisor P o) ≅
      (CategoryTheory.Quotient.functor _).obj (MatrixFactorization.pi (L.copies d o)) :=
  homotopyIso (L.projection P o) (L.inclusion P o) (L.homotopic_projection_comp_inclusion P o)
    (by rw [L.inclusion_comp_projection]; exact (homotopic_equivalence n w _ _).refl _)

end ArcData

end Canon.LinkHomology.KhovanovRozansky
