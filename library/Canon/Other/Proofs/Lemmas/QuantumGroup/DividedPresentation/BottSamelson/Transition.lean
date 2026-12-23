import Canon.Other.Proofs.Lemmas.Algebra.Laurent.ChartsBaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Basic

/-!
# The transition map of the two charts of a Bott–Samelson module

For a colour `i` the passage from the first chart to the second, `t ^ h * exp (-(1 / t) e_i)`, is
a linear map of Laurent polynomials in `t` over the coordinates of `w`, once the series of the
exponential is cut at a bound `B`; above a nilpotence bound of the coefficient module the cut does
not matter. The module of the word `i w` is the module of sections of these two charts.

## Main definitions

* `Canon.BottSamelson.torusShift`: the monomial `y ^ m` times `t` to minus its pairing with `h i`.
* `Canon.BottSamelson.transition`: the transition map, with bound `B`.
* `Canon.BottSamelson.chartSectionsEquiv`: the module of `i w` as a module of sections.

## Main statements

* `Canon.BottSamelson.transition_mul_T`: the transition commutes with the powers of `t`.
* `Canon.BottSamelson.map_transition`: it commutes with a change of rings.
* `Canon.BottSamelson.laurentCoeffs_le_map_transition`: on such a module it is surjective.
* `Canon.BottSamelson.exists_covers_transition`: on a module of bounded degree the charts cover at
  some bound.
-/

noncomputable section

open Finset MvPolynomial
open LaurentPolynomial (T)

namespace Canon.BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I) {R : Type*} [CommRing R] {n : ℕ}
  (w : Fin n → I) (l : I → ℤ)

/-- The linear map `y ^ m ↦ y ^ m t ^ (- pairing m)`. -/
def torusShift (i : I) :
    MvPolynomial (Fin n) R →ₗ[R] LaurentPolynomial (MvPolynomial (Fin n) R) :=
  (basisMonomials (Fin n) R).constr R fun m =>
    LaurentPolynomial.C (monomial m 1) * T (-pairing C w l i m)

lemma torusShift_monomial (i : I) (m : Fin n →₀ ℕ) (r : R) :
    torusShift C w l i (monomial m r) =
      LaurentPolynomial.C (monomial m r) * T (-pairing C w l i m) := by
  have h : monomial m r = r • (basisMonomials (Fin n) R) m := by
    simp [coe_basisMonomials, smul_monomial]
  rw [h, map_smul, torusShift, Module.Basis.constr_basis, Algebra.smul_def, Algebra.smul_def,
    map_mul, mul_assoc, coe_basisMonomials, LaurentPolynomial.algebraMap_apply]

lemma coeff_torusShift (i : I) (f : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) (E : ℤ) :
    coeff m ((torusShift C w l i f).coeff E) =
      if E = -pairing C w l i m then coeff m f else 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m' r =>
    rw [torusShift_monomial, coeff_C_mul_T]
    by_cases hm : m' = m
    · subst hm
      split_ifs <;> simp_all
    · split_ifs <;> simp [coeff_monomial, hm]
  | add f g hf hg => simp [hf, hg, ite_add_ite]

variable [DecidableEq I]

/-- The transition map on constants: `exp (-(1 / t) e_i)` cut at `B`, then the torus. -/
def expTorus (i : I) (B : ℕ) :
    MvPolynomial (Fin n) R →ₗ[R] LaurentPolynomial (MvPolynomial (Fin n) R) :=
  ∑ p ∈ range B, (-1 : R) ^ p • (LinearMap.mulRight R (T (-(p : ℤ)))).comp
    ((torusShift C w l i).comp (dividedE C w l i p))

/-- The transition map from the first chart to the second, with the exponential cut at `B`. -/
def transition (i : I) (B : ℕ) : LaurentPolynomial (MvPolynomial (Fin n) R) →ₗ[R]
    LaurentPolynomial (MvPolynomial (Fin n) R) :=
  (Finsupp.lsum R fun a : ℤ => (LinearMap.mulRight R (T a)).comp (expTorus C w l i B)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

lemma transition_C_mul_T (i : I) (B : ℕ) (f : MvPolynomial (Fin n) R) (a : ℤ) :
    transition C w l i B (LaurentPolynomial.C f * T a) = expTorus C w l i B f * T a := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  simp [transition, -LaurentPolynomial.single_eq_C_mul_T]

/-- The transition commutes with the powers of the coordinate. -/
lemma transition_mul_T (i : I) (B : ℕ) (P : LaurentPolynomial (MvPolynomial (Fin n) R)) (b : ℤ) :
    transition C w l i B (P * T b) = transition C w l i B P * T b := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => simp [add_mul, hP, hQ]
  | C_mul_T a f =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, transition_C_mul_T, transition_C_mul_T, mul_assoc,
      ← LaurentPolynomial.T_add]

/-- The coefficient of the transition at the exponent `E` and the monomial `m`. -/
lemma coeff_expTorus (i : I) (B : ℕ) (f : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) (E : ℤ) :
    coeff m ((expTorus C w l i B f).coeff E) =
      ∑ p ∈ range B, if (p : ℤ) = -E - pairing C w l i m then
        (-1) ^ p * coeff m (dividedE C w l i p f) else 0 := by
  simp only [expTorus, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_sum,
    MvPolynomial.coeff_smul, smul_eq_mul, T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    coeff_torusShift]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_ite, mul_zero]
  exact if_congr (by omega) rfl rfl

lemma coeff_transition_C_mul_T (i : I) (B : ℕ) (f : MvPolynomial (Fin n) R) (a : ℤ)
    (m : Fin n →₀ ℕ) (E : ℤ) :
    coeff m ((transition C w l i B (LaurentPolynomial.C f * T a)).coeff E) =
      ∑ p ∈ range B, if (p : ℤ) = a - E - pairing C w l i m then
        (-1) ^ p * coeff m (dividedE C w l i p f) else 0 := by
  rw [transition_C_mul_T, T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, coeff_expTorus]
  exact sum_congr rfl fun p _ => if_congr (by omega) rfl rfl

section sections

variable {w : Fin (n + 1) → I}

/-- A polynomial on `i w` as a Laurent polynomial in its first coordinate. -/
def firstChart : MvPolynomial (Fin (n + 1)) R →ₗ[R] LaurentPolynomial (MvPolynomial (Fin n) R) :=
  (Polynomial.toLaurentAlg.toLinearMap.restrictScalars R).comp (finSuccEquiv R n).toLinearMap

lemma coeff_firstChart (P : MvPolynomial (Fin (n + 1)) R) (a : ℕ) :
    (firstChart P).coeff (a : ℤ) = coeffFirst a P := by
  simp only [firstChart, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, Polynomial.toLaurentAlg_apply, LaurentPolynomial.coeff_toLaurent,
    coeffFirst_apply]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ a

lemma firstChart_eq_sum {P : MvPolynomial (Fin (n + 1)) R} {N : ℕ}
    (hN : (finSuccEquiv R n P).natDegree < N) :
    firstChart P = ∑ a ∈ range N, LaurentPolynomial.C (coeffFirst a P) * T (a : ℤ) := by
  conv_lhs => rw [firstChart, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [show (finSuccEquiv R n).toLinearMap P = finSuccEquiv R n P from rfl,
    Polynomial.as_sum_range' (finSuccEquiv R n P) N hN, map_sum]
  refine sum_congr rfl fun a _ => ?_
  simp [coeffFirst_apply, Polynomial.toLaurentAlg,
    ← Polynomial.C_mul_X_pow_eq_monomial]

lemma firstChart_injective : Function.Injective (firstChart (R := R) (n := n)) := fun P Q h =>
  coeffFirst_ext fun a => by rw [← coeff_firstChart, h, coeff_firstChart]

/-- Above the nilpotence bound, the transition of a polynomial is its second chart. -/
lemma coeff_transition_firstChart {B : ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hB : ∀ a p, B ≤ p → dividedE C (Fin.tail w) l (w 0) p (coeffFirst a P) = 0)
    (m : Fin n →₀ ℕ) (E : ℤ) :
    coeff m ((transition C (Fin.tail w) l (w 0) B (firstChart P)).coeff E) =
      coeff m ((chart C (Fin.tail w) l (w 0) P).coeff
        (-E - pairing C (Fin.tail w) l (w 0) m)) := by
  rw [firstChart_eq_sum (Nat.lt_succ_self _), map_sum, coeff_chart C _ l (Nat.lt_succ_self _),
    AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, coeff_sum, coeff_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_transition_C_mul_T]
  set d := -E - pairing C (Fin.tail w) l (w 0) m
  by_cases hd : 0 ≤ d + a
  · rw [if_pos hd, show ((-1 : MvPolynomial (Fin n) R) ^ (d + a).toNat) =
      MvPolynomial.C ((-1 : R) ^ (d + a).toNat) by simp, coeff_C_mul]
    by_cases hp : (d + a).toNat < B
    · rw [sum_eq_single (d + a).toNat (fun q _ hq => if_neg (by omega))
        (fun hq => absurd (mem_range.2 hp) hq), if_pos (by omega)]
    · rw [hB a _ (not_lt.1 hp), coeff_zero, mul_zero]
      exact sum_eq_zero fun q hq => if_neg (by have := mem_range.1 hq; omega)
  · rw [if_neg hd, coeff_zero]
    exact sum_eq_zero fun q hq => if_neg (by omega)

variable {N : Submodule R (MvPolynomial (Fin n) R)}

/-- The members of the module of `i w` are the sections of the two charts. -/
lemma mem_bottSamelson_iff_mem_chartSections {B : ℕ}
    (hB : ∀ f ∈ bottSamelson (R := R) C l (Fin.tail w), ∀ p, B ≤ p →
      dividedE C (Fin.tail w) l (w 0) p f = 0)
    (hφ : ∀ P ∈ laurentCoeffs (bottSamelson (R := R) C l (Fin.tail w)),
      transition C (Fin.tail w) l (w 0) B P ∈
        laurentCoeffs (bottSamelson (R := R) C l (Fin.tail w)))
    {P : MvPolynomial (Fin (n + 1)) R} :
    P ∈ bottSamelson (R := R) C l w ↔
      firstChart P ∈
        chartSections (transition (R := R) C (Fin.tail w) l (w 0) B)
          (bottSamelson (R := R) C l (Fin.tail w)) := by
  rw [mem_bottSamelson_succ, mem_chartSections]
  constructor
  · rintro ⟨hP, hc⟩
    have hab : firstChart P ∈ laurentAbove (bottSamelson (R := R) C l (Fin.tail w)) 0 := by
      rw [firstChart_eq_sum (Nat.lt_succ_self _)]
      exact sum_mem fun a _ => C_mul_T_mem_laurentAbove (hP a) (Int.natCast_nonneg a)
    refine ⟨hab, mem_laurentBelow_iff.2 fun E => ⟨mem_laurentCoeffs_iff.1
      (hφ _ (laurentAbove_le_laurentCoeffs _ _ hab)) E, fun hE => MvPolynomial.ext _ _ fun m => ?_⟩⟩
    rw [coeff_transition_firstChart C l (fun a p hp => hB _ (hP a) p hp), coeff_zero]
    exact (cech_eq_zero_iff C _ l).1 hc m _ (by omega)
  · rintro ⟨hab, hbelow⟩
    have hP : ∀ a, coeffFirst a P ∈ bottSamelson (R := R) C l (Fin.tail w) := fun a =>
      coeff_firstChart P a ▸ (mem_laurentAbove_iff.1 hab a).1
    refine ⟨hP, (cech_eq_zero_iff C _ l).2 fun m d hd => ?_⟩
    have h := congrArg (coeff m) ((mem_laurentBelow_iff.1 hbelow
      (-d - pairing C (Fin.tail w) l (w 0) m)).2 (by omega))
    rw [coeff_transition_firstChart C l (fun a p hp => hB _ (hP a) p hp), coeff_zero] at h
    rwa [show -(-d - pairing C (Fin.tail w) l (w 0) m) - pairing C (Fin.tail w) l (w 0) m = d by
      omega] at h

lemma exists_firstChart_eq {P : LaurentPolynomial (MvPolynomial (Fin n) R)}
    (hP : P ∈ laurentAbove N 0) : ∃ Q, firstChart Q = P := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, -, a, ha, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    refine ⟨(finSuccEquiv R n).symm (Polynomial.C f * Polynomial.X ^ k), ?_⟩
    simp [firstChart, Polynomial.toLaurentAlg]
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ _ _⟩

/-- The module of `i w` as the module of sections of the two charts over that of `w`. -/
def chartSectionsEquiv {B : ℕ}
    (hB : ∀ f ∈ bottSamelson (R := R) C l (Fin.tail w), ∀ p, B ≤ p →
      dividedE C (Fin.tail w) l (w 0) p f = 0)
    (hφ : ∀ P ∈ laurentCoeffs (bottSamelson (R := R) C l (Fin.tail w)),
      transition C (Fin.tail w) l (w 0) B P ∈
        laurentCoeffs (bottSamelson (R := R) C l (Fin.tail w))) :
    bottSamelson (R := R) C l w ≃ₗ[R]
      chartSections (transition (R := R) C (Fin.tail w) l (w 0) B)
        (bottSamelson (R := R) C l (Fin.tail w)) :=
  LinearEquiv.ofBijective
    ((firstChart.comp (bottSamelson (R := R) C l w).subtype).codRestrict _ fun P =>
      (mem_bottSamelson_iff_mem_chartSections C l hB hφ).1 P.2)
    ⟨fun P Q h => Subtype.ext (firstChart_injective (congrArg Subtype.val h)), fun Q => by
      obtain ⟨P, hP⟩ := exists_firstChart_eq (mem_chartSections.1 Q.2).1
      exact ⟨⟨P, (mem_bottSamelson_iff_mem_chartSections C l hB hφ).2 (hP ▸ Q.2)⟩,
        Subtype.ext hP⟩⟩

end sections

section map

variable {S : Type*} [CommRing S] (φ : R →+* S)

omit [DecidableEq I] in
lemma map_torusShift (i : I) (f : MvPolynomial (Fin n) R) :
    AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.map φ) (torusShift C w l i f) =
      torusShift C w l i (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    simp [torusShift_monomial, ← LaurentPolynomial.single_eq_C_mul_T]
  | add f g hf hg => simp [hf, hg]

lemma map_smul_laurent (r : R) (P : LaurentPolynomial (MvPolynomial (Fin n) R)) :
    AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.map φ) (r • P) =
      φ r • AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.map φ) P := by
  refine LaurentPolynomial.ext fun a => ?_
  simp [MvPolynomial.smul_eq_C_mul]

/-- The transition commutes with a change of rings. -/
lemma map_transition (i : I) (B : ℕ) (P : LaurentPolynomial (MvPolynomial (Fin n) R)) :
    AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.map φ) (transition C w l i B P) =
      transition C w l i B (AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.map φ) P) := by
  have hT : ∀ a : ℤ, AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.map φ)
      (T a : LaurentPolynomial (MvPolynomial (Fin n) R)) = T a := fun a => by
    simp [T, -LaurentPolynomial.single_eq_C_mul_T]
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | C_mul_T a f =>
    rw [transition_C_mul_T, map_mul, map_mul, hT, show AddMonoidAlgebra.mapRingHom ℤ
      (MvPolynomial.map φ) (LaurentPolynomial.C f) = LaurentPolynomial.C (MvPolynomial.map φ f) by
        simp [← LaurentPolynomial.single_eq_C, -LaurentPolynomial.single_eq_C_mul_T],
      transition_C_mul_T]
    congr 1
    simp only [expTorus, LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply, map_smul_laurent, map_mul, hT,
      map_torusShift, map_dividedE, map_pow, map_neg, map_one]

end map

section stable

variable {w} {N : Submodule R (MvPolynomial (Fin n) R)} {i : I} {B : ℕ}

/-- The transition preserves the Laurent polynomials over a stable graded module. -/
lemma transition_mem_laurentCoeffs (hE : ∀ f ∈ N, ∀ p, dividedE C w l i p f ∈ N)
    (hgr : ∀ f ∈ N, torusShift C w l i f ∈ laurentCoeffs N) :
    ∀ P ∈ laurentCoeffs N, transition C w l i B P ∈ laurentCoeffs N := by
  have hmulT : ∀ Q ∈ laurentCoeffs N, ∀ b : ℤ, Q * T b ∈ laurentCoeffs N := fun Q hQ b =>
    mem_laurentCoeffs_iff.2 fun a => by
      rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      exact mem_laurentCoeffs_iff.1 hQ _
  intro P hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, a, rfl⟩ := hx
    rw [transition_C_mul_T]
    refine hmulT _ ?_ a
    simp only [expTorus, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.mulRight_apply]
    exact sum_mem fun p _ => Submodule.smul_mem _ _ (hmulT _ (hgr _ (hE f hf p)) _)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx => simpa using Submodule.smul_mem _ r hx

/-- The divided power `e_i ^ (p)` raises the degree of every monomial by at least `p`. -/
lemma le_degree_of_mem_support_dividedE {k p : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : ∀ m ∈ f.support, k ≤ m.degree) :
    ∀ m ∈ (dividedE C w l i p f).support, k + p ≤ m.degree := by
  classical
  have hdeg : ∀ m : Fin n →₀ ℕ, (Finsupp.weight (letterWeight w) m).degree = m.degree := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single a b => simp [Finsupp.weight_single, letterWeight]
  intro m hm
  rw [f.as_sum, map_sum] at hm
  obtain ⟨m', hm', hm''⟩ := mem_biUnion.1 (MvPolynomial.support_sum hm)
  have hhom := isWeightedHomogeneous_dividedE C (l := l) (j := i) (p := p)
    (isWeightedHomogeneous_monomial (letterWeight w) m' (coeff m' f) rfl)
    (mem_support_iff.1 hm'')
  have hd := congrArg Finsupp.degree hhom
  simp only [hdeg, map_add, Finsupp.degree_single, smul_eq_mul,
    Finsupp.smul_single] at hd
  have := hf m' hm'
  omega

omit [DecidableEq I] in
lemma degree_le_totalDegree {f : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    m.degree ≤ f.totalDegree :=
  le_totalDegree hm

/-- On a module of bounded degree the divided powers above the bound vanish. -/
lemma dividedE_eq_zero_of_lt {N₀ p : ℕ} (hN : ∀ f ∈ N, f.totalDegree ≤ N₀)
    (hE : ∀ f ∈ N, ∀ p, dividedE C w l i p f ∈ N) (hp : N₀ < p) {f : MvPolynomial (Fin n) R}
    (hf : f ∈ N) : dividedE C w l i p f = 0 := by
  refine MvPolynomial.ext _ _ fun m => ?_
  by_contra hne
  rw [coeff_zero, ← ne_eq, ← mem_support_iff] at hne
  have h₁ := le_degree_of_mem_support_dividedE C l (k := 0) (fun m _ => Nat.zero_le _) m hne
  have h₂ : m.degree ≤ N₀ := le_trans (degree_le_totalDegree hne) (hN _ (hE f hf p))
  omega

/-- An induction from the top degree down: a submodule contains every Laurent polynomial over
the module if, for each `g` and exponent, it contains `g t ^ E` or the image of the monomial
`g t ^ (E + pairing)` whose image begins with it. -/
lemma laurentCoeffs_le_of_transition {N₀ : ℕ} (hN : ∀ f ∈ N, f.totalDegree ≤ N₀) (hB : 1 ≤ B)
    (hE : ∀ f ∈ N, ∀ p, dividedE C w l i p f ∈ N)
    (hgr : ∀ f ∈ N, torusShift C w l i f ∈ laurentCoeffs N)
    (U : Submodule R (LaurentPolynomial (MvPolynomial (Fin n) R)))
    (hU : ∀ g ∈ N, ∀ m ∈ g.support, ∀ E : ℤ, LaurentPolynomial.C g * T E ∈ U ∨
      transition C w l i B (LaurentPolynomial.C g * T (E - -pairing C w l i m)) ∈ U) :
    laurentCoeffs N ≤ U := by
  classical
  suffices h : ∀ j k, N₀ < j + k → ∀ f ∈ N, (∀ m ∈ f.support, k ≤ m.degree) →
      ∀ E, LaurentPolynomial.C f * T E ∈ U by
    rw [laurentCoeffs, Submodule.span_le]
    rintro _ ⟨f, hf, E, rfl⟩
    exact h (N₀ + 1) 0 (by omega) f hf (fun m _ => Nat.zero_le _) E
  intro j
  induction j with
  | zero =>
    intro k hk f hf hdeg E
    have : f = 0 := by
      by_contra hne
      obtain ⟨m, hm⟩ := (MvPolynomial.support_nonempty).2 hne
      have := hdeg m hm
      have : m.degree ≤ N₀ := le_trans (degree_le_totalDegree hm) (hN f hf)
      omega
    simp [this]
  | succ j ih =>
    intro k hk f hf hdeg E
    -- the components of `f` with one value of the pairing
    let g := fun e => (torusShift C w l i f).coeff e
    have hgN : ∀ e, g e ∈ N := mem_laurentCoeffs_iff.1 (hgr f hf)
    have hsum : f = ∑ e ∈ (torusShift C w l i f).coeff.support, g e := by
      ext m
      rw [coeff_sum, sum_congr rfl fun e _ => coeff_torusShift C w l i f m e, sum_ite_eq']
      split_ifs with hmem
      · rfl
      · have : coeff m ((torusShift C w l i f).coeff (-pairing C w l i m)) = 0 := by
          rw [Finsupp.notMem_support_iff.1 hmem, coeff_zero]
        rwa [coeff_torusShift, if_pos rfl] at this
    rw [hsum, map_sum, sum_mul]
    refine sum_mem fun e _ => ?_
    by_cases hg0 : g e = 0
    · simp [hg0]
    obtain ⟨m₀, hm₀⟩ := (MvPolynomial.support_nonempty).2 hg0
    have hge : ∀ m ∈ (g e).support, e = -pairing C w l i m ∧ k ≤ m.degree := fun m hm => by
      rw [mem_support_iff] at hm
      simp only [g, coeff_torusShift] at hm
      split_ifs at hm with he
      · exact ⟨he, hdeg m (mem_support_iff.2 hm)⟩
      · exact absurd rfl hm
    rcases hU (g e) (hgN e) m₀ hm₀ E with hE' | himg
    · exact hE'
    have hself : torusShift C w l i (g e) = LaurentPolynomial.C (g e) * T e := by
      refine LaurentPolynomial.ext fun e' => MvPolynomial.ext _ _ fun m => ?_
      rw [coeff_torusShift, coeff_C_mul_T]
      by_cases hm : m ∈ (g e).support
      · rw [(hge m hm).1]
        split_ifs with h₁ h₂ h₂
        exacts [rfl, absurd h₁.symm h₂, absurd h₂.symm h₁, (coeff_zero m).symm]
      · rw [notMem_support_iff.1 hm, ite_self]
        split_ifs <;> simp [notMem_support_iff.1 hm]
    have hkey : transition C w l i B (LaurentPolynomial.C (g e) * T (E - e)) -
        LaurentPolynomial.C (g e) * T E ∈ U := by
      obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
      rw [transition_C_mul_T]
      rw [expTorus, sum_range_succ', dividedE_zero]
      simp only [LinearMap.add_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.mulRight_apply, add_mul,
        pow_zero, one_smul, Module.End.one_apply, hself, Nat.cast_zero, neg_zero,
        LaurentPolynomial.T_zero, mul_one, mul_assoc, ← LaurentPolynomial.T_add,
        add_sub_cancel, add_sub_cancel_right, sum_mul]
      refine sum_mem fun p _ => ?_
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      have hh := hgr _ (hE _ (hgN e) (p + 1))
      rw [← sum_C_mul_T (torusShift C w l i (dividedE C w l i (p + 1) (g e)))]
      simp only [Finsupp.sum, sum_mul, mul_assoc, ← LaurentPolynomial.T_add]
      refine sum_mem fun e' _ => ih (k + 1) (by omega) _ (mem_laurentCoeffs_iff.1 hh e') ?_ _
      intro m hm
      rw [mem_support_iff, coeff_torusShift] at hm
      split_ifs at hm
      · have := le_degree_of_mem_support_dividedE C l (k := k) (fun m hm => (hge m hm).2) m
          (mem_support_iff.2 hm)
        omega
      · exact absurd rfl hm
    rw [← (hge m₀ hm₀).1] at himg
    simpa using sub_mem himg hkey

/-- On a stable graded module of bounded degree the transition is surjective. -/
theorem laurentCoeffs_le_map_transition {N₀ : ℕ} (hN : ∀ f ∈ N, f.totalDegree ≤ N₀) (hB : 1 ≤ B)
    (hE : ∀ f ∈ N, ∀ p, dividedE C w l i p f ∈ N)
    (hgr : ∀ f ∈ N, torusShift C w l i f ∈ laurentCoeffs N) :
    laurentCoeffs N ≤ (laurentCoeffs N).map (transition (R := R) C w l i B) :=
  laurentCoeffs_le_of_transition C l hN hB hE hgr _ fun _ hg _ _ _ =>
    Or.inr (Submodule.mem_map_of_mem (C_mul_T_mem_laurentCoeffs hg _))

/-- On a stable graded module of bounded degree the two charts cover at some bound. -/
theorem exists_covers_transition {N₀ : ℕ} (hN : ∀ f ∈ N, f.totalDegree ≤ N₀) (hB : 1 ≤ B)
    (hE : ∀ f ∈ N, ∀ p, dividedE C w l i p f ∈ N)
    (hgr : ∀ f ∈ N, torusShift C w l i f ∈ laurentCoeffs N) :
    ∃ D : ℤ, Covers (transition (R := R) C w l i B) N D := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℤ, ∀ f ∈ N, ∀ m ∈ f.support, -D ≤ pairing C w l i m := by
    have hfin := (Finsupp.finite_of_degree_le (σ := Fin n) N₀).image
      fun m => -pairing C w l i m
    obtain ⟨D, hD⟩ := hfin.bddAbove
    refine ⟨D, fun f hf m hm => neg_le.1 (hD ⟨m, ?_, rfl⟩)⟩
    exact le_trans (degree_le_totalDegree hm) (hN f hf)
  refine ⟨D, laurentCoeffs_le_of_transition C l hN hB hE hgr _ fun g hg m hm E => ?_⟩
  rcases le_or_gt E D with hED | hED
  · exact Or.inl (Submodule.mem_sup_right (C_mul_T_mem_laurentBelow hg hED))
  · refine Or.inr (Submodule.mem_sup_left (Submodule.mem_map_of_mem
      (C_mul_T_mem_laurentAbove hg ?_)))
    have := hD g hg m hm
    omega

end stable

end Canon.BottSamelson

end
