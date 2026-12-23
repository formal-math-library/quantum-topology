import Canon.Lemmas.Links2.Proofs.RootSystem.TypeAAlternant
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson

/-!
# Alternants of variables and Weyl alternants

The alternant `det (y j ^ (b i + n - i))` in the variables `y 0, …, y n`
(`TopologicalVertex.alternantPoly`) is the official Weyl alternant of type `A_n` of the weight of
`b` plus the Weyl vector, written in the variables: it is the one homogeneous polynomial of its
degree which becomes this Weyl alternant when `y j` becomes the exponential of the weight `ε_j`.
-/

noncomputable section

open Finset MvPolynomial QuantumGroup QuantumGroup.CartanDatum

namespace Published3.Links.Alternants

variable {n : ℕ} (C : Type*) [CommRing C]

/-- The exponentials of the weights of the variables: the variable `y j` becomes the exponential
of the weight `ε_j` of type `A_n`. -/
def toWeights (n : ℕ) : MvPolynomial (Fin (n + 1)) C →ₐ[C] AddMonoidAlgebra C (Fin n → ℤ) :=
  aeval fun j => AddMonoidAlgebra.single (typeAWeight n (Pi.single j 1)) 1

variable {C}

/-- A monomial becomes the exponential of the weight of its exponents. -/
theorem toWeights_monomial (e : Fin (n + 1) →₀ ℕ) (c : C) :
    toWeights C n (monomial e c) =
      AddMonoidAlgebra.single (typeAWeight n fun j => (e j : ℤ)) c := by
  have h : (fun j => (e j : ℤ)) = ∑ j, e j • (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [toWeights, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, h, map_sum]
  simp only [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single, prod_const_one,
    map_nsmul]
  rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Exponents of one degree are determined by their weight. -/
theorem eq_of_typeAWeight_eq {e e' : Fin (n + 1) →₀ ℕ} (hd : e.degree = e'.degree)
    (h : typeAWeight n (fun j => (e j : ℤ)) = typeAWeight n fun j => (e' j : ℤ)) : e = e' := by
  have h1 : ∀ j, (e j : ℤ) - e' j = e 0 - e' 0 := fun j => by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h2 := congrFun h i
      simp only [typeAWeight_apply] at h2
      linarith
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hd
  have h2 : ∑ j, ((e j : ℤ) - e' j) = 0 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hd, sub_self]
  rw [sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin, smul_eq_zero] at h2
  ext j
  have h3 := h1 j
  rw [h2.resolve_left n.succ_ne_zero] at h3
  omega

/-- A homogeneous polynomial that vanishes at the exponentials of the weights is zero. -/
theorem eq_zero_of_toWeights_eq_zero {d : ℕ} {P : MvPolynomial (Fin (n + 1)) C}
    (hP : P.IsHomogeneous d) (h : toWeights C n P = 0) : P = 0 := by
  classical
  ext e
  rw [coeff_zero]
  by_contra he
  have hdeg : ∀ e', coeff e' P ≠ 0 → e'.degree = d := fun e' h' => by
    by_contra h''
    exact h' (hP.coeff_eq_zero h'')
  have h1 := congrArg (fun a => a.coeff (typeAWeight n fun j => (e j : ℤ))) h
  rw [P.as_sum, map_sum, sum_congr rfl fun e' _ => toWeights_monomial e' (coeff e' P)] at h1
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  rw [sum_eq_single e (fun e' he' hne => Finsupp.single_eq_of_ne fun h2 => hne
    (eq_of_typeAWeight_eq ((hdeg _ (mem_support_iff.1 he')).trans (hdeg _ he).symm) h2.symm))
    (fun h2 => absurd (mem_support_iff.2 he) h2), Finsupp.single_eq_same] at h1
  exact he h1

/-- **Alternants.** The alternant of `b` in the variables `y 0, …, y n` is the one homogeneous
polynomial of its degree which becomes the Weyl alternant of the weight of `b` plus the Weyl vector
when `y j` becomes the exponential of the weight `ε_j` of type `A_n`. -/
theorem alternantPoly_agreement (b : Fin (n + 1) → ℕ) (P : MvPolynomial (Fin (n + 1)) C) :
    P = TopologicalVertex.alternantPoly C b ↔
      P.IsHomogeneous (∑ i, (b i + (n - i))) ∧ toWeights C n P =
        AddMonoidAlgebra.mapRingHom _ (Int.castRingHom C)
          ((typeA n).weylAlternant (typeAWeight n (fun i => (b i : ℤ)) + (typeA n).rho)) := by
  have h1 : (TopologicalVertex.alternantPoly C b).IsHomogeneous (∑ i, (b i + (n - i))) :=
    TopologicalVertex.isHomogeneous_alternantPoly b
  have h2 : toWeights C n (TopologicalVertex.alternantPoly C b) =
      AddMonoidAlgebra.mapRingHom _ (Int.castRingHom C)
        ((typeA n).weylAlternant (typeAWeight n (fun i => (b i : ℤ)) + (typeA n).rho)) := by
    rw [← typeAWeight_typeADelta, ← map_add,
      Published2.Links.TypeAAlternant.weylAlternant_typeAWeight, typeAAlternant,
      TopologicalVertex.alternantPoly_eq_sum, map_sum, map_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [C_mul_monomial, mul_one, toWeights_monomial, AddMonoidAlgebra.coe_mapRingHom,
      AddMonoidAlgebra.map_single]
    rfl
  refine ⟨?_, fun h => sub_eq_zero.1 (eq_zero_of_toWeights_eq_zero (h.1.sub h1) ?_)⟩
  · rintro rfl
    exact ⟨h1, h2⟩
  · rw [map_sub, h.2, h2, sub_self]

end Published3.Links.Alternants
