import Canon.Other.Proofs.DiagramAlgebra.KLR.Parameters
import Canon.Other.Proofs.QuantumGroup.GeneralizedCartanMatrix

/-!
# Parameters of 2-Kac–Moody algebras

Rouquier's Hecke algebras of a Cartan matrix live over a ring of universal coefficients of the
polynomials `Q i j`. A choice of parameters is a specialisation of those coefficients.
-/

noncomputable section

open MvPolynomial

namespace Canon

variable {I : Type*}

/-- Parameters of the 2-Kac–Moody algebra of a Cartan matrix over `k`: with `m = -a i j` and
`m' = -a j i`, for `i ≠ j` the polynomial `Q i j (u, v)` is a combination of `u ^ m`, `v ^ m'` and
monomials `u ^ r v ^ s` with `r < m`, `s < m'`, the coefficient of `u ^ m` being invertible;
moreover `Q i i = 0` and `Q j i (u, v) = Q i j (v, u)`.


-/
structure TwoKacMoodyParameters (C : GeneralizedCartanMatrix I) (k : Type*) [CommRing k] where
  /-- The polynomial `Q i j (u, v)`. -/
  Q : I → I → MvPolynomial (Fin 2) k
  Q_self : ∀ i, Q i i = 0
  Q_swap : ∀ i j, rename (Equiv.swap 0 1) (Q i j) = Q j i
  support_le : ∀ ⦃i j⦄, i ≠ j → ∀ e ∈ (Q i j).support,
    e = Finsupp.single 0 (-C.a i j).toNat ∨ e = Finsupp.single 1 (-C.a j i).toNat ∨
      (e 0 < (-C.a i j).toNat ∧ e 1 < (-C.a j i).toNat)
  isUnit_coeff : ∀ ⦃i j⦄, i ≠ j → IsUnit (coeff (Finsupp.single 0 (-C.a i j).toNat) (Q i j))

variable {k : Type*} [CommRing k] {D : CartanDatum I}

lemma KLRParameters.support_le (P : KLRParameters D k) {i j : I} (h : i ≠ j) (e : Fin 2 →₀ ℕ)
    (he : e ∈ (P.Q i j).support) :
    e = Finsupp.single 0 (-D.a i j).toNat ∨ e = Finsupp.single 1 (-D.a j i).toNat ∨
      (e 0 < (-D.a i j).toNat ∧ e 1 < (-D.a j i).toNat) := by
  have hd := P.isWeightedHomogeneous h (MvPolynomial.mem_support_iff.1 he)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
  simp [Fin.sum_univ_two] at hd
  have hs := D.symmetrizable i j
  have hm : ((-D.a i j).toNat : ℤ) = -D.a i j :=
    Int.toNat_of_nonneg (by have := D.a_nonpos h; omega)
  have hm' : ((-D.a j i).toNat : ℤ) = -D.a j i :=
    Int.toNat_of_nonneg (by have := D.a_nonpos h.symm; omega)
  have hi : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
  have hj : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  simp only [CartanDatum.dot] at hd
  set m := (-D.a i j).toNat
  set m' := (-D.a j i).toNat
  have ext2 : ∀ f : Fin 2 →₀ ℕ, f 0 = e 0 → f 1 = e 1 → e = f := fun f h0 h1 =>
    Finsupp.ext fun t => by fin_cases t <;> simp [h0, h1]
  rcases Nat.lt_or_ge (e 0) m with h0 | h0
  · rcases Nat.lt_or_ge (e 1) m' with h1 | h1
    · exact .inr (.inr ⟨h0, h1⟩)
    · refine .inr (.inl (ext2 _ ?_ ?_))
      · have : ((e 0 : ℕ) : ℤ) = 0 := by nlinarith
        simp
        omega
      · have : ((e 1 : ℕ) : ℤ) = m' := by nlinarith
        simp
        omega
  · refine .inl (ext2 _ ?_ ?_)
    · have : ((e 0 : ℕ) : ℤ) = m := by nlinarith
      simp
      omega
    · have : ((e 1 : ℕ) : ℤ) = 0 := by nlinarith
      simp
      omega

/-- KLR parameters of a Cartan datum as parameters of its Cartan matrix: homogeneity leaves only
the coefficients that Rouquier's ring allows. -/
def KLRParameters.toTwoKacMoody (P : KLRParameters D k) :
    TwoKacMoodyParameters D.toGeneralizedCartanMatrix k where
  Q := P.Q
  Q_self := P.Q_self
  Q_swap := P.Q_swap
  support_le _ _ h := P.support_le h
  isUnit_coeff := P.isUnit_coeff

end Canon
