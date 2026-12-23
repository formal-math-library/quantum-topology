import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.DotSpectrum

/-!
# Values of parameters at a nilpotent and an invertible element

A polynomial whose part free of the first variable is a unit multiple of a monomial takes an
invertible value at a nilpotent and an invertible element that commute. The polynomials of KLR
parameters have this property.

## Main statements

* `Canon.KLR.isUnit_evalPair_of_isNilpotent`
* `Canon.KLR.exists_isUnit_coeff_pure`
-/

noncomputable section

open MvPolynomial

namespace Canon.KLR

/-- At a nilpotent and an invertible element that commute, a polynomial whose part free of the
first variable is a unit multiple of a monomial has an invertible value. -/
theorem isUnit_evalPair_of_isNilpotent {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {p : MvPolynomial (Fin 2) k} {a b : R} (hab : Commute a b) (ha : IsNilpotent a)
    (hb : IsUnit b) {n : ℕ} (hn : IsUnit (coeff (Finsupp.single 1 n) p))
    (hp : ∀ m ∈ p.support, m 0 = 0 → m = Finsupp.single 1 n) : IsUnit (evalPair p a b) := by
  nontriviality R
  have : Nontrivial k := (algebraMap k R).domain_nontrivial
  classical
  set S := p.support.erase (Finsupp.single 1 n)
  set f : (Fin 2 →₀ ℕ) → R := fun m => coeff m p • (a ^ m 0 * b ^ m 1)
  have hpow : ∀ m m' : Fin 2 →₀ ℕ, Commute (a ^ m 0 * b ^ m 1) (a ^ m' 0 * b ^ m' 1) := fun m m' =>
    ((Commute.pow_pow_self a _ _).mul_left (hab.symm.pow_pow _ _)).mul_right
      ((hab.pow_pow _ _).mul_left (Commute.pow_pow_self b _ _))
  have hf : ∀ m m', Commute (f m) (f m') := fun m m' =>
    ((hpow m m').smul_left _).smul_right _
  have hlead : IsUnit (f (Finsupp.single 1 n)) := by
    simp only [f, Finsupp.single_eq_same, Finsupp.single_apply, show (1 : Fin 2) ≠ 0 by decide,
      if_false, pow_zero, one_mul, Algebra.smul_def]
    exact (hn.map _).mul (hb.pow n)
  have hrest : IsNilpotent (∑ m ∈ S, f m) := by
    refine Commute.isNilpotent_sum (fun m hm => ?_) fun m m' _ _ => hf m m'
    obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
    exact ((hab.pow_pow _ _).isNilpotent_mul_right
      (ha.pow_of_pos fun h => hne (hp m hm h))).smul _
  rw [evalPair, ← Finset.add_sum_erase _ _ (mem_support_iff.2 hn.ne_zero)]
  exact hrest.isUnit_add_left_of_commute hlead (Commute.sum_left _ _ _ fun m _ => hf _ _)

/-- The part of `Q i j` free of the first variable is a unit multiple of a monomial. -/
theorem exists_isUnit_coeff_pure {I k : Type*} [CommRing k] {D : CartanDatum I}
    (P : KLRParameters D k) {i j : I} (h : i ≠ j) :
    ∃ n, IsUnit (coeff (Finsupp.single 1 n) (P.Q i j)) ∧
      ∀ m ∈ (P.Q i j).support, m 0 = 0 → m = Finsupp.single 1 n :=
  ⟨_, isUnit_coeff_Q_single_one P h, fun _ hm h0 => (Q_eq_pure_power P h hm).2.1 (.inl h0)⟩

end Canon.KLR

end
