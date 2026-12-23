/-
Series that expand a rational function at infinity, with its value at zero.
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.ModeResidue

/-!
# Rational series

`s` is the expansion of `num / den` at infinity and `s'` its value at zero, the denominator being
monic and of at least the degree of the numerator. Such series are closed under products and
morphisms, and a Cartan series moved through variables is one.

## Main definitions

* `QuantumAffine.IsRationalSeries`.

## Main results

* `QuantumAffine.IsRationalSeries.modeFunctional`: the pairing with the modes.
* `QuantumAffine.IsRationalSeries.map_wordSeries`: the series moved through variables.
* `QuantumAffine.map_removeVariable_eq_topCoeff`: the removal of a variable.
-/

open Polynomial Cluster.ResidueRank

namespace QuantumAffine

variable {K R : Type*} [Field K] [CommRing R]

/-- `s` is the expansion of `num / den` at infinity, `s'` the value at zero. -/
structure IsRationalSeries (s : PowerSeries R) (s' : R) (num den : R[X]) : Prop where
  monic : den.Monic
  natDegree_le : num.natDegree ≤ den.natDegree
  series : s * (den.reflect den.natDegree : R[X]) =
    ((num.reflect den.natDegree : R[X]) : PowerSeries R)
  zero : num.coeff 0 = s' * den.coeff 0

namespace IsRationalSeries

variable {s t : PowerSeries R} {s' t' : R} {num den num₂ den₂ : R[X]}

/-- The constant one. -/
theorem one : IsRationalSeries (1 : PowerSeries R) 1 1 1 :=
  ⟨monic_one, le_rfl, by simp, by simp⟩

/-- Products of rational series. -/
theorem mul (h : IsRationalSeries s s' num den) (h₂ : IsRationalSeries t t' num₂ den₂) :
    IsRationalSeries (s * t) (s' * t') (num * num₂) (den * den₂) where
  monic := h.monic.mul h₂.monic
  natDegree_le := by
    rw [h.monic.natDegree_mul h₂.monic]
    exact natDegree_mul_le.trans (add_le_add h.natDegree_le h₂.natDegree_le)
  series := by
    rw [h.monic.natDegree_mul h₂.monic, reflect_mul _ _ le_rfl le_rfl,
      reflect_mul _ _ h.natDegree_le h₂.natDegree_le, Polynomial.coe_mul, Polynomial.coe_mul,
      ← h.series, ← h₂.series]
    ring
  zero := by
    rw [mul_coeff_zero, mul_coeff_zero, h.zero, h₂.zero]
    ring

/-- A product along a list. -/
theorem list_prod {κ : Type*} {f : κ → PowerSeries R} {f' : κ → R} {n d : κ → R[X]} :
    ∀ {l : List κ}, (∀ b ∈ l, IsRationalSeries (f b) (f' b) (n b) (d b)) →
      IsRationalSeries (l.map f).prod (l.map f').prod (l.map n).prod (l.map d).prod
  | [], _ => one
  | b :: l, h => by
    simp only [List.map_cons, List.prod_cons]
    exact (h b List.mem_cons_self).mul (list_prod fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Morphisms carry rational series to rational series. -/
theorem map {S : Type*} [CommRing S] [Nontrivial S] (h : IsRationalSeries s s' num den)
    (f : R →+* S) : IsRationalSeries (PowerSeries.map f s) (f s') (num.map f) (den.map f) where
  monic := h.monic.map f
  natDegree_le := by
    rw [h.monic.natDegree_map]
    exact natDegree_map_le.trans h.natDegree_le
  series := by
    rw [h.monic.natDegree_map, reflect_map, reflect_map, Polynomial.polynomial_map_coe,
      Polynomial.polynomial_map_coe, ← map_mul, h.series]
  zero := by rw [coeff_map, coeff_map, h.zero, map_mul]

/-- **The pairing with the modes** is a sum of residues. -/
theorem modeFunctional [Nontrivial R] (h : IsRationalSeries s s' num den)
    (hm : den.natDegree ≠ 0) (P : R[X]) :
    QuantumAffine.modeFunctional s s' P = topCoeff den ((num - C s' * den).divX * P) :=
  modeFunctional_eq_topCoeff h.monic h.natDegree_le hm h.series h.zero P

end IsRationalSeries

variable [Algebra K R]

/-- The series `currentFactor 1 x` is one. -/
theorem currentFactor_one (x : R) : currentFactor (1 : K) x = 1 := by
  refine PowerSeries.ext fun n => ?_
  rcases n with - | n <;> simp [currentFactor]

/-- An exchange factor is rational with one simple pole. -/
theorem isRationalSeries_currentFactor [Nontrivial R] {t : K} (ht : t ≠ 0) (x : R) :
    IsRationalSeries (currentFactor t x) (algebraMap K R t⁻¹)
      (C (algebraMap K R t) * X - C x) (X - C (algebraMap K R t * x)) where
  monic := monic_X_sub_C _
  natDegree_le := by
    rw [natDegree_X_sub_C]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      ((natDegree_C x).trans_le zero_le_one))
  series := by
    rw [natDegree_X_sub_C, reflect_sub, reflect_sub, reflect_C, reflect_C, reflect_C_mul,
      show reflect 1 (X : R[X]) = 1 by
        rw [← pow_one (X : R[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]]
    simpa using currentFactor_mul t x
  zero := by simp [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht]

variable {I σ : Type*} (node : σ → I) (t : I → I → K) {ψ : I → PowerSeries K} {ψ' : I → K}
  {num den : I → K[X]}

/-- **A series moved through variables** is rational: the factors of the variables that `p` marks
are kept, those of the others being one. -/
theorem IsRationalSeries.map_wordSeries [Nontrivial R] (f : MvPolynomial σ K →ₐ[K] R) (j : I)
    (h : IsRationalSeries (ψ j) (ψ' j) (num j) (den j)) (l : List σ) (p : σ → Prop)
    [DecidablePred p] (ht : ∀ b ∈ l, p b → t j (node b) ≠ 0)
    (h1 : ∀ b ∈ l, ¬ p b → t j (node b) = 1) :
    IsRationalSeries (PowerSeries.map (f : MvPolynomial σ K →+* R) (wordSeries node t ψ j l))
      (f (wordZeroMode node t ψ' j l))
      ((num j).map (algebraMap K R) * (l.map fun b => if p b then
        C (algebraMap K R (t j (node b))) * X - C (f (MvPolynomial.X b)) else 1).prod)
      ((den j).map (algebraMap K R) * (l.map fun b => if p b then
        X - C (algebraMap K R (t j (node b)) * f (MvPolynomial.X b)) else 1).prod) := by
  have hl : IsRationalSeries
      (l.map fun b => currentFactor (t j (node b)) (f (MvPolynomial.X b))).prod
      (l.map fun b => algebraMap K R (t j (node b))⁻¹).prod
      (l.map fun b => if p b then
        C (algebraMap K R (t j (node b))) * X - C (f (MvPolynomial.X b)) else 1).prod
      (l.map fun b => if p b then
        X - C (algebraMap K R (t j (node b)) * f (MvPolynomial.X b)) else 1).prod := by
    refine IsRationalSeries.list_prod fun b hb => ?_
    split_ifs with hp
    · exact isRationalSeries_currentFactor (ht b hb hp) _
    · rw [h1 b hb hp, currentFactor_one, inv_one, map_one]
      exact IsRationalSeries.one
  convert (h.map (algebraMap K R)).mul hl using 1
  · rw [wordSeries, map_mul, map_list_prod, List.map_map]
    congr 1
    · refine PowerSeries.ext fun n => ?_
      simp only [PowerSeries.coeff_map, RingHom.coe_coe, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes]
    · simp only [Function.comp_def, map_currentFactor]
  · rw [wordZeroMode, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_mul, map_list_prod,
      List.map_map]
    rfl

/-- **The removal of a variable** is a sum of residues, wherever the series moved through the
later variables is rational. -/
theorem map_removeVariable_eq_topCoeff [DecidableEq σ] [Nontrivial R]
    (f : MvPolynomial σ K →ₐ[K] R) (j : I) (after : List σ) (a : σ) {n d : R[X]}
    (h : IsRationalSeries
      (PowerSeries.map (f : MvPolynomial σ K →+* R) (wordSeries node t ψ j after))
      (f (wordZeroMode node t ψ' j after)) n d)
    (hd : d.natDegree ≠ 0) (P : K[X]) (G : MvPolynomial σ K) :
    f (removeVariable node t ψ ψ' j after a P G) =
      topCoeff d ((n - C (f (wordZeroMode node t ψ' j after)) * d).divX *
        (P.map (algebraMap K R) * (splitVariable a G).map (f : MvPolynomial σ K →+* R))) := by
  refine (map_modeFunctional (f : MvPolynomial σ K →+* R) _ _ _).trans ?_
  rw [RingHom.coe_coe, h.modeFunctional hd]
  congr 2
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, Polynomial.map_mul,
    Polynomial.map_map, ← MvPolynomial.algebraMap_eq, AlgHom.comp_algebraMap]

end QuantumAffine
