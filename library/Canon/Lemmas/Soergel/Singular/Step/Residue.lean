import Canon.Lemmas.Soergel.Singular.TwoRoots
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Residues at monic polynomials

The residue of a polynomial `f` at a monic polynomial `P` of degree `d` is the coefficient of
`T ^ (d - 1)` of `f` modulo `P`: over a field it is the sum of the residues of `f / P` at the roots
of `P`.  It is the top coefficient `Soergel.RootCoefficient.rootCoeff` of the class of `f`, and it
commutes with every change of the ground ring.  For two roots the residues are taken over the ring
of polynomials in the first, `X` being the second and `C X` the first.

## Main results

* `Soergel.RootCoefficient.residue_map`: change of the ground ring.
* `Soergel.RootCoefficient.residue_cross`: if `A B = C D`, then `r_A (D f) = r_C (B f)`.
* `Soergel.RootCoefficient.residue_residue_divided`: the double residue of a divided difference is
  the residue at the product.
* `Soergel.RootCoefficient.residue_residue_symmetric`: two roots of one polynomial kill what is
  symmetric in them.
-/

open Polynomial

noncomputable section

namespace Soergel.RootCoefficient

variable {R : Type*} [CommRing R]

/-- The residue of a polynomial at `P`: the coefficient below the top of the remainder. -/
def residue (P : R[X]) : R[X] →ₗ[R] R :=
  lcoeff R (P.natDegree - 1) ∘ₗ modByMonicHom P

theorem residue_apply (P f : R[X]) : residue P f = (f %ₘ P).coeff (P.natDegree - 1) := rfl

/-- The top coefficient of a class is the residue. -/
theorem rootCoeff_mk_eq_residue {P : R[X]} (hP : P.Monic) {c : ℕ} (hc : P.natDegree - 1 = c)
    (f : R[X]) : rootCoeff hP c (AdjoinRoot.mk P f) = residue P f := by
  rw [rootCoeff_mk, residue_apply, hc]

theorem residue_C_mul (P : R[X]) (r : R) (f : R[X]) : residue P (C r * f) = r * residue P f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The residue vanishes on the multiples. -/
theorem residue_mul_self {P : R[X]} (hP : P.Monic) (f : R[X]) : residue P (P * f) = 0 := by
  rw [residue_apply, (modByMonic_eq_zero_iff_dvd hP).2 (dvd_mul_right _ _), coeff_zero]

/-- The residue sees only the class. -/
theorem residue_congr {P : R[X]} (hP : P.Monic) {f g : R[X]} (h : P ∣ f - g) :
    residue P f = residue P g := by
  obtain ⟨t, ht⟩ := h
  rw [← sub_eq_zero, ← map_sub, ht, residue_mul_self hP]

/-- **The residue commutes with a change of the ground ring.** -/
theorem residue_map {S : Type*} [CommRing S] (φ : R →+* S) {P : R[X]} (hP : P.Monic) (f : R[X]) :
    residue (P.map φ) (f.map φ) = φ (residue P f) := by
  nontriviality S
  rw [residue_apply, residue_apply, ← map_modByMonic φ hP, coeff_map, hP.natDegree_map φ]

/-- The residue of a polynomial below the divisor is a coefficient. -/
theorem residue_eq_coeff {P f : R[X]} (hP : P.Monic) (h : f.natDegree < P.natDegree) :
    residue P f = f.coeff (P.natDegree - 1) := by
  nontriviality R
  rw [residue_apply, (modByMonic_eq_self_iff hP).2 (degree_lt_degree h)]

/-- The residue of a polynomial at least two degrees below the divisor vanishes. -/
theorem residue_eq_zero {P f : R[X]} (hP : P.Monic) (h : f.natDegree + 1 < P.natDegree) :
    residue P f = 0 := by
  rw [residue_eq_coeff hP (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The residue of a monic polynomial one degree below the divisor is one. -/
theorem residue_eq_one {P f : R[X]} (hP : P.Monic) (hf : f.Monic)
    (h : f.natDegree + 1 = P.natDegree) : residue P f = 1 := by
  rw [residue_eq_coeff hP (by omega), show P.natDegree - 1 = f.natDegree by omega,
    hf.coeff_natDegree]

/-- A common factor of the divisor and the polynomial cancels. -/
theorem residue_mul_mul {P Q : R[X]} (hP : P.Monic) (hQ : Q.Monic) (f : R[X]) :
    residue (P * Q) (P * f) = residue Q f := by
  nontriviality R
  have h1 : (P * f) %ₘ (P * Q) = P * (f %ₘ Q) := by
    refine (div_modByMonic_unique (f /ₘ Q) _ (hP.mul hQ) ⟨?_, ?_⟩).2
    · conv_rhs => rw [← modByMonic_add_div f Q]
      ring
    · rw [hP.degree_mul_comm, hP.degree_mul, hQ.degree_mul, add_comm P.degree]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hP.ne_zero) (degree_modByMonic_lt _ hQ)
  rcases eq_or_ne Q 1 with rfl | hQ1
  · rw [residue_apply, residue_apply, h1, modByMonic_one]
    simp
  have hd : Q.natDegree ≠ 0 := fun h => hQ1 (hQ.natDegree_eq_zero.1 h)
  have hr := natDegree_modByMonic_lt f hQ hQ1
  rw [residue_apply, residue_apply, h1, hP.natDegree_mul hQ,
    show P.natDegree + Q.natDegree - 1 = P.natDegree + (Q.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega), hP.coeff_natDegree, one_mul]

/-- **The two forms of the residue at a relation.** -/
theorem residue_cross {A B C' D : R[X]} (hA : A.Monic) (hB : B.Monic) (hC : C'.Monic)
    (hD : D.Monic) (h : A * B = C' * D) (f : R[X]) : residue A (D * f) = residue C' (B * f) := by
  rw [← residue_mul_mul hB hA, ← residue_mul_mul hD hC, mul_comm B A, h, mul_comm D C',
    mul_left_comm B D f]

/-! ### Divided differences -/

/-- A polynomial in terms of its value and its divided difference at a point. -/
theorem eval_add_mul_divided (f : R[X]) (w : R) :
    C (f.eval w) + (X - C w) * (f /ₘ (X - C w)) = f := by
  rw [← modByMonic_X_sub_C_eq_C_eval]
  exact modByMonic_add_div f (X - C w)

/-- The divided difference is determined by the decomposition. -/
theorem divided_eq_of_eq {f q : R[X]} {r w : R} (h : C r + (X - C w) * q = f) :
    f /ₘ (X - C w) = q := by
  nontriviality R
  refine (div_modByMonic_unique q (C r) (monic_X_sub_C w) ⟨h, ?_⟩).1
  rw [degree_X_sub_C]
  exact degree_C_le.trans_lt (by norm_num)

theorem divided_add (f g : R[X]) (w : R) :
    (f + g) /ₘ (X - C w) = f /ₘ (X - C w) + g /ₘ (X - C w) :=
  divided_eq_of_eq (r := f.eval w + g.eval w) (by
    conv_rhs => rw [← eval_add_mul_divided f w, ← eval_add_mul_divided g w]
    rw [C_add]
    ring)

/-- The divided difference of a product. -/
theorem divided_mul (f g : R[X]) (w : R) :
    (f * g) /ₘ (X - C w) = C (g.eval w) * (f /ₘ (X - C w)) + f * (g /ₘ (X - C w)) :=
  divided_eq_of_eq (r := f.eval w * g.eval w) (by
    conv_rhs => rw [← eval_add_mul_divided f w]
    conv_rhs => arg 2; rw [← eval_add_mul_divided g w]
    conv_lhs => arg 2; arg 2; arg 2; arg 1; rw [← eval_add_mul_divided f w]
    rw [C_mul]
    ring)

/-- The divided difference has one degree less. -/
theorem natDegree_divided_le (f : R[X]) (w : R) :
    (f /ₘ (X - C w)).natDegree ≤ f.natDegree - 1 := by
  nontriviality R
  rw [natDegree_divByMonic _ (monic_X_sub_C w), natDegree_X_sub_C]

/-- The divided difference of a monic polynomial is monic. -/
theorem monic_divided {f : R[X]} (hf : f.Monic) (h : 0 < f.natDegree) (w : R) :
    (f /ₘ (X - C w)).Monic := by
  nontriviality R
  refine (leadingCoeff_divByMonic_of_monic (monic_X_sub_C w) ?_).trans hf
  rw [degree_X_sub_C, degree_eq_natDegree hf.ne_zero]
  exact_mod_cast h

/-- **The divided difference of the divisor reproduces the value.** -/
theorem residue_mul_divided {P f : R[X]} (hP : P.Monic) (hf : f.natDegree < P.natDegree) (w : R) :
    residue P (f * (P /ₘ (X - C w))) = f.eval w := by
  nontriviality R
  have hd := natDegree_divByMonic P (monic_X_sub_C w)
  rw [natDegree_X_sub_C] at hd
  have h1 : residue P (P /ₘ (X - C w)) = 1 :=
    residue_eq_one hP (monic_divided hP (by omega) w) (by omega)
  have h2 : residue P (f /ₘ (X - C w)) * P.eval w = 0 := by
    rcases eq_or_ne f.natDegree 0 with h0 | h0
    · rw [(divByMonic_eq_zero_iff (monic_X_sub_C w)).2 (by
        rw [degree_X_sub_C]
        exact degree_le_natDegree.trans_lt (by rw [h0]; exact_mod_cast zero_lt_one)),
        map_zero, zero_mul]
    · rw [residue_eq_zero hP (by have := natDegree_divided_le f w; omega), zero_mul]
  have e : f * (P /ₘ (X - C w)) = C (f.eval w) * (P /ₘ (X - C w)) + (P * (f /ₘ (X - C w)) -
      C (P.eval w) * (f /ₘ (X - C w))) := by
    conv_lhs => arg 1; rw [← eval_add_mul_divided f w]
    conv_rhs => arg 2; arg 1; arg 1; rw [← eval_add_mul_divided P w]
    ring
  rw [e, map_add, map_sub, residue_C_mul, residue_C_mul, residue_mul_self hP, h1,
    mul_comm (P.eval w), h2]
  ring

/-- The residue at `(T - w) P` of a polynomial is that at `P` of the divided difference. -/
theorem residue_X_sub_C_mul {P : R[X]} (hP : P.Monic) (h0 : 0 < P.natDegree) (w : R) (f : R[X]) :
    residue ((X - C w) * P) f = residue P (f /ₘ (X - C w)) := by
  nontriviality R
  have hd : ((X - C w) * P).natDegree = P.natDegree + 1 := by
    rw [(monic_X_sub_C w).natDegree_mul hP, natDegree_X_sub_C, add_comm]
  conv_lhs => rw [← eval_add_mul_divided f w]
  rw [map_add, residue_mul_mul (monic_X_sub_C w) hP,
    residue_eq_zero ((monic_X_sub_C w).mul hP) (by rw [natDegree_C]; omega), zero_add]

/-- The residue at `T - w` is the value at `w`. -/
theorem residue_X_sub_C (w : R) (f : R[X]) : residue (X - C w) f = f.eval w := by
  nontriviality R
  rw [residue_apply, modByMonic_X_sub_C_eq_C_eval, natDegree_X_sub_C, coeff_C_zero]

/-! ### Two roots -/

/-- The divided difference of `f` at two free points. -/
def divided (f : R[X]) : R[X][X] := f.map C /ₘ (X - C X)

theorem eval_map_C_X (f : R[X]) : (f.map C).eval X = f := by
  rw [eval_map, eval₂_C_X]

/-- **The double residue of a divided difference** is the residue at the product. -/
theorem residue_residue_divided {P Q : R[X]} (hP : P.Monic) (hQ : Q.Monic) (hP0 : 0 < P.natDegree)
    (hQ0 : 0 < Q.natDegree) (f : R[X]) :
    residue Q (residue (P.map C) (divided f)) = residue (P * Q) f := by
  nontriviality R
  have hP' : (P.map C).Monic := hP.map C
  have hdP : (P.map C).natDegree = P.natDegree := hP.natDegree_map C
  rw [← modByMonic_add_div f P, map_add (residue (P * Q)), residue_mul_mul hP hQ,
    residue_eq_zero (hP.mul hQ) (by
      have := natDegree_modByMonic_lt f hP (fun h => by rw [h, natDegree_one] at hP0; omega)
      rw [hP.natDegree_mul hQ]
      omega), zero_add, divided, Polynomial.map_add, Polynomial.map_mul, divided_add,
    divided_mul, eval_map_C_X]
  simp only [map_add, residue_C_mul, residue_mul_self hP', add_zero]
  have hzero : residue (P.map C) ((f %ₘ P).map C /ₘ (X - C X)) = 0 := by
    rcases eq_or_ne ((f %ₘ P).map C).natDegree 0 with h0 | h0
    · rw [(divByMonic_eq_zero_iff (monic_X_sub_C _)).2 (by
        rw [degree_X_sub_C]
        exact degree_le_natDegree.trans_lt (by rw [h0]; exact_mod_cast zero_lt_one)), map_zero]
    · have h1 := natDegree_divided_le ((f %ₘ P).map C) (X : R[X])
      have h2 := natDegree_modByMonic_lt f hP (fun h => by rw [h, natDegree_one] at hP0; omega)
      have h3 : ((f %ₘ P).map C).natDegree ≤ (f %ₘ P).natDegree := natDegree_map_le
      exact residue_eq_zero hP' (by rw [hdP]; omega)
  rw [hzero, map_zero, zero_add, residue_eq_one hP' (monic_divided hP' (by omega) _) (by
      rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hdP]
      omega), mul_one]

/-- **Two roots of one polynomial kill what is symmetric in them.** -/
theorem residue_residue_symmetric {P : R[X]} (hP : P.Monic) {D : ℕ} (hD : P.natDegree = D + 2)
    (f : R[X]) (e : MvPolynomial (Fin 2) R) :
    residue P (residue (divided P) (f.map C * C f * MvPolynomial.aeval
      ![X + C X, X * C X] e)) = 0 := by
  nontriviality R
  set φ : R[X] →+* AdjoinRoot P := AdjoinRoot.mk P
  have hW : Nontrivial (AdjoinRoot P) := by
    refine nontrivial_of_ne 1 0 fun h => ?_
    rw [← map_one (AdjoinRoot.mk P)] at h
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hP one_ne_zero
      (by rw [natDegree_one, hD]; omega) h
  have hC : φ.comp C = algebraMap R (AdjoinRoot P) := rfl
  have hdiv : (divided P).map φ = quotientPoly P := by
    rw [divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, hC, Polynomial.map_sub,
      map_X, map_C, quotientPoly]
    rfl
  have hdm : (divided P).Monic :=
    monic_divided (hP.map C) (by rw [hP.natDegree_map C]; omega) _
  set ψ : R[X][X] →+* AdjoinRoot (quotientPoly P) :=
    (AdjoinRoot.mk (quotientPoly P)).comp (mapRingHom φ)
  have hX : ψ X = rootOne P := by simp [ψ, rootOne]
  have hY : ψ (C X) = rootTwo P := by simp [ψ, rootTwo, φ, AdjoinRoot.algebraMap_eq]
  have hone : ψ (f.map C) = aeval (rootOne P) f := by
    show AdjoinRoot.mk (quotientPoly P) ((f.map C).map φ) = _
    rw [Polynomial.map_map, hC, rootOne, ← aeval_map_algebraMap (AdjoinRoot P),
      AdjoinRoot.aeval_eq]
  have htwo : ψ (C f) = aeval (rootTwo P) f := by
    show AdjoinRoot.mk (quotientPoly P) ((C f).map φ) = _
    rw [map_C, rootTwo, aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_C,
      AdjoinRoot.algebraMap_eq]
  have hsym : ψ (MvPolynomial.aeval ![X + C X, X * C X] e) ∈ symmetricPart P := by
    induction e using MvPolynomial.induction_on with
    | C r =>
      have e1 : ψ (algebraMap R R[X][X] r) = algebraMap R _ r := by
        simp [ψ, φ, IsScalarTower.algebraMap_apply R (AdjoinRoot P)
          (AdjoinRoot (quotientPoly P)), AdjoinRoot.algebraMap_eq]
      rw [MvPolynomial.aeval_C, e1]
      exact (symmetricPart P).algebraMap_mem r
    | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
    | mul_X u t hu =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X]
      refine mul_mem hu ?_
      fin_cases t
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_add, hX, hY]
        exact Algebra.subset_adjoin (Or.inl rfl)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, hX, hY]
        exact Algebra.subset_adjoin (Or.inr rfl)
  have h := twoRootCoeff_symmetric hP hD f hsym
  rw [← hone, ← htwo, ← map_mul, ← map_mul, twoRootCoeff] at h
  rw [show ψ _ = AdjoinRoot.mk (quotientPoly P) (Polynomial.map φ _) from rfl,
    rootCoeff_mk_eq_residue (monic_quotientPoly hP) (by
      rw [natDegree_quotientPoly hP hD]; omega), ← hdiv, residue_map φ hdm] at h
  rw [← rootCoeff_mk_eq_residue hP (c := D + 1) (by omega)]
  exact h

end Soergel.RootCoefficient
