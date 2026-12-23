import Canon.Soergel.Singular.SquareMaps

/-!
# Points of the bimodules of a crossing and values of the two maps

A choice of coefficients for the five monic polynomials that satisfies `A' B = C' D` is a point of
`M_i`: an algebra map to the coefficients.  With such points the maps `squareUp` and `squareDown`
are seen to be non-zero for all colours.

## Main results

* `Soergel.Singular.squareUp_coeff_zero`: `squareUp` sends the constant coefficient of the common
  polynomial to one.
* `Soergel.Singular.squareDown_one_ne_zero`: `squareDown` does not kill the unit.
* `Soergel.Singular.squareDown_one_one_one`: its value for two strands of colour one.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {a b i : ℕ}

/-- The point of `M_i` at which the five polynomials have the coefficients `v`. -/
def squarePoint (v : SquareGen a b i → k)
    (hv : monicOf (fun r => v (.leftFirst r)) * monicOf (fun r => v (.leftSecond r)) =
      monicOf (fun r => v (.rightFirst r)) * monicOf (fun r => v (.rightSecond r))) :
    SquareRing k a b i →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) (by
    change squareIdeal k a b i ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom
    rw [squareIdeal, Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map]
    simp only [squareRelation, Polynomial.map_sub, Polynomial.map_mul, map_freePoly]
    rw [hv, sub_self, coeff_zero])

theorem squarePoint_mk {v : SquareGen a b i → k}
    (hv : monicOf (fun r => v (.leftFirst r)) * monicOf (fun r => v (.leftSecond r)) =
      monicOf (fun r => v (.rightFirst r)) * monicOf (fun r => v (.rightSecond r)))
    (f : MvPolynomial (SquareGen a b i) k) :
    squarePoint v hv (Ideal.Quotient.mk _ f) = MvPolynomial.aeval v f :=
  rfl

/-- The polynomials of the alphabets at a point. -/
theorem map_squarePoly_squarePoint {v : SquareGen a b i → k}
    (hv : monicOf (fun r => v (.leftFirst r)) * monicOf (fun r => v (.leftSecond r)) =
      monicOf (fun r => v (.rightFirst r)) * monicOf (fun r => v (.rightSecond r)))
    {n : ℕ} (g : Fin n → SquareGen a b i) :
    (squarePoly k a b i g).map (squarePoint v hv).toRingHom = monicOf fun r => v (g r) := by
  rw [map_squarePoly]
  simp [squarePoint_mk]

/-- A monic polynomial with vanishing lower coefficients. -/
theorem monicOf_zero (n : ℕ) : monicOf (fun _ : Fin n => (0 : k)) = X ^ n := by
  simp [monicOf]

/-- The product `(T - 1) T ^ n` by its coefficients. -/
theorem monicOf_neg_one_last (n : ℕ) :
    monicOf (fun r : Fin (n + 1) => if (r : ℕ) = n then (-1 : k) else 0) =
      (X - 1) * X ^ n := by
  rw [monicOf, Finset.sum_eq_single (Fin.last n)]
  · simp [pow_succ']
    ring
  · intro r _ hr
    rw [if_neg (fun h => hr (Fin.ext (by simpa using h))), map_zero, zero_mul]
  · simp

/-- `M_i` is not zero over non-zero coefficients. -/
theorem nontrivial_squareRing [Nontrivial k] (ha : i ≤ a) (hb : i ≤ b) :
    Nontrivial (SquareRing k a b i) :=
  (squarePoint (k := k) (a := a) (b := b) (i := i) (fun _ => 0) (by
    simp only [monicOf_zero, ← pow_add]
    congr 1
    omega)).toRingHom.domain_nontrivial

/-- `squareUp` sends the constant coefficient of the common polynomial, one for `i = 0`, to
one. -/
theorem squareUp_coeff_zero (ha : i < a) (hb : i < b) :
    squareUp k ha hb ((squarePoly k a b i SquareGen.common).coeff 0) = 1 := by
  rcases subsingleton_or_nontrivial (SquareRing k a b (i + 1)) with h | h
  · exact Subsingleton.elim _ _
  rw [squareUp_apply]
  have hP := hasTop_squarePoly k (SquareGen.common : Fin (i + 1) → SquareGen a b (i + 1))
  have hup : upHom k ha hb ((squarePoly k a b i SquareGen.common).coeff 0) =
      (upPoly k SquareGen.common /ₘ (X - C (AdjoinRoot.root _))).coeff 0 := by
    rw [← monicOf_upGen_common, ← map_upHom k ha hb, coeff_map]
    rfl
  have hroot : ∀ m ≤ i, rootCoeff hP.monic i (AdjoinRoot.root _ ^ m) =
      if m = i then 1 else 0 := fun m hm => by
    rw [← AdjoinRoot.mk_X, ← map_pow, rootCoeff_mk,
      (modByMonic_eq_self_iff hP.monic).mpr ?_, coeff_X_pow]
    · simp [eq_comm]
    · rw [degree_X_pow, degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq]
      exact_mod_cast Nat.lt_succ_of_le hm
  have : Nontrivial (UpRing k a b i) :=
    nontrivial_of_ne (AdjoinRoot.root _ ^ i) 0 fun h => by
      have h1 := hroot i le_rfl
      rw [h, map_zero, if_pos rfl] at h1
      exact zero_ne_one h1
  have hdeg : (upPoly k (SquareGen.common : Fin (i + 1) → SquareGen a b (i + 1))).natDegree =
      i + 1 :=
    (hasTop_upPoly k _).natDegree_eq
  rw [hup, coeff_divByMonic_X_sub_C, hdeg, map_sum,
    Finset.sum_eq_single (i + 1)]
  · rw [upPoly, coeff_map, hP.2, map_one, mul_one, hroot _ (by omega), if_pos (by omega)]
  · intro m hm hne
    simp only [Finset.mem_Icc] at hm
    rw [upPoly, coeff_map, mul_comm, rootCoeff_algebraMap_mul, hroot _ (by omega),
      if_neg (by omega), mul_zero]
  · simp

/-- `squareDown` of the unit is the top coefficient of the remainder of `D` by `A'`. -/
theorem squareDown_one (ha : i < a) (hb : i < b) :
    squareDown k ha hb 1 =
      (squarePoly k a b i SquareGen.rightSecond %ₘ squarePoly k a b i SquareGen.leftFirst).coeff
        (a - i - 1) := by
  rw [← map_one (Ideal.Quotient.mk (squareIdeal k a b (i + 1))), squareDown_mk, map_one, mul_one,
    downClass, downPoly, eval_map, AdjoinRoot.algebraMap_eq, ← rootCoeff_mk, ← AdjoinRoot.aeval_eq,
    aeval_def, AdjoinRoot.algebraMap_eq]

/-- `squareDown` does not kill the unit: at the point `A' = (T - 1) T ^ (a - i - 1)`,
`C' = (T - 1) T ^ (b - i - 1)`, `B = T ^ b`, `D = T ^ a` its value is one. -/
theorem squareDown_one_ne_zero [Nontrivial k] (ha : i < a) (hb : i < b) :
    squareDown k ha hb 1 ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, a - i = m + 1 := ⟨a - i - 1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, b - i = l + 1 := ⟨b - i - 1, by omega⟩
  let v : SquareGen a b i → k := fun g => match g with
    | .common _ => 0
    | .leftFirst r => if (r : ℕ) = m then -1 else 0
    | .leftSecond _ => 0
    | .rightFirst r => if (r : ℕ) = l then -1 else 0
    | .rightSecond _ => 0
  have hA : monicOf (fun r => v (.leftFirst r)) = (X - 1) * X ^ m := by
    rw [← monicOf_neg_one_last]
    simp only [monicOf, hm, v]
    congr 1
    exact Fintype.sum_equiv (finCongr hm) _ _ fun r => by simp
  have hC : monicOf (fun r => v (.rightFirst r)) = (X - 1) * X ^ l := by
    rw [← monicOf_neg_one_last]
    simp only [monicOf, hl, v]
    congr 1
    exact Fintype.sum_equiv (finCongr hl) _ _ fun r => by simp
  have hv : monicOf (fun r => v (.leftFirst r)) * monicOf (fun r => v (.leftSecond r)) =
      monicOf (fun r => v (.rightFirst r)) * monicOf (fun r => v (.rightSecond r)) := by
    rw [hA, hC, show monicOf (fun r => v (.leftSecond r)) = X ^ b from monicOf_zero b,
      show monicOf (fun r => v (.rightSecond r)) = X ^ a from monicOf_zero a, mul_assoc,
      mul_assoc, ← pow_add, ← pow_add, show m + b = l + a by omega]
  intro h
  have h' := congrArg (squarePoint v hv).toRingHom h
  rw [map_zero, squareDown_one, ← coeff_map,
    map_modByMonic _ (hasTop_squarePoly k _).monic, map_squarePoly_squarePoint,
    map_squarePoly_squarePoint, hA,
    show monicOf (fun r => v (.rightSecond r)) = X ^ a from monicOf_zero a,
    show a - i - 1 = m by omega] at h'
  have hmonic : ((X - 1) * X ^ m : k[X]).Monic :=
    (monic_X_sub_C (1 : k)).mul (monic_X_pow m)
  have hmod : (X ^ a : k[X]) %ₘ ((X - 1) * X ^ m) = X ^ m := by
    refine (div_modByMonic_unique (∑ j ∈ Finset.range (a - m), X ^ j) _ hmonic ⟨?_, ?_⟩).2
    · rw [mul_comm (X - 1), mul_assoc, mul_geom_sum, mul_sub, mul_one, ← pow_add,
        show m + (a - m) = a by omega]
      ring
    · have hXm : (X ^ m : k[X]).natDegree = m := natDegree_X_pow m
      rw [degree_X_pow, degree_eq_natDegree hmonic.ne_zero,
        show ((X - 1) * X ^ m : k[X]) = (X - C 1) * X ^ m by rw [map_one],
        (monic_X_sub_C (1 : k)).natDegree_mul (monic_X_pow m), natDegree_X_sub_C, hXm]
      exact_mod_cast by omega
  rw [hmod, coeff_X_pow, if_pos rfl] at h'
  exact one_ne_zero h'

/-- For two strands of colour one `squareDown` sends one to the difference of the coefficients
of the second right and the first left polynomial. -/
theorem squareDown_one_one_one (ha : 0 < 1) (hb : 0 < 1) :
    squareDown (a := 1) (b := 1) (i := 0) k ha hb 1 =
      Ideal.Quotient.mk _ (MvPolynomial.X (SquareGen.rightSecond 0)) -
        Ideal.Quotient.mk _ (MvPolynomial.X (SquareGen.leftFirst ⟨0, Nat.one_pos⟩)) := by
  rw [squareDown_one]
  have hlin : ∀ g : Fin 1 → SquareGen 1 1 0, squarePoly k 1 1 0 g =
      X + C (Ideal.Quotient.mk _ (MvPolynomial.X (g 0))) := fun g => by
    simp [squarePoly, monicOf]
  rw [hlin SquareGen.rightSecond, hlin fun r => SquareGen.leftFirst r, ← sub_neg_eq_add,
    ← C_neg, ← sub_neg_eq_add X, ← C_neg, modByMonic_X_sub_C_eq_C_eval]
  simp
  ring

end Soergel.Singular
