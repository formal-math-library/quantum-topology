/-
The invariants of the vector representations and the Dubrovnik form over any field.
-/
import Canon.Lemmas.YangBaxter.VectorKauffman
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The invariants of the vector representations and the Dubrovnik form over any field

The framed invariant of a closed braid for the vector representation of the quantum group of an
orthogonal or a symplectic Lie algebra, `YangBaxter.vectorFramedInvariant`, commutes with
homomorphisms of fields.  So its comparison with the Dubrovnik form of Kauffman's invariant of
regular isotopy, whose proof uses a square root of `-1`, holds over every field.
-/

open LaurentPolynomial YangBaxter

namespace MixedLemmas.VectorRep

section Map

variable {K K' : Type*} [Field K] [Field K'] (f : K →+* K') (ε : ℤˣ) (N : ℕ) (q : K)

/-- The coefficients of the invariant vector commute with homomorphisms of fields. -/
theorem map_vectorWeight (i : Fin N) : f (vectorWeight ε N q i) = vectorWeight ε N (f q) i := by
  rw [vectorWeight, vectorWeight, apply_ite f, map_one, map_mul, map_intCast, map_zpow₀]

/-- The braiding of the vector representation commutes with homomorphisms of fields. -/
theorem map_vectorBraiding : (vectorBraiding ε N q).map f = vectorBraiding ε N (f q) := by
  ext cd ab
  simp only [Matrix.map_apply, vectorBraiding, map_sub, map_add, apply_ite f, map_zero, map_one,
    map_mul, map_inv₀, map_div₀, map_vectorWeight]

/-- The inverse of the braiding of the vector representation commutes with homomorphisms of
fields. -/
theorem map_vectorBraiding_inv (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    (vectorBraiding ε N q)⁻¹.map f = (vectorBraiding ε N (f q))⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_vectorBraiding, ← Matrix.map_mul, vectorBraiding_mul_inv ε N q hq hz h,
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- The matrix of a braid word commutes with homomorphisms of fields. -/
theorem map_wordMatrix (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    (wordMatrix R R' m w).map f = wordMatrix (R.map f) (R'.map f) m w := by
  rw [wordMatrix, wordMatrix, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
  congr 2
  funext x
  ext b a
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, letterMatrix,
    apply_ite f, map_zero]
  cases x.2 <;> rfl

/-- The framed invariant of a closed braid commutes with homomorphisms of fields. -/
theorem map_vectorFramedInvariant (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    f (vectorFramedInvariant ε N q m w) = vectorFramedInvariant ε N (f q) m w := by
  rw [vectorFramedInvariant, vectorFramedInvariant, ← map_vectorBraiding_inv f ε N q hq hz h,
    ← map_vectorBraiding f ε N q, ← map_wordMatrix]
  simp only [map_sum, map_mul, map_prod, map_zpow₀, Matrix.map_apply]

end Map

section Dubrovnik

variable {K : Type*} [Field K] {ε : ℤˣ} {N : ℕ} {q : K}

/-- The framed invariant of a closed braid and the Dubrovnik form, over a field with a square
root of `-1`: the form is twisted into Kauffman's invariant of regular isotopy, which on closed
braids is a Markov family on the Birman–Murakami–Wenzl algebras. -/
private theorem vectorFramedInvariant_eq_of_isDubrovnik_aux {i : Kˣ} (hi : (i : K) * i = -1)
    (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) {a z : Kˣ}
    (ha : (a : K) = vectorTwist ε N q) (hz' : (z : K) = q - q⁻¹) {Λ : Diagram.PD → K}
    (hΛ : LinkPoly.IsDubrovnik a (z : K) Λ) (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    vectorFramedInvariant ε N q (n + 1) w =
      ((ε : ℤ) : K) ^ (n + 1) * vectorLoop ε N q * Λ (Braid.closureDiagram w) := by
  by_cases hL : vectorLoop ε N q = 0
  · rw [hL, mul_zero, zero_mul]
    exact vectorFramedInvariant_eq_zero ε N q hq hz h i hi hL n w
  · have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have h1 := apply_closureDiagram_eq_vectorFramedInvariant ε N q hq hz h (-(i : K))
      (by rw [neg_mul_neg, hi]) hL (i * a) (-(i * z)) (by rw [Units.val_mul, ha]; ring)
      (by rw [Units.val_neg, Units.val_mul, hz']; ring)
      (fun hδ => BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda hδ
        (by rw [Units.val_neg, Units.val_mul]; exact hΛ.isKauffmanLambda_twist hi)) n w
    have hpar : (-1 : K) ^ wordExponent w =
        (-1) ^ (n + 1 + Diagram.numCycles (Braid.BraidGroup.toPerm (n + 1)
          (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) := neg_one_zpow_wordExponent w
    have hni : (-(i : K)) ^ wordExponent w = (-1) ^ wordExponent w * (i : K) ^ wordExponent w := by
      rw [← neg_one_mul, mul_zpow]
    beta_reduce at h1
    rw [twistUnit_closureDiagram hi, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Units.val_zpow_eq_zpow_val, hni, hpar] at h1
    generalize Diagram.numCycles (Braid.BraidGroup.toPerm (n + 1)
      (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))) = c at h1
    have hsn : (-1 : K) ^ n * (-1) ^ (n + 1 + c) = (-1) ^ (c + 1) := by
      rw [← pow_add, show n + (n + 1 + c) = 2 * n + (c + 1) by ring, pow_add, pow_mul]
      simp
    have hne : (-1 : K) ^ (c + 1) * (i : K) ^ wordExponent w ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hm1) (zpow_ne_zero _ i.ne_zero)
    have hε : ((ε : ℤ) : K) ^ (n + 1) * ((ε : ℤ) : K) ^ (n + 1) = 1 := by
      rw [← mul_pow, BMW.intCast_units_mul_self, one_pow]
    have hLL : vectorLoop ε N q * (vectorLoop ε N q)⁻¹ = 1 := mul_inv_cancel₀ hL
    have h2 : (-1 : K) ^ (c + 1) * (i : K) ^ wordExponent w * Λ (Braid.closureDiagram w) =
        (-1 : K) ^ (c + 1) * (i : K) ^ wordExponent w * ((vectorLoop ε N q)⁻¹ *
          (((ε : ℤ) : K) ^ (n + 1) * vectorFramedInvariant ε N q (n + 1) w)) := by
      rw [h1]
      linear_combination ((i : K) ^ wordExponent w * (vectorLoop ε N q)⁻¹ *
        (((ε : ℤ) : K) ^ (n + 1) * vectorFramedInvariant ε N q (n + 1) w)) * hsn
    rw [mul_left_cancel₀ hne h2]
    linear_combination (-vectorFramedInvariant ε N q (n + 1) w) * hLL -
      (vectorLoop ε N q * (vectorLoop ε N q)⁻¹ * vectorFramedInvariant ε N q (n + 1) w) * hε

/-- **The framed invariant of a closed braid and the Dubrovnik form, over any field.**  Let `Λ` be
a function on diagrams with the properties of the Dubrovnik form of Kauffman's invariant of
regular isotopy, with parameters the twist `ε q ^ (N - ε)` of the vector representation and
`q - q⁻¹`.  Then the framed invariant of a braid word on `n + 1` strands is `ε ^ (n + 1)` times
the loop value of the vector representation times the value of `Λ` on the closure diagram of the
word. -/
theorem vectorFramedInvariant_eq_of_isDubrovnik (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ 2 ∣ N) {a z : Kˣ} (ha : (a : K) = vectorTwist ε N q) (hz' : (z : K) = q - q⁻¹)
    {Λ : Diagram.PD → K} (hΛ : LinkPoly.IsDubrovnik a (z : K) Λ) (n : ℕ)
    (w : List (Fin (n + 1 - 1) × Bool)) :
    vectorFramedInvariant ε N q (n + 1) w =
      ((ε : ℤ) : K) ^ (n + 1) * vectorLoop ε N q * Λ (Braid.closureDiagram w) := by
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : AlgebraicClosure K)
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  have htw : f (vectorTwist ε N q) = vectorTwist ε N (f q) := by
    rw [vectorTwist, vectorTwist, map_mul, map_intCast, map_zpow₀]
  have hloop : f (vectorLoop ε N q) = vectorLoop ε N (f q) := by
    rw [vectorLoop, vectorLoop, map_add, map_one, map_div₀, map_sub, map_sub, map_inv₀, map_inv₀,
      htw]
  apply f.injective
  rw [map_vectorFramedInvariant f ε N q hq hz h, map_mul, map_mul, map_pow, map_intCast, hloop]
  exact vectorFramedInvariant_eq_of_isDubrovnik_aux (i := Units.mk0 i hi0) hi.symm
    ((map_ne_zero f).2 hq) (by rw [← map_pow, ← map_one f, ← map_sub]; exact (map_ne_zero f).2 hz)
    h (a := Units.map (f : K →* AlgebraicClosure K) a)
    (z := Units.map (f : K →* AlgebraicClosure K) z) ((congrArg f ha).trans htw)
    ((congrArg f hz').trans (by rw [map_sub, map_inv₀])) (hΛ.map f) n w

end Dubrovnik

/-- The evaluation of the Laurent polynomials in `a` and `z` at two units sends the variable `a` to
the first of them. -/
theorem map_eval₂_unit {R : Type*} [CommRing R] (a z : Rˣ) :
    Units.map ((eval₂ (eval₂ (Int.castRingHom R) z) a : ℤ[T;T⁻¹][T;T⁻¹] →+* R) :
      ℤ[T;T⁻¹][T;T⁻¹] →* R) (isUnit_T 1).unit = a := by
  ext
  rw [Units.coe_map]
  change eval₂ (eval₂ (Int.castRingHom R) z) a (T 1) = a
  rw [eval₂_T, zpow_one]

end MixedLemmas.VectorRep
