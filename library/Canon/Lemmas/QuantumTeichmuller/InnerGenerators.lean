import Canon.QuantumTeichmuller.InnerChekhovFock
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.QuantumTeichmuller.InnerCoordinateChange

/-!
# Quadratic factors in the fraction algebra on the inner edges

The coordinate change of a diagonal exchange multiplies the generator of a neighbouring edge by
a product of binomials `1 + c • Y` in the generator `Y` of the exchanged edge, or by the inverse
of such a product in `Y⁻¹`. This file records what is needed to compare two such formulas:

* `Skein.QuantumTorus.FractionField.eq_zero_of_quadratic_eq_zero`: `1`, `X` and `X ^ 2` are
  linearly independent in the skew field of fractions of a quantum torus, for a generator `X`;
* `Skein.eq_of_roundTrip`: if two homomorphisms of division algebras, given on one generator by
  a product of two binomials and by the inverse of such a product, compose to the identity on
  it, then the two products have the same coefficients;
* `Skein.eq_zero_of_inv_mul_eq`: the inverse of a product of two binomials fixes a nonzero
  element under multiplication only if the product is `1`;
* `Skein.pow_four_eq_one_of_factors_exchanged`: the relations decide which of two generators
  gets the factor `1 + κ • Y` and which the inverse of `1 + κ • Y⁻¹`, unless `κ ^ 4 = 1`;
* `FareySet.IdealTriangulation.innerFractionGen_quadratic`, `innerFractionGen_ne_zero` and
  `inv_innerFractionGen_ne`: the first statement for the generators of the fraction algebra on
  the inner edges of an ideal triangulation; a generator is not zero and is not its inverse;
* `FareySet.IdealTriangulation.innerFractionGen_mul_comm`: the relations between the
  generators, `Y h * Y i = κ ^ (2 * σ h i) • (Y i * Y h)`.

It also writes the coordinate change on the inner edges of a diagonal exchange on the generators
in every case, with or without self-folded triangles:

* `FareySet.IdealTriangulation.IsFlip.cornerCount_of_adjacency`: the corners from the exchanged
  edge to another edge, read on the adjacency number;
* `FareySet.IdealTriangulation.innerFlipHom_innerFractionGen`: the formulas of Chekhov–Fock and
  Liu, with the factor `Y i` for an edge that is two adjacent sides of the square.
-/

namespace Skein

namespace QuantumTorus

namespace FractionField

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The elements `1`, `X` and `X ^ 2` of the skew field of fractions of a quantum torus are
linearly independent over the ground ring, for the generator `X` attached to a lattice vector `a`
with `a ≠ 0` and `a + a ≠ 0`. -/
theorem eq_zero_of_quadratic_eq_zero {a : Λ} (ha : a ≠ 0) (ha2 : a + a ≠ 0) {u v w : R}
    (h : u • (1 : FractionField R q ω) + v • toFractionField q ω (e q ω a) +
      w • toFractionField q ω (e q ω a) ^ 2 = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  classical
  have h1 : u • (1 : FractionField R q ω) + v • toFractionField q ω (e q ω a) +
      w • toFractionField q ω (e q ω a) ^ 2 =
      toFractionField q ω (u • e q ω 0 + v • e q ω a +
        (w * ((q ^ ω a a : Rˣ) : R)) • e q ω (a + a)) := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, e_zero, map_one, pow_two, ← map_mul,
      e_mul_e, map_smul, smul_smul]
  rw [h1, toFractionField_eq_zero_iff] at h
  have h2 := congrArg (coeff q ω) h
  simp only [map_add, map_smul, coeff_e, map_zero] at h2
  have haa : a + a ≠ a := fun h' => ha (by simpa using h')
  have e0 := DFunLike.congr_fun h2 0
  have e1 := DFunLike.congr_fun h2 a
  have e2 := DFunLike.congr_fun h2 (a + a)
  simp [ha, ha2, haa, Ne.symm ha, Ne.symm ha2, Ne.symm haa] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

end FractionField

end QuantumTorus

/-- In an algebra over a commutative ring, the product of two binomials `1 + a • y` in one
element `y`. -/
theorem one_add_smul_mul_one_add_smul {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (a b : R) (y : A) :
    (1 + a • y) * (1 + b • y) = 1 + (a + b) • y + (a * b) • y ^ 2 := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm, ← pow_two,
    add_smul]
  abel

/-- A round trip through two homomorphisms of division algebras that are given by quadratic
factors: if `Θ₁ y' = y⁻¹`, `Θ₁ x' = (1 + F 0 • y) (1 + F 1 • y) x` and
`Θ₂ x = ((1 + G 0 • y'⁻¹) (1 + G 1 • y'⁻¹))⁻¹ x'`, and `Θ₁ (Θ₂ x) = x`, then the two quadratic
factors have the same coefficients, as soon as `1`, `y`, `y ^ 2` are linearly independent. -/
theorem eq_of_roundTrip {R : Type*} [CommRing R] {A B : Type*} [DivisionRing A] [DivisionRing B]
    [Algebra R A] [Algebra R B] (Θ₁ : B →ₐ[R] A) (Θ₂ : A →ₐ[R] B) {y x : A} {y' x' : B}
    (hx : x ≠ 0)
    (hind : ∀ u v w : R, u • (1 : A) + v • y + w • y ^ 2 = 0 → u = 0 ∧ v = 0 ∧ w = 0)
    (hround : Θ₁ (Θ₂ x) = x) (h2 : Θ₁ y' = y⁻¹) (F G : ℕ → R)
    (h3 : Θ₁ x' = ((List.range 2).map fun k : ℕ => 1 + F k • y).prod * x)
    (h4 : Θ₂ x = (((List.range 2).map fun k : ℕ => 1 + G k • y'⁻¹).prod)⁻¹ * x') :
    F 0 + F 1 = G 0 + G 1 ∧ F 0 * F 1 = G 0 * G 1 := by
  have e1 : Θ₁ (Θ₂ x) =
      ((1 + G 0 • y) * (1 + G 1 • y))⁻¹ * ((1 + F 0 • y) * (1 + F 1 • y) * x) := by
    rw [h4, map_mul, map_inv₀, h3]
    simp [List.range_succ, h2]
  rw [hround] at e1
  have hP : (1 + G 0 • y) * (1 + G 1 • y) ≠ 0 := by
    intro h0
    rw [h0, inv_zero, zero_mul] at e1
    exact hx e1
  have e2 : (1 + G 0 • y) * (1 + G 1 • y) * x = (1 + F 0 • y) * (1 + F 1 • y) * x := by
    conv_lhs => rw [e1]
    rw [mul_inv_cancel_left₀ hP]
  have e3 := mul_right_cancel₀ hx e2
  rw [one_add_smul_mul_one_add_smul, one_add_smul_mul_one_add_smul] at e3
  have e4 : (0 : R) • (1 : A) + (G 0 + G 1 - (F 0 + F 1)) • y +
      (G 0 * G 1 - F 0 * F 1) • y ^ 2 = 0 := by
    rw [zero_smul, zero_add, sub_smul, sub_smul]
    have e5 := sub_eq_zero.mpr e3
    rw [← e5]
    abel
  obtain ⟨-, h5, h6⟩ := hind _ _ _ e4
  exact ⟨(sub_eq_zero.mp h5).symm, (sub_eq_zero.mp h6).symm⟩

/-- An element `x ≠ 0` of a division algebra is not fixed by left multiplication by the inverse
of a quadratic factor `(1 + G 0 • y⁻¹) (1 + G 1 • y⁻¹)` other than `1`, as soon as `1`, `y`,
`y ^ 2` are linearly independent. -/
theorem eq_zero_of_inv_mul_eq {R : Type*} [CommRing R] [Nontrivial R] {A : Type*} [DivisionRing A]
    [Algebra R A] {y x : A} (hx : x ≠ 0)
    (hind : ∀ u v w : R, u • (1 : A) + v • y + w • y ^ 2 = 0 → u = 0 ∧ v = 0 ∧ w = 0)
    (G : ℕ → R)
    (h : (((List.range 2).map fun k : ℕ => 1 + G k • y⁻¹).prod)⁻¹ * x = x) :
    G 0 + G 1 = 0 ∧ G 0 * G 1 = 0 := by
  have hy : y ≠ 0 := by
    intro h0
    have := (hind 0 1 0 (by rw [h0]; simp)).2.1
    exact one_ne_zero this
  have e1 : ((List.range 2).map fun k : ℕ => 1 + G k • y⁻¹).prod =
      (1 + G 0 • y⁻¹) * (1 + G 1 • y⁻¹) := by
    simp [List.range_succ]
  rw [e1] at h
  have hP : (1 + G 0 • y⁻¹) * (1 + G 1 • y⁻¹) ≠ 0 := by
    intro h0
    rw [h0, inv_zero, zero_mul] at h
    exact hx h.symm
  have e2 : ((1 + G 0 • y⁻¹) * (1 + G 1 • y⁻¹))⁻¹ = 1 := by
    have := mul_right_cancel₀ hx (h.trans (one_mul x).symm)
    exact this
  have e3 : (1 + G 0 • y⁻¹) * (1 + G 1 • y⁻¹) = 1 := by
    rw [← inv_inv ((1 + G 0 • y⁻¹) * (1 + G 1 • y⁻¹)), e2, inv_one]
  rw [one_add_smul_mul_one_add_smul] at e3
  have e4 : (G 0 * G 1) • (1 : A) + (G 0 + G 1) • y + (0 : R) • y ^ 2 = 0 := by
    have e5 : ((G 0 + G 1) • y⁻¹ + (G 0 * G 1) • y⁻¹ ^ 2) * y ^ 2 = 0 := by
      have : (G 0 + G 1) • y⁻¹ + (G 0 * G 1) • y⁻¹ ^ 2 = 0 := by
        have e6 := sub_eq_zero.mpr e3
        rw [← e6]
        abel
      rw [this, zero_mul]
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, pow_two, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hy, one_mul, mul_assoc, ← mul_assoc y⁻¹ y y, inv_mul_cancel₀ hy, one_mul,
      inv_mul_cancel₀ hy] at e5
    rw [zero_smul, add_zero, add_comm]
    exact e5
  obtain ⟨h5, h6, -⟩ := hind _ _ _ e4
  exact ⟨h6, h5⟩

/-- The relations decide which generator gets which factor.  Let `x`, `a`, `b` be elements of a
division algebra with `a x = κ ^ 2 x a`, `x b = κ ^ 2 b x` and `a b = c₁ b a`, with `1`, `x`,
`x ^ 2` linearly independent, and let `a'`, `b'` be elements of another division algebra with
`a' b' = c₂ b' a'`.  If a homomorphism sends `a'` to `(1 + κ x⁻¹)⁻¹ a` and `b'` to
`(1 + κ x) b`, then `κ ^ 4 = 1`. -/
theorem pow_four_eq_one_of_factors_exchanged {R : Type*} [CommRing R] [IsDomain R] {A B : Type*}
    [DivisionRing A] [DivisionRing B] [Algebra R A] [Algebra R B] (Ψ : B →ₐ[R] A) {x a b : A}
    {a' b' : B} (κ c₁ c₂ : Rˣ)
    (hind : ∀ u v w : R, u • (1 : A) + v • x + w • x ^ 2 = 0 → u = 0 ∧ v = 0 ∧ w = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0)
    (hax : a * x = ((κ : R) ^ 2) • (x * a)) (hxb : x * b = ((κ : R) ^ 2) • (b * x))
    (hab : a * b = (c₁ : R) • (b * a)) (hab' : a' * b' = (c₂ : R) • (b' * a'))
    (h1 : Ψ a' = (1 + (κ : R) • x⁻¹)⁻¹ * a) (h2 : Ψ b' = (1 + (κ : R) • x) * b) :
    (κ : R) ^ 4 = 1 := by
  have hx : x ≠ 0 := by
    intro h0
    have := (hind 0 1 0 (by rw [h0]; simp)).2.1
    exact one_ne_zero this
  have hu : (1 + (κ : R) • x⁻¹) ≠ 0 := by
    intro h0
    have h3 : Ψ a' ≠ 0 := (map_ne_zero Ψ.toRingHom).mpr ha'
    rw [h1, h0, inv_zero, zero_mul] at h3
    exact h3 rfl
  -- moving `a` across `1 + κ x`
  have e1 : a * (1 + (κ : R) • x) = (1 + ((κ : R) ^ 3) • x) * a := by
    rw [mul_add, mul_one, mul_smul_comm, hax, smul_smul, add_mul, one_mul, smul_mul_assoc]
    congr 2
    ring
  -- moving `b` across `1 + κ x⁻¹`
  have e2 : b * x⁻¹ = ((κ : R) ^ 2) • (x⁻¹ * b) := by
    have : x⁻¹ * (x * b) * x⁻¹ = x⁻¹ * (((κ : R) ^ 2) • (b * x)) * x⁻¹ := by rw [hxb]
    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
      mul_assoc, mul_inv_cancel₀ hx, mul_one] at this
    exact this
  have e3 : b * (1 + (κ : R) • x⁻¹) = (1 + ((κ : R) ^ 3) • x⁻¹) * b := by
    rw [mul_add, mul_one, mul_smul_comm, e2, smul_smul, add_mul, one_mul, smul_mul_assoc]
    congr 2
    ring
  have hv : (1 + ((κ : R) ^ 3) • x⁻¹) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e3
    exact (mul_ne_zero hb hu) e3
  have e4 : b * (1 + (κ : R) • x⁻¹)⁻¹ = (1 + ((κ : R) ^ 3) • x⁻¹)⁻¹ * b := by
    rw [eq_inv_mul_iff_mul_eq₀ hv, ← mul_assoc, ← e3, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  -- the relation between the images
  have e5 := congrArg Ψ hab'
  rw [map_mul, map_smul, map_mul, h1, h2] at e5
  have e6 : (1 + (κ : R) • x⁻¹)⁻¹ * a * ((1 + (κ : R) • x) * b) =
      ((c₁ : R) • ((1 + (κ : R) • x⁻¹)⁻¹ * (1 + ((κ : R) ^ 3) • x))) * (b * a) := by
    rw [mul_assoc, ← mul_assoc a, e1, mul_assoc _ a b, hab, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, mul_assoc]
  have e7 : (c₂ : R) • ((1 + (κ : R) • x) * b * ((1 + (κ : R) • x⁻¹)⁻¹ * a)) =
      ((c₂ : R) • ((1 + (κ : R) • x) * (1 + ((κ : R) ^ 3) • x⁻¹)⁻¹)) * (b * a) := by
    rw [mul_assoc, ← mul_assoc b, e4, mul_assoc, smul_mul_assoc, mul_assoc]
  rw [e6, e7] at e5
  have e8 := mul_right_cancel₀ (mul_ne_zero hb ha) e5
  -- clear the denominators
  have e9 : (c₁ : R) • ((1 + ((κ : R) ^ 3) • x) * (1 + ((κ : R) ^ 3) • x⁻¹)) =
      (c₂ : R) • ((1 + (κ : R) • x⁻¹) * (1 + (κ : R) • x)) := by
    have := congrArg (fun z => (1 + (κ : R) • x⁻¹) * z * (1 + ((κ : R) ^ 3) • x⁻¹)) e8
    simp only [mul_smul_comm, smul_mul_assoc] at this
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, ← mul_assoc, mul_assoc _ _ (1 + _ • x⁻¹),
      inv_mul_cancel₀ hv, mul_one] at this
    exact this
  -- multiply by `x` and compare coefficients
  have e10 : ((c₁ : R) * (κ : R) ^ 3 - (c₂ : R) * (κ : R)) • (1 : A) +
      ((c₁ : R) * (1 + (κ : R) ^ 6) - (c₂ : R) * (1 + (κ : R) ^ 2)) • x +
      ((c₁ : R) * (κ : R) ^ 3 - (c₂ : R) * (κ : R)) • x ^ 2 = 0 := by
    have h3 := congrArg (fun z => z * x) e9
    simp only [smul_mul_assoc] at h3
    have l1 : (1 + ((κ : R) ^ 3) • x) * (1 + ((κ : R) ^ 3) • x⁻¹) * x =
        ((κ : R) ^ 3) • (1 : A) + (1 + (κ : R) ^ 6) • x + ((κ : R) ^ 3) • x ^ 2 := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
        inv_mul_cancel₀ hx, pow_two]
      module
    have l2 : (1 + (κ : R) • x⁻¹) * (1 + (κ : R) • x) * x =
        (κ : R) • (1 : A) + (1 + (κ : R) ^ 2) • x + (κ : R) • x ^ 2 := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        inv_mul_cancel₀ hx, pow_two]
      module
    rw [l1, l2] at h3
    have h4 := sub_eq_zero.mpr h3
    rw [← h4]
    module
  obtain ⟨h4, h5, -⟩ := hind _ _ _ e10
  have hc : (c₂ : R) = c₁ * (κ : R) ^ 2 := by
    have : (c₂ : R) * κ = c₁ * (κ : R) ^ 2 * κ := by linear_combination -h4
    exact mul_right_cancel₀ κ.ne_zero this
  have h6 : (c₁ : R) * (((κ : R) ^ 2 - 1) * ((κ : R) ^ 4 - 1)) = 0 := by
    rw [hc] at h5
    linear_combination h5
  rcases mul_eq_zero.mp h6 with h | h
  · exact absurd h c₁.ne_zero
  · rcases mul_eq_zero.mp h with h | h
    · have h7 : (κ : R) ^ 2 = 1 := by linear_combination h
      calc (κ : R) ^ 4 = ((κ : R) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h7]; ring
    · linear_combination h

end Skein

namespace FareySet

namespace IdealTriangulation

open Skein Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R]

/-- The generator of an inner edge and its square are linearly independent of `1` in the fraction
algebra on the inner edges. -/
theorem innerFractionGen_quadratic (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) (u v w : R)
    (h : u • (1 : T.InnerFractionAlgebra R κ) + v • T.innerFractionGen κ i hi +
      w • T.innerFractionGen κ i hi ^ 2 = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have h1 : (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1 :
      {i : ι // T.IsInnerEdge i} → ℤ) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨i, hi⟩
    simp at this
  have h2 : (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1 :
      {i : ι // T.IsInnerEdge i} → ℤ) + Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1 ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨i, hi⟩
    simp at this
  exact FractionField.eq_zero_of_quadratic_eq_zero (q := κ) (ω := T.edgeFormInner) h1 h2 h

/-- The generator of an inner edge is not zero in the fraction algebra on the inner edges. -/
theorem innerFractionGen_ne_zero (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) : T.innerFractionGen (R := R) κ i hi ≠ 0 := by
  intro h0
  have := (innerFractionGen_quadratic κ T i hi 0 1 0 (by rw [h0]; simp)).2.1
  exact one_ne_zero this

/-- The inverse of the generator of an inner edge is not the generator. -/
theorem inv_innerFractionGen_ne (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) :
    (T.innerFractionGen (R := R) κ i hi)⁻¹ ≠ T.innerFractionGen κ i hi := by
  intro h1
  have h0 : T.innerFractionGen (R := R) κ i hi ≠ 0 := innerFractionGen_ne_zero κ T i hi
  have h2 : (1 : R) • (1 : T.InnerFractionAlgebra R κ) + (0 : R) • T.innerFractionGen κ i hi +
      (-1 : R) • T.innerFractionGen κ i hi ^ 2 = 0 := by
    rw [one_smul, zero_smul, add_zero, neg_one_smul, pow_two]
    nth_rewrite 1 [← h1]
    rw [inv_mul_cancel₀ h0, add_neg_cancel]
  exact one_ne_zero (innerFractionGen_quadratic κ T i hi _ _ _ h2).1

/-- The generators of two inner edges commute up to the power of `κ` given by the adjacency
matrix: `Y h * Y i = κ ^ (2 * σ h i) • (Y i * Y h)`. -/
theorem innerFractionGen_mul_comm (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (h i : ι)
    (hh : T.IsInnerEdge h) (hi : T.IsInnerEdge i) :
    T.innerFractionGen κ h hh * T.innerFractionGen κ i hi =
      ((κ ^ (2 * T.adjacency h i) : Rˣ) : R) •
        (T.innerFractionGen κ i hi * T.innerFractionGen κ h hh) := by
  have h1 : T.adjacency h i - T.adjacency i h = 2 * T.adjacency h i := by
    rw [T.adjacency_antisymm i h]
    ring
  change toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (Pi.single ⟨h, hh⟩ 1)) *
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1)) =
    ((κ ^ (2 * T.adjacency h i) : Rˣ) : R) •
      (toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1)) *
        toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (Pi.single ⟨h, hh⟩ 1)))
  rw [← map_mul, ← map_mul, ← map_smul, e_mul_e_comm, edgeFormInner_apply, edgeFormInner_apply,
    innerExtend_single, innerExtend_single, edgeForm_single_single, edgeForm_single_single, h1]

end IdealTriangulation

end FareySet

namespace FareySet

namespace IdealTriangulation

open Skein Skein.QuantumTorus

section Flip

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
  {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- The corners from the exchanged edge `i` to another edge `h`, in a diagonal exchange in `i`:
there is none if `σ h i > 0`, there are `- σ h i` of them if `σ h i < 0`, and there is at most
one if `σ h i = 0`. -/
theorem IsFlip.cornerCount_of_adjacency (hf : T.IsFlip T' i) (h : ι) :
    (0 < T.adjacency h i → T.cornerCount i h = 0) ∧
      (T.adjacency h i < 0 → T.adjacency h i = -(T.cornerCount i h : ℤ)) ∧
      (T.adjacency h i = 0 → T.cornerCount i h = 0 ∨ T.cornerCount i h = 1) := by
  classical
  obtain ⟨s, hs0⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ v₂ v₄ =>
    obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare hs0
    obtain ⟨-, -, e1, e2, e3, e4, -⟩ := id hq
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp e1
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp e2
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp e3
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp e4
    have hσ : T.adjacency h i =
        ((if h = j then 1 else 0) + (if h = l then 1 else 0) : ℤ) -
          ((if h = k then 1 else 0) + (if h = m then 1 else 0)) := by
      unfold adjacency
      rw [hq.cornerCount_right hs0 hj hl h, hq.cornerCount_left hs0 hk hm h]
      push_cast
      rfl
    have hc : T.cornerCount i h = (if h = k then 1 else 0) + (if h = m then 1 else 0) :=
      hq.cornerCount_left hs0 hk hm h
    obtain ⟨t1, t2, t3, t4⟩ := hf.not_three_sides hq hs0 hk hj hm hl
    have u1 : h = k → h = j → h = m → False := fun a b c => t1 ⟨a.symm.trans b, b.symm.trans c⟩
    have u2 : h = k → h = j → h = l → False := fun a b c => t2 ⟨a.symm.trans b, b.symm.trans c⟩
    have u3 : h = m → h = l → h = k → False := fun a b c => t3 ⟨a.symm.trans b, b.symm.trans c⟩
    have u4 : h = m → h = l → h = j → False := fun a b c => t4 ⟨a.symm.trans b, b.symm.trans c⟩
    rw [hσ, hc]
    split_ifs <;>
      first
        | exact (u1 ‹h = k› ‹h = j› ‹h = m›).elim
        | exact (u2 ‹h = k› ‹h = j› ‹h = l›).elim
        | exact (u3 ‹h = m› ‹h = l› ‹h = k›).elim
        | exact (u4 ‹h = m› ‹h = l› ‹h = j›).elim
        | norm_num

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The coordinate change on the inner edges of a diagonal exchange in the edge `i` on the
generator of another inner edge `h` with `σ h i = 0` and one corner from `i` to `h`: the
generator is multiplied by `Y i`. -/
theorem innerFlipHom_single_of_eq_zero (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hi : T.IsInnerEdge i) (hh₁ : T.IsInnerEdge h) (hh₂ : T'.IsInnerEdge h)
    (hs : T.adjacency h i = 0) (hc : T.cornerCount i h = 1) :
    innerFlipHom (R := R) q hf (toFractionField q T'.edgeFormInner (e q T'.edgeFormInner
      (Pi.single (⟨h, hh₂⟩ : {i : ι // T'.IsInnerEdge i}) 1))) =
      toFractionField q T.edgeFormInner (e q T.edgeFormInner
          (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)) *
        toFractionField q T.edgeFormInner (e q T.edgeFormInner
          (Pi.single (⟨h, hh₁⟩ : {i : ι // T.IsInnerEdge i}) 1)) := by
  apply innerHom_injective q T
  rw [innerHom_innerFlipHom, innerHom_single, map_mul, innerHom_single, innerHom_single]
  exact flipAlgEquiv_fractionGen_mul q hf hh hs hc

/-- **The formulas of Chekhov–Fock and Liu on the inner edges.** The coordinate change on the
inner edges of a diagonal exchange in the edge `i` sends the generator `Y i` to `(Y i)⁻¹` and,
for another inner edge `h` with `s = σ h i`, the generator `Y h` to
`(1 + q Y i) (1 + q ^ 3 Y i) ⋯ (1 + q ^ (2 s - 1) Y i) Y h` if `s > 0`, to
`((1 + q (Y i)⁻¹) (1 + q ^ 3 (Y i)⁻¹) ⋯ (1 + q ^ (2 |s| - 1) (Y i)⁻¹))⁻¹ Y h` if `s < 0` and,
if `s = 0`, to `Y h` when there is no corner from `i` to `h` and to `Y i * Y h` when there is
one. -/
theorem innerFlipHom_innerFractionGen (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) :
    innerFlipHom (R := R) q hf (T'.innerFractionGen q i hi') = (T.innerFractionGen q i hi)⁻¹ ∧
    ∀ (h : ι) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h), h ≠ i →
      (0 < T.adjacency h i → innerFlipHom (R := R) q hf (T'.innerFractionGen q h hh') =
        ((List.range (T.adjacency h i).toNat).map
          fun k : ℕ => 1 + (q : R) ^ (2 * k + 1) • T.innerFractionGen q i hi).prod *
            T.innerFractionGen q h hh) ∧
      (T.adjacency h i < 0 → innerFlipHom (R := R) q hf (T'.innerFractionGen q h hh') =
        (((List.range (-T.adjacency h i).toNat).map
          fun k : ℕ => 1 + (q : R) ^ (2 * k + 1) • (T.innerFractionGen q i hi)⁻¹).prod)⁻¹ *
            T.innerFractionGen q h hh) ∧
      (T.adjacency h i = 0 → T.cornerCount i h = 0 →
        innerFlipHom (R := R) q hf (T'.innerFractionGen q h hh') = T.innerFractionGen q h hh) ∧
      (T.adjacency h i = 0 → T.cornerCount i h ≠ 0 →
        innerFlipHom (R := R) q hf (T'.innerFractionGen q h hh') =
          T.innerFractionGen q i hi * T.innerFractionGen q h hh) := by
  refine ⟨innerFlipHom_single_self q hf hi hi', fun h hh hh' hne => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hf.cornerCount_of_adjacency h
  refine ⟨fun h0 => innerFlipHom_single_of_nonneg q hf hne hi hh hh' (c1 h0) h0.le,
    fun hneg => ?_, fun hz hc => ?_, fun hz hc => ?_⟩
  · have hcn := c2 hneg
    have e : (-T.adjacency h i).toNat = T.cornerCount i h := by
      rw [hcn, neg_neg, Int.toNat_natCast]
    rw [e]
    exact innerFlipHom_single_of_neg q hf hne hi hh hh' hcn
  · have key := innerFlipHom_single_of_nonneg (R := R) q hf hne hi hh hh' hc hz.ge
    rw [hz, Int.toNat_zero, List.range_zero, List.map_nil, List.prod_nil, one_mul] at key
    exact key
  · exact innerFlipHom_single_of_eq_zero q hf hne hi hh hh' hz ((c3 hz).resolve_left hc)

end Flip

end IdealTriangulation

end FareySet
