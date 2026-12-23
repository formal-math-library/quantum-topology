import Canon.Skein.QuantumTrace.ChekhovFock

/-!
# Scalar multiples of monomials in the quantum torus of a bilinear form

The quantum torus `LinearMap.BilinForm.QuantumTorus R ω B` acts on the group algebra `R[E]` by
`Z_a δ_c = ω^{B(a, c)} δ_{a + c}`. Applying an element to `δ_0` sends `c Z_a` to `c δ_a`, so a
scalar multiple of a monomial determines the scalar, and the exponent too when the scalar is not
zero. This decides equalities between scalar multiples of monomials, such as the normalisations
of the Weyl quantum ordering.

The smallest triangulation on which the form of the torus is not zero is a single triangle,
`CombinatorialTriangulation.oneTriangle`.
-/

noncomputable section

namespace LinearMap.BilinForm.QuantumTorus

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] {ω : Rˣ}
  {B : LinearMap.BilinForm ℤ E}

/-- The product rule `Z_a Z_b = ω^{B(a, b)} Z_{a + b}`. -/
theorem monomial_mul_monomial (a b : E) :
    monomial R ω B a * monomial R ω B b =
      algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

variable (ω B) in
/-- The twisted translation `δ_c ↦ ω^{B(a, c)} δ_{a + c}` of the group algebra `R[E]`. -/
def twistedShift (a : E) : Module.End R (AddMonoidAlgebra R E) :=
  (AddMonoidAlgebra.basis E R).constr R fun c => .single (a + c) ↑(ω ^ B a c)

/-- The twisted translation on a basis vector. -/
theorem twistedShift_single (a c : E) (r : R) :
    twistedShift ω B a (.single c r) = .single (a + c) (r * ↑(ω ^ B a c)) := by
  rw [← mul_one r, ← AddMonoidAlgebra.smul_single', map_smul, ← AddMonoidAlgebra.basis_apply,
    twistedShift, Module.Basis.constr_basis, AddMonoidAlgebra.smul_single', mul_one]

variable (ω B) in
/-- The action of the quantum torus on `R[E]` in which `Z_a` is the twisted translation by `a`. -/
def twistedRegular : B.QuantumTorus R ω →ₐ[R] Module.End R (AddMonoidAlgebra R E) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (twistedShift ω B), by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
      refine (AddMonoidAlgebra.basis E R).ext fun c => ?_
      rw [AddMonoidAlgebra.basis_apply, Module.End.mul_apply, Module.End.mul_apply,
        Module.algebraMap_end_apply, twistedShift_single, twistedShift_single,
        twistedShift_single, AddMonoidAlgebra.smul_single', ← add_assoc]
      congr 1
      simp only [one_mul, ← Units.val_mul, ← zpow_add, map_add, LinearMap.add_apply]
      ring_nf
    · simp only [FreeAlgebra.lift_ι_apply, map_one]
      refine (AddMonoidAlgebra.basis E R).ext fun c => ?_
      rw [AddMonoidAlgebra.basis_apply, twistedShift_single, zero_add, map_zero,
        LinearMap.zero_apply, zpow_zero, Units.val_one, mul_one, Module.End.one_apply]⟩

/-- `Z_a` takes `δ_0` to `δ_a`. -/
theorem twistedRegular_monomial_single_zero (a : E) :
    twistedRegular ω B (monomial R ω B a) (.single 0 1) = .single a 1 := by
  rw [monomial, twistedRegular, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    twistedShift_single, add_zero, map_zero, zpow_zero, Units.val_one, mul_one]

/-- An equality `c Z_a = c' Z_b` in the quantum torus gives `c δ_a = c' δ_b` in `R[E]`. -/
theorem single_eq_single_of_algebraMap_mul_monomial_eq {a b : E} {c c' : R}
    (h : algebraMap R (B.QuantumTorus R ω) c * monomial R ω B a =
      algebraMap R (B.QuantumTorus R ω) c' * monomial R ω B b) :
    (AddMonoidAlgebra.single a c : AddMonoidAlgebra R E) = AddMonoidAlgebra.single b c' := by
  have h2 := congrArg (fun x => twistedRegular ω B x (.single 0 1)) h
  simpa only [map_mul, AlgHom.commutes, Module.End.mul_apply, Module.algebraMap_end_apply,
    twistedRegular_monomial_single_zero, AddMonoidAlgebra.smul_single', mul_one] using h2

/-- A scalar multiple of a monomial determines the scalar. -/
theorem algebraMap_mul_monomial_injective (a : E) {c c' : R}
    (h : algebraMap R (B.QuantumTorus R ω) c * monomial R ω B a =
      algebraMap R (B.QuantumTorus R ω) c' * monomial R ω B a) : c = c' := by
  have h3 := congrArg (fun f : AddMonoidAlgebra R E => f.coeff a)
    (single_eq_single_of_algebraMap_mul_monomial_eq h)
  simpa using h3

end LinearMap.BilinForm.QuantumTorus

/-- The triangulation with one face, whose sides are the edges `0, 1, 2` in counter-clockwise
order. -/
abbrev CombinatorialTriangulation.oneTriangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide
