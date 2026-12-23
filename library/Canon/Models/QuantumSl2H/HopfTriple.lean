import Canon.Models.QuantumSl2H.Rel

noncomputable section

namespace UhSl2

namespace HopfAux

/-- An `sl₂`-triple in a ring: `[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h`. -/
structure Triple (A : Type*) [Ring A] where
  /-- The raising element. -/
  e : A
  /-- The lowering element. -/
  f : A
  /-- The Cartan element. -/
  h : A
  he : h * e - e * h = 2 * e
  hf : h * f - f * h = -(2 * f)
  ef : e * f - f * e = h

variable {A : Type*} [Ring A] [Algebra ℚ A] (T : Triple A)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `x ↦ x₀₀ h + x₀₁ e + x₁₀ f`. -/
def Triple.lin : L →ₗ[ℚ] A where
  toFun x := x.1 0 0 • T.h + x.1 0 1 • T.e + x.1 1 0 • T.f
  map_add' x y := by
    rw [show (x + y).1 = x.1 + y.1 from rfl]; simp only [Matrix.add_apply]; module
  map_smul' r x := by
    rw [show (r • x).1 = r • x.1 from rfl]; simp only [Matrix.smul_apply]; simp; module

theorem sl_11 (x : L) : x.1 1 1 = -x.1 0 0 := by
  have h := x.2
  simp only [LieAlgebra.SpecialLinear.sl, LieSubalgebra.mem_mk_iff', LinearMap.mem_ker,
    Matrix.traceLinearMap_apply, Matrix.trace_fin_two] at h
  linear_combination h

theorem Triple.lin_lie (x y : L) :
    T.lin ⁅x, y⁆ = T.lin x * T.lin y - T.lin y * T.lin x := by
  have hb : (⁅x, y⁆ : L).1 = x.1 * y.1 - y.1 * x.1 := by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  simp only [Triple.lin, LinearMap.coe_mk, AddHom.coe_mk, hb, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two, sl_11, add_mul, mul_add, smul_mul_smul_comm]
  have e1 : T.h * T.e = T.e * T.h + (2 : ℚ) • T.e := by
    rw [ofNat_smul_eq_nsmul, two_nsmul, ← two_mul, ← T.he]; abel
  have e2 : T.h * T.f = T.f * T.h + -((2 : ℚ) • T.f) := by
    rw [ofNat_smul_eq_nsmul, two_nsmul, ← two_mul, ← T.hf]; abel
  have e3 : T.e * T.f = T.f * T.e + T.h := by rw [← T.ef]; abel
  rw [e1, e2, e3]
  module

/-- The Lie algebra map `sl₂ → A` of a triple. -/
def Triple.lie : L →ₗ⁅ℚ⁆ A :=
  { T.lin with map_lie' := fun {x y} => T.lin_lie x y }

/-- The `ℚ`-algebra map `U(sl₂) → A` of a triple. -/
def Triple.toAlg : U →ₐ[ℚ] A := UniversalEnvelopingAlgebra.lift ℚ T.lie

theorem Triple.toAlg_ι (x : L) : T.toAlg (UniversalEnvelopingAlgebra.ι ℚ x) = T.lin x := by
  rw [Triple.toAlg, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl

theorem Triple.toAlg_e : T.toAlg eU = T.e := by
  rw [Triple.toAlg_ι]
  simp only [Triple.lin, LinearMap.coe_mk, AddHom.coe_mk,
    show eL.1 = Matrix.single 0 1 (1 : ℚ) from rfl]
  simp

theorem Triple.toAlg_f : T.toAlg fU = T.f := by
  rw [Triple.toAlg_ι]
  simp only [Triple.lin, LinearMap.coe_mk, AddHom.coe_mk,
    show fL.1 = Matrix.single 1 0 (1 : ℚ) from rfl]
  simp

theorem Triple.toAlg_h : T.toAlg hU = T.h := by
  rw [Triple.toAlg_ι]
  simp only [Triple.lin, LinearMap.coe_mk, AddHom.coe_mk,
    show hL.1 = Matrix.single 0 0 (1 : ℚ) - Matrix.single 1 1 1 from rfl]
  simp

end HopfAux

end UhSl2
