/-
The zeroth twisted homology of the circle for representations of the fundamental group with the
concatenation product.
-/
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.TwistedAlexander.Group
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# The circle, for loop classes multiplied by concatenation

Mathlib's fundamental group `π₁(S¹, z)` has the product `g * h = h · g`, the loop `h` first.  The
opposite group `π₁(S¹, z)ᵐᵒᵖ` has the same elements with the product `g * h = g · h`, the
concatenation, and a representation `M` of it is carried to Mathlib's group along the
isomorphism `g ↦ g⁻¹` (`MulEquiv.inv'`).

* `TwistedAlexanderB.rid_coefficientRep_apply_of_apply`: if `g` acts on `R` as multiplication
  by `c`, it acts on `R[t^{±1}] ⊗_R R = R[t^{±1}]` through `α ⊗ φ` as multiplication by
  `c t^{φ(g)}`.
* `AlgebraicTopology.nonempty_quotientSpan_linearEquiv_circleTwistedHomologyZero_op`: if the
  module of `M` is free of rank one and the class `a` of winding number `1` acts as
  multiplication by `u`, the zeroth homology of the circle twisted by `M` is `k / (u - 1)`.
* `Circle.exists_op_windingClass_hom_representation`: for every unit `c` of `R` there are a
  class `a` of winding number `1`, a homomorphism `φ` to the integers with `φ(a) = 1` and a
  representation on `R` in which `a` acts as multiplication by `c`.
* `AlgebraicTopology.exists_op_generator_and_hom_fundamentalGroup_circle_prod`: for a simply
  connected space `F`, the opposite of the fundamental group of `S¹ × F` has a generator `a`
  and a homomorphism `φ` to the integers with `φ(a) = 1`.
-/

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

namespace TwistedAlexanderB

/-- If `g` acts on `R` as multiplication by `c`, then under the identification of
`R[t^{±1}] ⊗_R R` with `R[t^{±1}]` it acts through `α ⊗ φ` as multiplication by
`c t^{φ(g)}`. -/
theorem rid_coefficientRep_apply_of_apply {G R : Type} [Group G] [CommRing R]
    (ψ : G →* Multiplicative ℤ) (ρ : Representation R G R) (g : G) (c : R)
    (hρ : ∀ v : R, ρ g v = c * v) (x : R[T;T⁻¹] ⊗[R] R) :
    TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹] (coefficientRep ψ ρ g x) =
      (C c * T (ψ g).toAdd) * TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹] x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | tmul p v =>
    rw [coefficientRep_apply_tmul, hρ, TensorProduct.AlgebraTensorModule.rid_tmul,
      TensorProduct.AlgebraTensorModule.rid_tmul, mul_smul, smul_eq_C_mul (r := c)]
    simp only [mul_smul_comm]
    ring_nf

end TwistedAlexanderB

namespace AlgebraicTopology

variable {k : Type} [CommRing k] (z : Circle) (M : Rep.{0} k (FundamentalGroup Circle z)ᵐᵒᵖ)

/-- **The zeroth twisted homology of the circle, for the concatenation product.**  Let `M` be a
representation of the opposite of Mathlib's fundamental group of the circle, and `a` the class
of winding number `1`.  If the module of `M` is free of rank one and `a` acts as multiplication
by `u`, the zeroth homology of the circle twisted by `M`, carried to Mathlib's group along
`g ↦ g⁻¹`, is `k / (u - 1)`. -/
theorem nonempty_quotientSpan_linearEquiv_circleTwistedHomologyZero_op
    (a : (FundamentalGroup Circle z)ᵐᵒᵖ)
    (ha : Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1)
    (e : M.V ≃ₗ[k] k) (u : k) (h : ∀ x : M.V, e (M.ρ a x) = u * e x) :
    Nonempty ((k ⧸ Ideal.span {u - 1}) ≃ₗ[k]
      ((universalCoverChains k Circle z).coinvariantsTensorObj
        (Rep.res (MulEquiv.inv' (FundamentalGroup Circle z)).toMonoidHom M)).homology 0) := by
  set w : k := e (M.ρ a⁻¹ (e.symm 1)) with hw
  have huw : u * w = 1 := by
    rw [hw, ← h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, e.apply_symm_apply]
  have h' : ∀ x : M.V, e (M.ρ a⁻¹ x) = w * e x := fun x => by
    have h1 : u * e (M.ρ a⁻¹ x) = e x := by
      rw [← h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    calc e (M.ρ a⁻¹ x) = w * (u * e (M.ρ a⁻¹ x)) := by
          rw [← mul_assoc, mul_comm w u, huw, one_mul]
      _ = w * e x := by rw [h1]
  have hI : Ideal.span {w - 1} = Ideal.span {u - 1} := by
    have hwu : w - 1 = (-w) * (u - 1) := by
      calc w - 1 = w - u * w := by rw [huw]
        _ = (-w) * (u - 1) := by ring
    rw [hwu]
    exact Ideal.span_singleton_mul_left_unit
      (IsUnit.neg (IsUnit.of_mul_eq_one u (by rw [mul_comm]; exact huw))) _
  have hg : MulEquiv.inv' (FundamentalGroup Circle z) (Circle.positiveGenerator z) = a⁻¹ := by
    rw [← Circle.eq_positiveGenerator ha]
    rfl
  have E := quotientSpanEquivCircleTwistedHomologyZero z
    (Rep.res (MulEquiv.inv' (FundamentalGroup Circle z)).toMonoidHom M) e w (fun x => by
      change e (M.ρ (MulEquiv.inv' (FundamentalGroup Circle z) (Circle.positiveGenerator z)) x) = _
      rw [hg]
      exact h' x)
  exact ⟨(Submodule.quotEquivOfEq _ _ hI.symm).trans E⟩

end AlgebraicTopology

/-- For every unit `c` of a commutative ring `R` there are, on the opposite of Mathlib's
fundamental group of the circle, a class `a` of winding number `1`, a homomorphism `φ` to the
integers with `φ(a) = 1`, the winding number, and a representation on `R` in which `a` acts as
multiplication by `c`. -/
theorem Circle.exists_op_windingClass_hom_representation {R : Type} [CommRing R] (z : Circle)
    (c : Rˣ) :
    ∃ (a : (FundamentalGroup Circle z)ᵐᵒᵖ)
      (φ : (FundamentalGroup Circle z)ᵐᵒᵖ →* Multiplicative ℤ)
      (α : Representation R (FundamentalGroup Circle z)ᵐᵒᵖ R),
      Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1 ∧
      φ a = Multiplicative.ofAdd 1 ∧ ∀ v : R, α a v = (c : R) * v := by
  have hg := Circle.fundamentalGroupEquiv_positiveGenerator z
  let φ : (FundamentalGroup Circle z)ᵐᵒᵖ →* Multiplicative ℤ :=
    MonoidHom.fromOpposite (Circle.fundamentalGroupEquiv z).toMonoidHom
      (fun _ _ => Commute.all _ _)
  have hφ : φ (MulOpposite.op (Circle.positiveGenerator z)) = Multiplicative.ofAdd 1 := hg
  refine ⟨MulOpposite.op (Circle.positiveGenerator z), φ,
    ((Algebra.lmul R R).toMonoidHom.comp ((Units.coeHom R).comp (zpowersHom Rˣ c))).comp φ, hg,
    hφ, fun v => ?_⟩
  change (Algebra.lmul R R).toMonoidHom ((Units.coeHom R) (zpowersHom Rˣ c
    (φ (MulOpposite.op (Circle.positiveGenerator z))))) v = _
  rw [hφ]
  simp

/-- For a simply connected space `F`, the opposite of Mathlib's fundamental group of `S¹ × F`
is generated by one element `a`, and it has a homomorphism `φ` to the integers with
`φ(a) = 1`. -/
theorem AlgebraicTopology.exists_op_generator_and_hom_fundamentalGroup_circle_prod (F : Type)
    [TopologicalSpace F] [SimplyConnectedSpace F] (x₀ : Circle × F) :
    ∃ (a : (FundamentalGroup (Circle × F) x₀)ᵐᵒᵖ)
      (φ : (FundamentalGroup (Circle × F) x₀)ᵐᵒᵖ →* Multiplicative ℤ),
      (∀ g, g ∈ Subgroup.zpowers a) ∧ φ a = Multiplicative.ofAdd 1 := by
  obtain ⟨z, φ, hz, hφ⟩ :=
    AlgebraicTopology.exists_generator_and_hom_fundamentalGroup_circle_prod F x₀
  refine ⟨MulEquiv.inv' _ z, φ.comp (MulEquiv.inv' (FundamentalGroup (Circle × F) x₀)).symm,
    (MulEquiv.inv' (FundamentalGroup (Circle × F) x₀)).symm.forall_mem_zpowers_symm hz, ?_⟩
  change φ ((MulEquiv.inv' (FundamentalGroup (Circle × F) x₀)).symm (MulEquiv.inv' _ z)) = _
  rw [MulEquiv.symm_apply_apply, hφ]
