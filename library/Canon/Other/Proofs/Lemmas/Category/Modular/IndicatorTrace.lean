import Canon.Other.Proofs.Lemmas.Category.Braided.CyclicBraidPower
import Canon.Other.Proofs.Lemmas.Category.Modular.FSFormula
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
import Canon.Other.Proofs.Lemmas.Category.Modular.UnitHomTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StateSpace

/-!
# The traces of the cyclic braids as Frobenius–Schur indicators

In a category with invertible S-matrix the cyclic braid on `n` copies of an object gives an
endomorphism of order dividing `n` of the morphisms from the unit to their product. Its trace is
expressed by twists, dimensions and multiplicities, as is the dimension of that space by the
characters of the fusion rules.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [IsFusionCategory k C]
  [Finite (SimpleClass C)] in
/-- The cyclic braid on `n` factors acts with order dividing `n` on morphisms from the unit. -/
theorem rightComp_cyclicBraid_pow (X : C) (m : ℕ) :
    Linear.rightComp k (𝟙_ C) (cyclicBraid X m) ^ (m + 1) = 1 := by
  have hpow : ∀ p : ℕ, Linear.rightComp k (𝟙_ C) (cyclicBraid X m) ^ p =
      Linear.rightComp k (𝟙_ C)
        ((End.of (cyclicBraid X m) ^ p : End (X ⊗ tensorPow X m))) := by
    intro p
    induction p with
    | zero => exact LinearMap.ext fun f => by simp
    | succ p ih =>
      rw [pow_succ', ih, pow_succ', End.mul_def]
      exact LinearMap.ext fun f => by simp [Module.End.mul_apply]
  rw [hpow, cyclicBraid_pow_self]
  refine LinearMap.ext fun f => ?_
  change f ≫ (RibbonCategory.twist _).hom = f
  rw [RibbonCategory.twist_naturality, RibbonCategory.twist_tensorUnit]
  simp

/-- The trace of the cyclic braid on morphisms from the unit, by twists, dimensions and
multiplicities: the formula for the Frobenius–Schur indicators. -/
theorem sphericalDim_mul_trace_cyclicBraid (hS : IsUnit (sMatrix k C)) (X : C) (m : ℕ) :
    sphericalDim k C * LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (cyclicBraid X m)) =
      ∑ i : SimpleClass C, ∑ j : SimpleClass C, qdim k i.rep * qdim k j.rep *
        (multiplicity k (i.rep ⊗ X) j : k) * twistScalar k j.rep ^ (m + 1) *
          (twistScalar k i.rep ^ (m + 1))⁻¹ := by
  rw [sphericalDim_mul_trace_rightComp hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [endScalar_catTrace_cyclicBraid, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The indicators summed against the dimensions are the product of the two sums of powers of
twists, weighted by squared dimensions. -/
theorem sum_qdim_mul_trace_cyclicBraid [CharZero k] (hS : IsUnit (sMatrix k C)) (m : ℕ) :
    sphericalDim k C * ∑ X : SimpleClass C, qdim k X.rep *
        LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (cyclicBraid X.rep m)) =
      ∑ i : SimpleClass C, ∑ j : SimpleClass C, qdim k i.rep ^ 2 * qdim k j.rep ^ 2 *
        (twistScalar k j.rep ^ (m + 1) * (twistScalar k i.rep ^ (m + 1))⁻¹) := by
  simp only [Finset.mul_sum, mul_left_comm (sphericalDim k C),
    sphericalDim_mul_trace_cyclicBraid hS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc _ = (∑ X : SimpleClass C, (multiplicity k (i.rep ⊗ X.rep) j : k) * qdim k X.rep) *
        (qdim k i.rep * qdim k j.rep *
          (twistScalar k j.rep ^ (m + 1) * (twistScalar k i.rep ^ (m + 1))⁻¹)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun X _ => by ring
    _ = _ := by rw [sum_multiplicity_mul_qdim]; ring

/-- When all twists have `n`-th power `1` the trace of the cyclic braid on `n` factors is the
dimension. -/
theorem trace_cyclicBraid_eq_qdim (hS : IsUnit (sMatrix k C)) {m : ℕ}
    (hθ : ∀ s : SimpleClass C, twistScalar k s.rep ^ (m + 1) = 1) (X : C) :
    LinearMap.trace k _ (Linear.rightComp k (𝟙_ C) (cyclicBraid X m)) = qdim k X := by
  refine mul_left_cancel₀ (sphericalDim_ne_zero_of_isUnit_sMatrix hS) ?_
  rw [sphericalDim_mul_trace_cyclicBraid hS,
    show sphericalDim k C = ∑ i : SimpleClass C, qdim k i.rep ^ 2 from
      sphericalDim_eq_globalDim.trans globalDim_eq_sum_qdim_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hθ, inv_one, mul_one]
  rw [sq, mul_assoc (qdim k i.rep) (qdim k i.rep), ← qdim_tensor,
    qdim_eq_sum_multiplicity (i.rep ⊗ X), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The dimension of the morphisms from the unit to a power of a simple object, by the characters
of the fusion rules. -/
theorem finrank_hom_unit_tensorPow_mul_sphericalDim (hS : IsUnit (sMatrix k C))
    (X : SimpleClass C) (m : ℕ) :
    (Module.finrank k (𝟙_ C ⟶ X.rep ⊗ tensorPow X.rep m) : k) * sphericalDim k C =
      ∑ r : SimpleClass C, qdim k r.rep ^ 2 * (sMatrix k C r X / qdim k r.rep) ^ (m + 1) := by
  rw [sphericalDim_eq_globalDim, finrank_hom_unit_mul_globalDim hS]
  refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
  rw [loopScalar_tensor, loopScalar_tensorPow, ← pow_succ']
  refine congrArg (· ^ (m + 1)) (eq_div_of_mul_eq (qdim_simple_ne_zero r.rep) ?_)
  exact (hopfLinkScalar_eq_loopScalar_mul r.rep X.rep).symm

end Canon
