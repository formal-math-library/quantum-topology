/-
The commutation rule of Jordan's algebra of differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.OfRibbonElement

/-!
# The commutation rule of `D_U`

For an R-matrix in `U ⊗ U` the rule for moving `U` past the reflection equation algebra in Jordan's
algebra `D_U` is a finite sum (`DiffOp.ofU_mul_coefficient`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion.DiffOp

open OfRibbonElement

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- The rule for moving `x` in `U` past `a` in `A` in the form of the source, for
`R = ∑ r⁺ᵢ ⊗ r⁻ᵢ` in `U ⊗ U`: `x a = ∑ ((x₍₁₎ ⊗ S(r⁺ⱼ) r⁺ᵢ) ▷ a) r⁻ⱼ x₍₂₎ r⁻ᵢ`. Here `a f w` is the
matrix coefficient of `f` and `w`, which `y ⊗ z` takes to that of `f ∘ S(y)` and `z w`. -/
theorem ofU_mul_coefficient {R : U ⊗[k] U} {ν : U} (hν : IsRibbonElement k R ν)
    [(ofRibbonElement hν).LOperators] {ι κ : Type*} (s : Finset ι) (p q : ι → U)
    (hR : R = ∑ i ∈ s, p i ⊗ₜ[k] q i) (W : FDRep k U) (f : Module.Dual k W.V) (w : W.V) (x : U)
    (t : Finset κ) (x₁ x₂ : κ → U) (hx : Coalgebra.comul x = ∑ c ∈ t, x₁ c ⊗ₜ[k] x₂ c) :
    let a (g : Module.Dual k W.V) (z : W.V) : (ofRibbonElement hν).DiffOp :=
      entry _ (g ∘ₗ LinearMap.applyₗ z) (matA _ W trivial)
    ofU _ x * a f w = ∑ c ∈ t, ∑ j ∈ s, ∑ i ∈ s,
      a (f ∘ₗ W.ρ (HopfAlgebra.antipode k (x₁ c)))
          (W.ρ (HopfAlgebra.antipode k (p j) * p i) w) *
        ofU _ (q j * x₂ c * q i) := by
  intro a
  have entry_mul (S T : Module.End k W.V) (X : Module.End k W.V ⊗[k] (ofRibbonElement hν).DiffOp)
      (d e : (ofRibbonElement hν).DiffOp) :
      entry _ (f ∘ₗ LinearMap.applyₗ w) (S ⊗ₜ[k] d * X * T ⊗ₜ[k] e) =
        d * entry _ ((f ∘ₗ S) ∘ₗ LinearMap.applyₗ (T w)) X * e := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
    | tmul g z => simp [entry, mul_assoc]
  have hL : ((ofRibbonElement hν).lPlus W trivial).val = leg W R :=
    ((LOperators.eq_lPlus_iff (𝓡 := ofRibbonElement hν) W trivial (leg W R)).2
      fun V _ => actOn_leg W V R).symm
  have hL' : (((ofRibbonElement hν).lPlus W trivial)⁻¹).val =
      leg W ((HopfAlgebra.antipode k).rTensor U R) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hL, ← map_mul, hν.mul_antipode_rTensor, map_one]
  have h := congrArg (entry _ (f ∘ₗ LinearMap.applyₗ w))
    (projMatrix_eq_of_rel (ofRibbonElement hν) fun ω =>
      Or.inr (Or.inr (Or.inr (Or.inr ⟨W, trivial, x, ω, rfl, rfl⟩))))
  have hl : projMatrix (ofRibbonElement hν) W.V
      (((1 : Module.End k W.V) ⊗ₜ[k] generatorU _ x) * generatorMatrix _ W trivial) =
      (1 : Module.End k W.V) ⊗ₜ[k] ofU _ x * matA _ W trivial *
        (1 : Module.End k W.V) ⊗ₜ[k] 1 := by
    rw [map_mul, ← Algebra.TensorProduct.one_def, mul_one]
    rfl
  rw [hl, entry_mul, mul_one] at h
  refine h.trans ?_
  rw [hx, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : projMatrix (ofRibbonElement hν) W.V
      (moveRight (ofRibbonElement hν) W trivial (x₁ c ⊗ₜ[k] x₂ c)) =
        ∑ j ∈ s, ∑ i ∈ s,
          W.ρ (HopfAlgebra.antipode k (x₁ c)) ⊗ₜ[k] 1 * matA _ W trivial *
            W.ρ (HopfAlgebra.antipode k (p j) * p i) ⊗ₜ[k]
              ofU _ (q j * x₂ c * q i) := by
    have eU : ∀ t : U ⊗[k] U, projMatrix (ofRibbonElement hν) W.V
        ((generatorU _).lTensor _ (leg W t)) =
        Algebra.TensorProduct.map W.ρ (ofU _) t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => rfl
    have hm : ((((ofRibbonElement hν).lPlus W trivial)⁻¹).val *
        ((1 : Module.End k W.V) ⊗ₜ[k] x₂ c * ((ofRibbonElement hν).lPlus W trivial).val)) =
        leg W (∑ j ∈ s, ∑ i ∈ s,
          (HopfAlgebra.antipode k (p j) * p i) ⊗ₜ[k] (q j * x₂ c * q i)) := by
      have h1 : (1 : Module.End k W.V) ⊗ₜ[k] x₂ c = leg W (1 ⊗ₜ[k] x₂ c) := by
        simp [leg]
      rw [hL, hL', h1, ← map_mul, ← map_mul, hR, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_assoc]
    simp only [moveRight, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, TensorProduct.mk_apply, hm, map_mul, eU, map_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) ?_
    · change _ ⊗ₜ[k] proj _ 1 = _
      rw [map_one]
      rfl
    · rw [Algebra.TensorProduct.map_tmul, map_mul, map_mul, map_mul]
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_mul, one_mul]

end Hopf.RibbonCompletion.DiffOp
