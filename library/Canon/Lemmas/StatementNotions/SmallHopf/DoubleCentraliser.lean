/-
Matrices that commute with the maps out of a faithful representation.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Matrices
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.HopfImage

/-!
# Double centralisers over Hopf algebras

A finite-dimensional Hopf algebra is a Frobenius algebra, so the maps out of a faithful
representation generate every representation.  Matrices that commute with these maps are the values
of one element of the Hopf algebra.

## Main results

* `StatementNotions.SmallHopf.exists_forall_map_eq`: the element.
-/

open TensorProduct ChainFactorization

universe w

noncomputable section

namespace StatementNotions.SmallHopf

section Linear

variable {k : Type*} [CommRing k] {V W A : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Ring A] [Algebra k A]

/-- Intertwined matrices on a vector. -/
theorem rTensor_applyMatrix_eq {F : V →ₗ[k] W} {m : Module.End k V ⊗[k] A}
    {m' : Module.End k W ⊗[k] A} (h : EndIntertwines F m m') (v : V) :
    F.rTensor A (applyMatrix m v) = applyMatrix m' (F v) := by
  have h₁ : ∀ m : Module.End k V ⊗[k] A, (LinearMap.applyₗ v).rTensor A (afterMap A F m) =
      F.rTensor A (applyMatrix m v) := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have h₂ : ∀ m' : Module.End k W ⊗[k] A, (LinearMap.applyₗ v).rTensor A (beforeMap A F m') =
      applyMatrix m' (F v) := fun m' => by
    induction m' using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [← h₁, ← h₂, h]

end Linear

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- **Double centraliser**: matrices that commute with the maps out of one faithful
representation of a finite-dimensional Hopf algebra are the values of one element. -/
theorem exists_forall_map_eq [Module.Finite k H] {P B : Type*} [AddCommGroup P] [Module k P]
    [Module.Finite k P] [Ring B] [Algebra k B] (ρ : H →ₐ[k] Module.End k P)
    (hρ : Function.Injective ρ) (Y : Module.End k P ⊗[k] B) :
    ∃ m : H ⊗[k] B, ∀ (W : Type w) [AddCommGroup W] [Module k W] [Module.Finite k W]
      (σ : H →ₐ[k] Module.End k W) (Z : Module.End k W ⊗[k] B),
      (∀ f : P →ₗ[k] W, (∀ a, f ∘ₗ ρ a = σ a ∘ₗ f) → EndIntertwines f Y Z) →
        Algebra.TensorProduct.map σ (AlgHom.id k B) m = Z := by
  obtain ⟨φ, hφ0, hφ⟩ := Hopf.exists_rightIntegralOn_ne_zero (k := k) (H := H)
  obtain ⟨n, f, p, hf, hsum⟩ := SmallImage.exists_sum_apply_eq_of_bijective ρ hρ φ
    (Hopf.mulRight_apply_bijective hφ0 hφ) (Algebra.lmul k H) 1
  refine ⟨∑ i, (f i).rTensor B (applyMatrix Y (p i)), fun W _ _ _ σ Z h => ?_⟩
  refine matrix_ext_apply fun w => ?_
  have h1 : ∀ m : H ⊗[k] B, applyMatrix (Algebra.TensorProduct.map σ (AlgHom.id k B) m) w =
      (σ.toLinearMap.flip w).rTensor B m := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have h2 : ∀ i, (σ.toLinearMap.flip w).rTensor B ((f i).rTensor B (applyMatrix Y (p i))) =
      applyMatrix Z (σ (f i (p i)) w) := fun i => by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    refine rTensor_applyMatrix_eq (h _ fun a => LinearMap.ext fun x => ?_) (p i)
    have h3 : f i (ρ a x) = a * f i x := LinearMap.congr_fun (hf i a) x
    change σ (f i (ρ a x)) w = σ a (σ (f i x) w)
    rw [h3, map_mul, Module.End.mul_apply]
  rw [h1, map_sum, Finset.sum_congr rfl fun i _ => h2 i, ← map_sum, ← LinearMap.sum_apply,
    ← map_sum, hsum, map_one]
  rfl

end StatementNotions.SmallHopf
