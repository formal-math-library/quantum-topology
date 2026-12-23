import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.Separation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Flip
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Functionals that see the layer

An element of `R(ν) ⊗ R(ν')` is seen by the maps that send `a ⊗ b` to the value of a functional at
an entry of `b` times an entry of `a`, flipped, in cyclotomic quotients of high order at `0` and at
`1`. These are the values that a tensor product of two lowest representations takes on the layer.

## Main definitions

* `Canon.KLR.sizeIncl`: `R(ν)` among the algebras of its number of strands.

## Main statements

* `Canon.CategorifiedQuantumGroup.exists_forall_layer_eq_zero_of_functionals`: the separation.
-/

noncomputable section

open TensorProduct

namespace Canon

universe u v

variable {I : Type u} {k : Type v} [Field k] {D : CartanDatum I} {P : KLRParameters D k}

/-- An element of a tensor product that every functional on the second factor kills is zero. -/
lemma eq_zero_of_forall_rid_lTensor {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W']
    [Module k W'] {w : W ⊗[k] W'}
    (h : ∀ l : W' →ₗ[k] k, TensorProduct.rid k W (l.lTensor W w) = 0) : w = 0 := by
  classical
  let b := Module.Free.chooseBasis k W'
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine Eq.trans ?_ (h (b.coord i))
  have e : Finsupp.lapply i ∘ₗ (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap =
      (TensorProduct.rid k W).toLinearMap ∘ₗ (b.coord i).lTensor W :=
    TensorProduct.ext' fun x y => by simp
  exact LinearMap.congr_fun e w

namespace KLR

open scoped Classical

variable (P) in
/-- `R(ν)` as the factor of weight `ν` of the algebra of its number of strands. -/
def sizeIncl (ν : I →₀ ℕ) : KLRAlgebra P ν →ₗ[k] SizeAlgebra P (size ν) :=
  LinearMap.single k (fun w : SizeWeight I (size ν) => KLRAlgebra P w.1) ⟨ν, rfl⟩

lemma sizeIncl_apply (ν : I →₀ ℕ) (a : KLRAlgebra P ν) :
    sizeIncl P ν a =
      Pi.single (M := fun w : SizeWeight I (size ν) => KLRAlgebra P w.1) ⟨ν, rfl⟩ a :=
  rfl

lemma sizeIncl_injective (ν : I →₀ ℕ) : Function.Injective (sizeIncl P ν) :=
  fun x y h => by
    rw [sizeIncl_apply, sizeIncl_apply] at h
    exact Pi.single_injective (⟨ν, rfl⟩ : SizeWeight I (size ν)) h

end KLR

namespace CategorifiedQuantumGroup

open KLR SizeAlgebra

open scoped Classical

variable [Fintype I]

omit [Fintype I] in
/-- If every functional on the second factor kills every pair of entries of `z`, the images of `z`
in the two quotients vanish. -/
theorem map_eq_zero_of_functionals {ν ν' : I →₀ ℕ} {W W' : Type*} [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] (θ : KLRAlgebra P ν →ₗ[k] W) (θ' : KLRAlgebra P ν' →ₗ[k] W')
    {z : LayerAlgebra P ν ν'}
    (h : ∀ (s t : Seq ν) (s' t' : Seq ν') (l : W' →ₗ[k] k),
      TensorProduct.lift (LinearMap.mk₂ k
        (fun a b => l (θ' (e P s' * b * e P t')) • θ (e P s * a * e P t))
        (fun a a' b => by simp [mul_add, add_mul])
        (fun c a b => by simp [smul_comm c])
        (fun a b b' => by simp [mul_add, add_mul, add_smul])
        (fun c a b => by simp [mul_smul])) z = 0) :
    TensorProduct.map θ θ' z = 0 := by
  let cut {μ : I →₀ ℕ} (s t : Seq μ) : KLRAlgebra P μ →ₗ[k] KLRAlgebra P μ :=
    LinearMap.mulRight k (e P t) ∘ₗ LinearMap.mulLeft k (e P s)
  have hsum : ∀ μ : I →₀ ℕ, ∑ p : Seq μ × Seq μ, cut p.1 p.2 = LinearMap.id := fun μ =>
    LinearMap.ext fun a => by
      simp only [cut, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, LinearMap.id_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul, sum_e, mul_one, one_mul]
  have hz : ∀ (p : Seq ν × Seq ν) (q : Seq ν' × Seq ν'),
      TensorProduct.map (θ ∘ₗ cut p.1 p.2) (θ' ∘ₗ cut q.1 q.2) z = 0 := by
    intro p q
    refine eq_zero_of_forall_rid_lTensor fun l => ?_
    refine Eq.trans ?_ (h p.1 p.2 q.1 q.2 l)
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
    refine LinearMap.congr_fun (f := (TensorProduct.rid k W).toLinearMap ∘ₗ _)
      (TensorProduct.ext' fun a b => ?_) z
    simp [cut]
  have hθ : θ = ∑ p : Seq ν × Seq ν, θ ∘ₗ cut p.1 p.2 := by
    exact LinearMap.ext fun a => by simp [← map_sum, ← LinearMap.sum_apply, hsum]
  have hθ' : θ' = ∑ q : Seq ν' × Seq ν', θ' ∘ₗ cut q.1 q.2 := by
    exact LinearMap.ext fun a => by simp [← map_sum, ← LinearMap.sum_apply, hsum]
  rw [hθ, hθ', ← TensorProduct.mapBilinear_apply, map_sum]
  simp only [LinearMap.sum_apply, map_sum, TensorProduct.mapBilinear_apply]
  exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => hz p q

/-- Quotients of high order at `0` and at `1` and the functionals on their entries see the layer
in degrees at most `d`. -/
theorem exists_forall_layer_eq_zero_of_functionals (ν ν' : I →₀ ℕ) (d : ℤ) :
    ∃ N : ℕ, ∀ a a' : I → Polynomial k,
      (∀ i, Polynomial.X ^ N ∣ a i) → (∀ i, (Polynomial.X - 1) ^ N ∣ a' i) →
      ∀ z ∈ ⨆ e ≤ d, layerPiece P ν ν' e,
        (∀ (s t : Seq ν) (s' t' : Seq ν') (l : CyclotomicAlgebra P (size ν') a' →ₗ[k] k),
          TensorProduct.lift (LinearMap.mk₂ k
            (fun x y => l (cyclotomicMk P (size ν') a' (sizeIncl P ν' (e P s' * y * e P t'))) •
              cyclotomicMk P (size ν) a (sizeIncl P ν (KLR.flip P ν (e P s * x * e P t))))
            (fun x x' y => by simp [mul_add, add_mul])
            (fun c x y => by simp [smul_comm c])
            (fun x y y' => by simp [mul_add, add_mul, add_smul])
            (fun c x y => by simp [mul_smul])) z = 0) → z = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_layer_eq_zero (P := P) ν ν' d 0 1
    (sizeIncl P ν ∘ₗ (KLR.flip P ν).toLinearMap)
    ((sizeIncl_injective ν).comp (flip_injective P)) (sizeIncl P ν') (sizeIncl_injective ν')
  exact ⟨N, fun a a' ha ha' z hz h => hN a a' (by simpa using ha) (by simpa using ha') z hz
    (map_eq_zero_of_functionals _ _ h)⟩

end CategorifiedQuantumGroup

end Canon

end
