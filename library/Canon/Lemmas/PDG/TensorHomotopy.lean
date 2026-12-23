import Canon.Lemmas.PDG.Homotopy
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Homotopies and tensor products of `p`-complexes

Tensoring with a `p`-complex takes homotopy sums to homotopy sums
(`PComplex.sum_homotopy_tensor_right`, `PComplex.sum_homotopy_tensor_left`).
-/

open Finset TensorProduct

namespace PComplex

variable {k M N V : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup V] [Module k V] {p : ℕ} (dM : M →ₗ[k] M) (dN : N →ₗ[k] N) (dV : V →ₗ[k] V)

/-- Tensoring a homotopy sum on the right by the identity of a `p`-complex gives the homotopy sum
of the tensored homotopy. -/
theorem sum_homotopy_tensor_right (hp : p.Prime) (hpk : (p : k) = 0) (h : M →ₗ[k] N) :
    LinearMap.rTensor V (∑ i ∈ range p, (dN ^ (p - 1 - i)).comp (h.comp (dM ^ i))) =
      ∑ i ∈ range p, ((dN.rTensor V + dV.lTensor N) ^ (p - 1 - i)).comp
        ((h.rTensor V).comp ((dM.rTensor V + dV.lTensor M) ^ i)) :=
  map_sum_homotopy dM dN hp hpk _ _ (LinearMap.rTensorHom V) (fun g => TensorProduct.ext' fun m v =>
    by simp) h

/-- Tensoring a homotopy sum on the left by the identity of a `p`-complex gives the homotopy sum
of the tensored homotopy. -/
theorem sum_homotopy_tensor_left (hp : p.Prime) (hpk : (p : k) = 0) (h : M →ₗ[k] N) :
    LinearMap.lTensor V (∑ i ∈ range p, (dN ^ (p - 1 - i)).comp (h.comp (dM ^ i))) =
      ∑ i ∈ range p, ((dV.rTensor N + dN.lTensor V) ^ (p - 1 - i)).comp
        ((h.lTensor V).comp ((dV.rTensor M + dM.lTensor V) ^ i)) :=
  map_sum_homotopy dM dN hp hpk _ _ (LinearMap.lTensorHom V) (fun g => TensorProduct.ext' fun v m =>
    by simp) h

variable {W : Type*} [AddCommGroup W] [Module k W] (dW : W →ₗ[k] W)

end PComplex
