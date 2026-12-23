import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Convolution of linear maps on a comodule

The linear maps from a coalgebra to an algebra are a ring under convolution, and they act from the
right on the linear maps from a comodule to the algebra.

## Main definitions

* `RightComodule.conv`: the convolution.

## Main results

* `RightComodule.conv_conv`: it is an action.
-/

noncomputable section

open TensorProduct Coalgebra WithConv

namespace RightComodule

variable {k K A R : Type*} [CommRing k] [CommRing K] [Bialgebra k K] [CommRing A] [Algebra k A]
  [CommRing R] [Algebra k R] (P : RightComodule k K A)

/-- The convolution of a linear map on a comodule with a linear map on the coalgebra. -/
def conv (u : A →ₗ[k] R) (v : K →ₗ[k] R) : A →ₗ[k] R :=
  LinearMap.mul' k R ∘ₗ TensorProduct.map u v ∘ₗ P.coact

/-- Convolution is additive. -/
theorem conv_add (u : A →ₗ[k] R) (v w : K →ₗ[k] R) :
    P.conv u (v + w) = P.conv u v + P.conv u w := by
  rw [conv, TensorProduct.map_add_right, LinearMap.add_comp, LinearMap.comp_add]
  rfl

/-- Convolution is associative. -/
theorem conv_conv (u : A →ₗ[k] R) (v w : K →ₗ[k] R) :
    P.conv (P.conv u v) w = P.conv u (toConv v * toConv w).ofConv := by
  have key (t : (A ⊗[k] K) ⊗[k] K) :
      LinearMap.mul' k R (TensorProduct.map (LinearMap.mul' k R ∘ₗ TensorProduct.map u v) w t) =
        LinearMap.mul' k R (TensorProduct.map u (LinearMap.mul' k R ∘ₗ TensorProduct.map v w)
          (TensorProduct.assoc k A K K t)) := by
    induction t with
    | zero => simp
    | add t t' h h' => simp only [map_add, h, h']
    | tmul z c =>
    induction z with
    | zero => simp
    | add t t' h h' => simp only [add_tmul, map_add, h, h']
    | tmul a b => simp [mul_assoc]
  refine LinearMap.ext fun a ↦ ?_
  have h := key (P.coact.rTensor K (P.coact a))
  rw [show TensorProduct.assoc k A K K (P.coact.rTensor K (P.coact a)) =
    (comul (R := k)).lTensor A (P.coact a) from LinearMap.congr_fun P.coassoc a] at h
  rw [LinearMap.lTensor, LinearMap.rTensor, TensorProduct.map_map, TensorProduct.map_map,
    LinearMap.comp_id, LinearMap.comp_id] at h
  exact h

/-- Algebra maps preserve convolutions. -/
theorem comp_conv {S : Type*} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : A →ₗ[k] R)
    (v : K →ₗ[k] R) :
    f.toLinearMap ∘ₗ P.conv u v = P.conv (f.toLinearMap ∘ₗ u) (f.toLinearMap ∘ₗ v) := by
  refine LinearMap.ext fun a ↦ ?_
  simp only [conv, LinearMap.comp_apply]
  induction P.coact a with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h']
  | tmul a b => simp

/-- The convolution of maps into the two factors of a tensor product. -/
theorem conv_includeLeft_includeRight {R' : Type*} [CommRing R'] [Algebra k R'] (u : A →ₗ[k] R)
    (v : K →ₗ[k] R') :
    P.conv ((Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R').toLinearMap ∘ₗ u)
        ((Algebra.TensorProduct.includeRight : R' →ₐ[k] R ⊗[k] R').toLinearMap ∘ₗ v) =
      TensorProduct.map u v ∘ₗ P.coact := by
  refine LinearMap.ext fun a ↦ ?_
  simp only [conv, LinearMap.comp_apply]
  induction P.coact a with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h']
  | tmul a b => simp

end RightComodule

end
