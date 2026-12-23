/-
Logarithmic derivatives of matrices and the Lie algebra of the kernel of the characters.
-/
import Canon.AffineGroup.LieAlgebra
import Canon.ChainFactorization.ClassicalCharacterVariety
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Derivation.Basic

/-!
# Logarithmic derivatives of matrices

A point over a field `K` of a linear group over `k` is an invertible matrix `X`, and a derivation
`D` of `K` over `k` gives the element `X⁻¹ D(X)` of the Lie algebra `𝔤` over `K`.  The Lie algebra
`L` of the common kernel of the characters is an ideal of `𝔤` that conjugation by `X` preserves.

## Main definitions

* `StatementNotions.SurfaceRelations.extendScalars`, `extendLie`: matrices over a larger field.
* `StatementNotions.SurfaceRelations.logDerivative`: the map `D ↦ X⁻¹ D(X)`.
* `StatementNotions.SurfaceRelations.fixedPart`: the matrices that commute with two given ones.
* `StatementNotions.SurfaceRelations.IsTangentPair`: the laws of `𝔤` and `L`.
* `StatementNotions.SurfaceRelations.characterKernel`: the Lie algebra `L` of an affine group.
* `StatementNotions.SurfaceRelations.handleFunction`: functions of the two points of a handle.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {N : ℕ}

section Extension

variable {K : Type*} [Field K] (E : Type*) [Field E] [Algebra K E]

/-- The matrices over `E` spanned by a space of matrices over `K`. -/
def extendScalars (S : Submodule K (Matrix (Fin N) (Fin N) K)) :
    Submodule E (Matrix (Fin N) (Fin N) E) :=
  Submodule.span E ((fun m : Matrix (Fin N) (Fin N) K => m.map (algebraMap K E)) '' S)

/-- The Lie algebra over `E` spanned by a Lie algebra of matrices over `K`. -/
def extendLie (L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)) :
    LieSubalgebra E (Matrix (Fin N) (Fin N) E) :=
  { extendScalars E L.toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      change x ∈ extendScalars E L.toSubmodule at hx
      change y ∈ extendScalars E L.toSubmodule at hy
      change ⁅x, y⁆ ∈ extendScalars E L.toSubmodule
      refine Submodule.span_induction₂ (p := fun x y _ _ => ⁅x, y⁆ ∈ extendScalars E L.toSubmodule)
        ?_ (fun _ _ => ?_) (fun _ _ => ?_) (fun _ _ _ _ _ _ h h' => ?_) (fun _ _ _ _ _ _ h h' => ?_)
        (fun c _ _ _ _ h => ?_) (fun c _ _ _ _ h => ?_) hx hy
      · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine Submodule.subset_span ⟨⁅a, b⁆, L.lie_mem ha hb, ?_⟩
        simp [Ring.lie_def, Matrix.map_mul, Matrix.map_sub]
      · rw [zero_lie]
        exact zero_mem _
      · rw [lie_zero]
        exact zero_mem _
      · rw [add_lie]
        exact add_mem h h'
      · rw [lie_add]
        exact add_mem h h'
      · rw [smul_lie]
        exact Submodule.smul_mem _ c h
      · rw [lie_smul]
        exact Submodule.smul_mem _ c h }

end Extension

section Derivative

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The logarithmic derivative `D ↦ X⁻¹ D(X)` of an invertible matrix. -/
def logDerivative (X : GL (Fin N) K) : Derivation k K K →ₗ[K] Matrix (Fin N) (Fin N) K where
  toFun D := (X⁻¹).val * X.val.map D
  map_add' D D' := by
    rw [← mul_add]
    rfl
  map_smul' c D := by
    rw [RingHom.id_apply, ← Matrix.mul_smul]
    rfl

/-- The matrices of a space that commute with two invertible ones. -/
def fixedPart (L : Submodule K (Matrix (Fin N) (Fin N) K)) (X Y : GL (Fin N) K) :
    Submodule K (Matrix (Fin N) (Fin N) K) where
  carrier := {w | w ∈ L ∧ X.val * w = w * X.val ∧ Y.val * w = w * Y.val}
  add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1, by rw [mul_add, add_mul, ha.2.1, hb.2.1],
    by rw [mul_add, add_mul, ha.2.2, hb.2.2]⟩
  zero_mem' := by simp
  smul_mem' := fun c w hw => ⟨L.smul_mem c hw.1, by rw [Matrix.mul_smul, Matrix.smul_mul, hw.2.1],
    by rw [Matrix.mul_smul, Matrix.smul_mul, hw.2.2]⟩

variable (k) in
/-- The laws of the Lie algebra `𝔤` over `K` of a linear group over `k` and of an ideal `L`: the
derivations of `K` act on the entries of the matrices. -/
structure IsTangentPair (𝔤 : Submodule K (Matrix (Fin N) (Fin N) K))
    (L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)) : Prop where
  le : L.toSubmodule ≤ 𝔤
  lie_mem : ∀ x ∈ 𝔤, ∀ y ∈ L, ⁅x, y⁆ ∈ L
  map_mem : ∀ D : Derivation k K K, ∀ y ∈ L, (y.map D : Matrix (Fin N) (Fin N) K) ∈ L

end Derivative

section Hopf

variable (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The Lie algebra of the common kernel of the characters of an affine group. -/
def characterKernel : LieSubalgebra k (WithConv (H →ₗ[k] k)) where
  carrier := {δ | δ ∈ lieAlgebra k H ∧ ∀ χ : H, IsGroupLikeElem k χ → δ χ = 0}
  add_mem' := fun {δ δ'} h h' => ⟨add_mem h.1 h'.1, fun χ hχ => by
    change δ χ + δ' χ = 0
    rw [h.2 χ hχ, h'.2 χ hχ, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' := fun c δ h => ⟨(lieAlgebra k H).smul_mem c h.1, fun χ hχ => by
    change c * δ χ = 0
    rw [h.2 χ hχ, mul_zero]⟩
  lie_mem' := fun {δ δ'} h h' => ⟨(lieAlgebra k H).lie_mem h.1 h'.1, fun χ hχ => by
    change LinearMap.mul' k k (TensorProduct.map δ.ofConv δ'.ofConv (Coalgebra.comul χ)) -
      LinearMap.mul' k k (TensorProduct.map δ'.ofConv δ.ofConv (Coalgebra.comul χ)) = 0
    rw [hχ.comul_eq_tmul_self, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm, sub_self]⟩

end Hopf

/-- The function on `G ^ (2 g)` given by a function of the two points of the handle `n`. -/
def handleFunction {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ} (n : Fin g) :
    H ⊗[ℂ] H →ₐ[ℂ] FramedRing H g :=
  Algebra.TensorProduct.productMap (universalPoint H g (.inl n)).hom
    (universalPoint H g (.inr n)).hom

end StatementNotions.SurfaceRelations

end
