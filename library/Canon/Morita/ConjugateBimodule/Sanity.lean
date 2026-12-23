/-
Tests for the conjugate of a bimodule between an algebra and its opposite: the two actions, the
conjugate of the conjugate, the rational `2 × 2` matrices with the right action through the
transpose (computed actions, the transpose as an isomorphism onto the conjugate, the identity
map failing to be one), the comparison with the flip of a bimodule, the maps between conjugates,
and a bimodule that is not isomorphic to its conjugate.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Rat
import Canon.Morita.Companion
import Canon.Morita.ConjugateBimodule
import Canon.Morita.Flip

namespace Morita.ConjugateBimoduleSanity

open MulOpposite Matrix Bimodule

/-- In the conjugate, `a` acts on the left as `aᵒᵖ` acted on the right, and `bᵒᵖ` acts on the
right as `b` acted on the left. -/
theorem conj_lsmul_rsmul (k A X : Type) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup X]
    [Module k X] (s : Bimodule k A Aᵐᵒᵖ X) (a b : A) (x : X) :
    s.conj.lsmul a (s.conj.rsmul (op (op b)) x) = s.rsmul (op (op a)) (s.lsmul b x) :=
  rfl

/-- The conjugate of the conjugate is the bimodule again. -/
theorem conj_conj (k A X : Type) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup X]
    [Module k X] (s : Bimodule k A Aᵐᵒᵖ X) : s.conj.conj = s :=
  rfl

/-- On the rational `2 × 2` matrices with `a · x · bᵒᵖ = a * x * bᵀ`, the conjugate has
`a ⋆ x ⋆ bᵒᵖ = b * x * aᵀ`. -/
theorem conj_transpose (a b x : Matrix (Fin 2) (Fin 2) ℚ) :
    ((regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).restrict (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (AlgHom.op (transposeAlgEquiv (Fin 2) ℚ ℚ).symm.toAlgHom)).conj.lsmul a
      (((regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).restrict (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (AlgHom.op (transposeAlgEquiv (Fin 2) ℚ ℚ).symm.toAlgHom)).conj.rsmul (op (op b)) x) =
      b * x * aᵀ :=
  rfl

/-- On the rational `2 × 2` matrices with `a · x · bᵒᵖ = a * x * bᵀ`, the matrix unit `E₁₂`
acts on the unit matrix of the conjugate by `E₁₂ ⋆ 1 = E₂₁`. -/
theorem conj_transpose_lsmul_one :
    ((regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).restrict (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (AlgHom.op (transposeAlgEquiv (Fin 2) ℚ ℚ).symm.toAlgHom)).conj.lsmul !![0, 1; 0, 0] 1 =
      !![0, 0; 1, 0] := by
  show (1 : Matrix (Fin 2) (Fin 2) ℚ) * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ =
    !![0, 0; 1, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- On the rational `2 × 2` matrices with `a · x · bᵒᵖ = a * x * bᵀ`, the transpose is an
isomorphism of bimodules onto the conjugate. -/
theorem isHom_conj_transpose :
    IsHom
      ((regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).restrict (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (AlgHom.op (transposeAlgEquiv (Fin 2) ℚ ℚ).symm.toAlgHom))
      ((regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).restrict (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (AlgHom.op (transposeAlgEquiv (Fin 2) ℚ ℚ).symm.toAlgHom)).conj
      (transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap :=
  ⟨fun a x => transpose_mul a x, fun b x => by
    show (x * (unop (unop b))ᵀ)ᵀ = unop (unop b) * xᵀ
    rw [transpose_mul, transpose_transpose]⟩

/-- On the rational `2 × 2` matrices with `a · x · bᵒᵖ = a * x * bᵀ`, the identity map is not a
map of bimodules onto the conjugate. -/
theorem not_isHom_conj_id :
    ¬ IsHom
      ((regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).restrict (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (AlgHom.op (transposeAlgEquiv (Fin 2) ℚ ℚ).symm.toAlgHom))
      ((regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).restrict (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (AlgHom.op (transposeAlgEquiv (Fin 2) ℚ ℚ).symm.toAlgHom)).conj
      LinearMap.id := by
  intro h
  have h₁ : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * 1 =
      1 * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ := h.1 !![0, 1; 0, 0] 1
  have h₂ := congrFun (congrFun h₁ 0) 1
  simp at h₂

/-- The conjugate of an `(A, Aᵒᵖ)`-bimodule is its flip, an `(Aᵒᵖᵒᵖ, Aᵒᵖ)`-bimodule, with the
opposite of `Aᵒᵖ` read as `A`. -/
theorem conj_eq_flip_restrict (k A X : Type) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup X] [Module k X] (s : Bimodule k A Aᵐᵒᵖ X) :
    s.conj = s.flip.restrict (AlgEquiv.opOp k A).toAlgHom (AlgHom.id k Aᵐᵒᵖᵐᵒᵖ) :=
  rfl

/-- A linear map is a map of bimodules between the conjugates exactly when it is one between the
given bimodules: passing to the conjugates is a functor which changes no map. -/
theorem isHom_conj_iff {k A X Y : Type} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup X]
    [Module k X] [AddCommGroup Y] [Module k Y] (s : Bimodule k A Aᵐᵒᵖ X) (t : Bimodule k A Aᵐᵒᵖ Y)
    (f : X →ₗ[k] Y) : IsHom s.conj t.conj f ↔ IsHom s t f :=
  ⟨fun h => ⟨fun a => h.2 (op (op a)), fun b => h.1 b.unop.unop⟩,
    fun h => ⟨fun a => h.2 (op (op a)), fun b => h.1 b.unop.unop⟩⟩

/-- A bimodule that is not isomorphic to its conjugate: on the rational numbers let `(a, a')` in
`ℚ × ℚ` act on the left by `a` and on the right by `a'`. The only map of bimodules to the conjugate
is zero. -/
theorem exists_forall_isHom_conj_eq_zero :
    ∃ s : Bimodule ℚ (ℚ × ℚ) (ℚ × ℚ)ᵐᵒᵖ ℚ,
      (∀ a x, s.lsmul a x = a.1 * x) ∧ (∀ a x, s.rsmul (op (op a)) x = x * a.2) ∧
        ∀ f, IsHom s s.conj f → f = 0 := by
  refine ⟨(regular ℚ ℚ).restrict (AlgHom.fst ℚ ℚ ℚ)
    (AlgHom.op ((AlgHom.snd ℚ ℚ ℚ).comp (AlgEquiv.toOpposite ℚ (ℚ × ℚ)).symm.toAlgHom)),
    fun _ _ => rfl, fun _ _ => rfl, fun f hf => ?_⟩
  refine LinearMap.ext fun x => ?_
  have h : f (1 * x) = f x * 0 := hf.1 (1, 0) x
  rwa [one_mul, mul_zero] at h

end Morita.ConjugateBimoduleSanity
