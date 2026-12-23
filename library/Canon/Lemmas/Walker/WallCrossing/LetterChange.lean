/-
The change of the letters of a surface group has determinant one.
-/
import Canon.Lemmas.Walker.Marking.FormInvariance
import Canon.Lemmas.Walker.Perturbation.Clean
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The determinant of a change of letters

Two families of standard generators of a surface group that define the same fundamental class
differ, on first homology, by a symplectic matrix.  So the change has determinant one.

## Main result

* `ComparisonTheorems.Walker.HandleCurve.IsPositive.exists_det_eq_one`
-/

open Matrix SU2Rep WittenVolume

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ : Type*} [Group Γ] {a b : Fin g → Γ}

/-- **The change of the letters has determinant one**: the values of a homomorphism to the real
numbers on the generators of a positive curve are those on `a`, `b`, times a matrix of determinant
one. -/
theorem HandleCurve.IsPositive.exists_det_eq_one {T : HandleCurve Γ g} (hT : T.IsPositive a b)
    (hab : IsStandardGenerators a b) : ∃ A : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ, A.det = 1 ∧
      ∀ (w : Additive Γ →+ ℝ) p, w (.ofMul (standardTuple T.a T.b p)) =
        ∑ q, A p q * w (.ofMul (standardTuple a b q)) := by
  have hφ : ∀ q : Fin g × Fin 2, ∃ φ : Additive Γ →+ ℝ, ∀ p,
      φ (.ofMul (standardTuple a b p)) = if p = q then 1 else 0 := fun q => by
    obtain ⟨φ, hφ⟩ := hab.exists_hom_of_relator (H := Multiplicative ℝ)
      (x := fun p => .ofAdd (if p = q then 1 else 0))
      (commutatorProd_eq_one_of_commute _ _ (fun _ => mul_comm _ _) g)
    exact ⟨φ.toAdditiveLeft, fun p => congrArg Multiplicative.toAdd (congrFun hφ p)⟩
  choose φ hφ using hφ
  let e : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
    ((Equiv.prodComm _ _).trans ((finTwoEquiv.prodCongr (Equiv.refl _)).trans
      (Equiv.boolProdEquivSum _))).symm
  have he₀ : ∀ i, e (Sum.inl i) = (i, 0) := fun _ => rfl
  have he₁ : ∀ i, e (Sum.inr i) = (i, 1) := fun _ => rfl
  let A : (Fin g → Γ) → (Fin g → Γ) → Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ := fun c d =>
    of fun p q => φ q (.ofMul (standardTuple c d p))
  have h : ∀ (c d : Fin g → Γ) (r s : Fin g ⊕ Fin g),
      (((A c d).submatrix e e)ᵀ * J (Fin g) ℝ * (A c d).submatrix e e) r s =
        -intersectionForm c d (φ (e r)) (φ (e s)) := fun c d r s => by
    simp [Matrix.mul_apply, J, Matrix.one_apply, he₀, he₁, intersectionForm, A,
      Finset.sum_sub_distrib]
    ring
  have h1 : A a b = 1 := by
    ext p q
    simp [A, hφ, Matrix.one_apply]
  refine ⟨A T.a T.b, ?_, fun w p => ?_⟩
  · rw [← det_submatrix_equiv_self e]
    refine SymplecticGroup.det_eq_one (SymplecticGroup.mem_iff'.2 ?_)
    ext r s
    rw [h, intersectionForm_eq_of_foxSum_eq hT, ← h, h1]
    simp
  · let w' : Additive Γ →+ ℝ := ∑ q, (AddMonoidHom.mulRight (w (.ofMul (standardTuple a b q)))).comp
      (φ q)
    have h2 : AddMonoidHom.toMultiplicativeRight w = AddMonoidHom.toMultiplicativeRight w' :=
      hab.hom_ext_tuple (funext fun q => congrArg Multiplicative.ofAdd (by
        simp [w', AddMonoidHom.finsetSum_apply, hφ]))
    have h3 := congrArg Multiplicative.toAdd
      (DFunLike.congr_fun h2 (standardTuple T.a T.b p))
    simpa [A, w', AddMonoidHom.finsetSum_apply] using h3

end ComparisonTheorems.Walker
