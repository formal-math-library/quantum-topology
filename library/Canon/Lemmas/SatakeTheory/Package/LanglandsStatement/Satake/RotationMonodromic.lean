import Canon.Lemmas.LanglandsStatement.MonodromicCombination
import Canon.Lemmas.LanglandsStatement.Satake.SlotWeight
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.TorusMonodromic

/-!
# Rotation of the loop and monodromy on the charts of weight bases

Rotation of the loop parameter scales the slot `t^(s - N) e_a` by `c^(s - N)`. It is a map of the
ambient over the functions of the multiplicative group. A module invariant along it and along the
jets is monodromic on every chart of weight bases for the weights of `M γ + rotation`.

## Main definitions

* `MatrixRealisation.rotationMatrix`, `MatrixRealisation.rotationAction`: the rotation.

## Main results

* `MatrixRealisation.isMonodromic_euler_rotation`: monodromy along rotation.
* `MatrixRealisation.isMonodromic_euler_slotWeight`: monodromy for `M γ + rotation`.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

open SatakePackage

/-- A matrix keeping the classes of `f` commutes with a diagonal matrix depending on them alone. -/
theorem mul_diagonal_comp_comm {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → κ) (A : Matrix ι ι R) (hA : ∀ p q, f p ≠ f q → A p q = 0) (v : κ → R) :
    A * Matrix.diagonal (fun p => v (f p)) = Matrix.diagonal (fun p => v (f p)) * A := by
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases eq_or_ne (f p) (f q) with h | h
  · rw [h, mul_comm]
  · rw [hA p q h, zero_mul, mul_zero]

namespace MatrixRealisation

open _root_.LanglandsStatement.MatrixRealisation

open Grassmannian _root_.Grassmannian

attribute [local instance] sectionsAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- The matrix of the rotation of the loop parameter on the slots. -/
def rotationMatrix (j : Fin ρ.count) :
    Matrix (ρ.Slots j N) (ρ.Slots j N) (LaurentPolynomial k) :=
  Matrix.diagonal fun p => LaurentPolynomial.T ((p.down.2 : ℕ) - N : ℤ)

theorem rotationMatrix_rightInverse (j : Fin ρ.count) : ∃ D, ρ.rotationMatrix N j * D = 1 :=
  ⟨Matrix.diagonal fun p => LaurentPolynomial.T (-((p.down.2 : ℕ) - N : ℤ)), by
    rw [rotationMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]⟩

/-- The rotation of the loop parameter on the ambient of level `N`. -/
def rotationAction :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))).obj
      (ρ.latticeAmbient N (LaurentPolynomial k)) ⟶ ρ.latticeAmbient N k :=
  ρ.familyAction N (fun j => ρ.rotationMatrix N j) fun j => ρ.rotationMatrix_rightInverse N j

variable [CharZero k]

/-- **Invariance along rotation gives monodromy in frames keeping the powers of `t`.** -/
theorem isMonodromic_euler_rotation {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)
    (hg : ∀ j p q, p.down.2 ≠ q.down.2 → (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k) p q = 0)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hinv : IsInvariantAlong (ρ.rotationAction N) (ρ.ambientProjection N (LaurentPolynomial k)) M)
    {n : ℕ} (e : ProductVariables J ≃ Fin n) :
    Monodromic.IsMonodromic k
      (Monodromic.Weyl.euler fun i =>
        ((variableWeight J (fun _ p => ((p.down.2 : ℕ) - N : ℤ)) (e.symm i) : ℤ) : k))
      ((Semipurity.weylRestrict (ρ.isAffineOpen_frameChart N k hJ g)
        (ρ.frameCoordinates N k hJ g e)).obj
          ((sectionsAt (ρ.frameChart N k hJ g).opensRange).obj M)) := by
  let δ : Derivation k (LaurentPolynomial k) (LaurentPolynomial k) :=
    Derivation.mk' (LaurentPolynomial.logDeriv k) fun a b => LaurentPolynomial.logDeriv_mul a b
  refine ρ.isMonodromic_euler_of_familyAction N _ _ hJ g hM hinv δ
    (Ξ := fun j => Matrix.diagonal fun p : ρ.Slots j N => (((p.down.2 : ℕ) - N : ℤ) : k))
    (fun j => ?_) (AlgHom.id k _) (fun _ => rfl) (fun j => ?_) (fun j => ?_) e
  · rw [rotationMatrix, Matrix.diagonal_map (map_zero δ), Matrix.diagonal_map (map_zero _),
      Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    generalize ((p.down.2 : ℕ) - N : ℤ) = z
    change LaurentPolynomial.logDeriv k (AddMonoidAlgebra.single z 1) =
      AddMonoidAlgebra.single z 1 * AddMonoidAlgebra.single 0 (z : k)
    rw [LaurentPolynomial.logDeriv_single, AddMonoidAlgebra.single_mul_single, add_zero, mul_one,
      one_mul]
  · rw [mul_diagonal_comp_comm (fun p : ρ.Slots j N => p.down.2) _ (hg j)
        fun s => (((s : ℕ) - N : ℤ) : k),
      mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  · rw [conjugate, rotationMatrix, AlgHom.coe_id, Matrix.map_id,
      mul_diagonal_comp_comm (fun p : ρ.Slots j N => p.down.2) _
        (fun p q h => by rw [Matrix.map_apply, hg j p q h, map_zero])
        (fun s => LaurentPolynomial.T (((s : ℕ) - N : ℤ))),
      mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
      mul_one]

variable {ρ} {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  [Algebra.Smooth k H] (F : ∀ j, FDComod.WeightFrame φ (ρ.coeff j))

/-- **Invariance along the jets and rotation gives monodromy for `m γ + rotation`.** -/
theorem isMonodromic_euler_slotWeight {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) (γ : X →+ ℤ) (m : ℤ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hjet : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M)
    (hrot : IsInvariantAlong (ρ.rotationAction N) (ρ.ambientProjection N (LaurentPolynomial k)) M)
    {n : ℕ} (e : ProductVariables J ≃ Fin n) :
    Monodromic.IsMonodromic k
      (Monodromic.Weyl.euler fun i =>
        ((variableWeight J (fun j => slotWeight γ m (F j).weight) (e.symm i) : ℤ) : k))
      ((Semipurity.weylRestrict (ρ.isAffineOpen_frameChart N k hJ (weightSlotFrame F N))
        (ρ.frameCoordinates N k hJ (weightSlotFrame F N) e)).obj
          ((sectionsAt (ρ.frameChart N k hJ (weightSlotFrame F N)).opensRange).obj M)) := by
  have h1 := isMonodromic_euler_cocharacter F N hJ γ hM hjet e
  have h2 := ρ.isMonodromic_euler_rotation N hJ (weightSlotFrame F N) (fun j p q h => by
    change slotShift N (F j).basis 0 p q = 0
    simp [slotShift, Fin.val_inj, Ne.symm h]) hM hrot e
  convert (h1.smul (m : k)).add h2 ((Monodromic.Weyl.euler_commute _ _).smul_left _) using 1
  rw [← Monodromic.Weyl.euler_smul, ← Monodromic.Weyl.euler_add]
  refine congrArg Monodromic.Weyl.euler (funext fun i => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, variableWeight, slotWeight]
  push_cast
  ring

end MatrixRealisation

end SatakePackage.LanglandsStatement

end
