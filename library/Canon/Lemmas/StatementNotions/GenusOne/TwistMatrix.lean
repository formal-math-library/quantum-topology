/-
The twist of a representation as a matrix.
-/
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Twists of representations as matrices

A unit over a loop algebra `S ⊗ A` that intertwines a representation `ρ` on `V` with its twist by an
automorphism gives a matrix over `S ⊗ D`, for every algebra `D` over `A`, that intertwines the
actions on `V ⊗ D`.

* `StatementNotions.GenusOne.matrixOfTensor`: matrices as a tensor product with the matrices on the
  left;
* `StatementNotions.GenusOne.exists_twist_matrix`
-/

open TensorProduct
open scoped Matrix

noncomputable section

namespace StatementNotions.GenusOne

/-- Matrices over an algebra as a tensor product with the matrices over the ground ring on the
left. -/
def matrixOfTensor (ι k C : Type*) [CommRing k] [Ring C] [Algebra k C] [Fintype ι] [DecidableEq ι] :
    Matrix ι ι k ⊗[k] C ≃ₐ[k] Matrix ι ι C :=
  (Algebra.TensorProduct.comm k (Matrix ι ι k) C).trans (matrixEquivTensor ι k C).symm

/-- The matrix of a pure tensor. -/
theorem matrixOfTensor_tmul {ι k C : Type*} [CommRing k] [Ring C] [Algebra k C] [Fintype ι]
    [DecidableEq ι] (x : Matrix ι ι k) (c : C) :
    matrixOfTensor ι k C (x ⊗ₜ c) = c • x.map (algebraMap k C) :=
  rfl

/-- An algebra map on the second leg maps the entries. -/
theorem matrixOfTensor_secondLeg {ι k C C' : Type*} [CommRing k] [Ring C] [Algebra k C] [Ring C']
    [Algebra k C'] [Fintype ι] [DecidableEq ι] (f : C →ₐ[k] C') (x : Matrix ι ι k ⊗[k] C) :
    matrixOfTensor ι k C' (secondLeg _ f x) = (matrixOfTensor ι k C x).map f := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, Matrix.map_zero _ (map_zero f)]
  | tmul x c =>
    rw [secondLeg, Algebra.TensorProduct.map_tmul, matrixOfTensor_tmul, matrixOfTensor_tmul]
    ext i j
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.map_add _ (map_add f)]

/-- **The twist of a representation as a matrix**: the unit `Θ` over the loop algebra `S ⊗ A` gives
the matrix `T` over `S ⊗ D`, for an algebra `D` over `A`, that intertwines the actions on `V ⊗ D`.
-/
theorem exists_twist_matrix {k R S A D U ι : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Ring A] [Algebra k A]
    [Algebra R A] [IsScalarTower k R A] [Ring D] [Algebra k D] [Algebra R D] [IsScalarTower k R D]
    [Ring U] [HopfAlgebra k U] [Fintype ι] [DecidableEq ι] {j : U →ₐ[k] A}
    (hj : Submodule.span R (Set.range j) = ⊤) {ρ : U →ₐ[k] Matrix ι ι k}
    {δ : A →ₐ[k] Matrix ι ι k ⊗[k] A} (hδ : ∀ u, δ (j u) = secondLeg _ j (firstLeg ρ u))
    (hδR : ∀ r, δ (algebraMap R A r) = 1 ⊗ₜ algebraMap R A r) {ψ : S ≃+* S}
    {θ : S ⊗[R] A ≃+* S ⊗[R] A} (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) {c : A →ₐ[R] D}
    {θ' : S ⊗[R] D ≃+* S ⊗[R] D} (hθ' : ∀ u, θ' (Algebra.TensorProduct.map (.id R S) c u) =
      Algebra.TensorProduct.map (.id R S) c (θ u))
    {Δ : S ⊗[R] A →ₐ[k] Matrix ι ι k ⊗[k] (S ⊗[R] A)}
    (hΔ : ∀ s a, Δ (s ⊗ₜ a) = 1 ⊗ₜ (s ⊗ₜ 1) * secondLeg _
      (Algebra.TensorProduct.includeRight.restrictScalars k : A →ₐ[k] S ⊗[R] A) (δ a))
    {τ : U →ₐ[k] S ⊗[R] A} (hτ : ∀ u, θ (1 ⊗ₜ j u) = τ u)
    {Θ : Matrix ι ι k ⊗[k] (S ⊗[R] A)} (hΘ : IsUnit Θ)
    (hΘU : ∀ u, Θ * Δ (τ u) = secondLeg _ τ (firstLeg ρ u) * Θ) {X : Matrix ι ι k ⊗[k] U}
    (hX : Θ * secondLeg _ ((Algebra.TensorProduct.includeRight.restrictScalars k).comp j) X =
      secondLeg _ τ X * Θ) :
    ∃ (d : A →ₐ[R] Matrix ι ι D) (d' : S ⊗[R] A →+* Matrix ι ι (S ⊗[R] D))
      (T : (Matrix ι ι (S ⊗[R] D))ˣ) (Y : Matrix ι ι D),
      (∀ a, (matrixEquivTensor ι k D).symm (TensorProduct.comm k _ _
        (secondLeg _ (c.restrictScalars k) (δ a))) = d a) ∧
      (matrixEquivTensor ι k D).symm (TensorProduct.comm k _ _
        (secondLeg _ ((c.restrictScalars k).comp j) X)) = Y ∧
      (∀ s a, d' (s ⊗ₜ a) = (d a).map fun x => s ⊗ₜ x) ∧
      (∀ u, T * d' (θ u) = (d' u).map θ' * T) ∧
      T * Y.map (fun x => (1 : S) ⊗ₜ[R] x) = (Y.map fun x => θ' (1 ⊗ₜ x)) * T := by
  let C : S ⊗[R] A →ₐ[k] S ⊗[R] D := (Algebra.TensorProduct.map (.id R S) c).restrictScalars k
  let d : A →ₐ[R] Matrix ι ι D :=
    { (matrixOfTensor ι k D).toAlgHom.comp ((secondLeg _ (c.restrictScalars k)).comp δ) with
      commutes' := fun r => by
        change matrixOfTensor ι k D (secondLeg _ (c.restrictScalars k) (δ (algebraMap R A r))) = _
        rw [hδR, secondLeg, Algebra.TensorProduct.map_tmul, map_one, matrixOfTensor_tmul,
          Matrix.map_one _ (map_zero _) (map_one _)]
        ext i j
        simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply] }
  let d' : S ⊗[R] A →ₐ[k] Matrix ι ι (S ⊗[R] D) :=
    (matrixOfTensor ι k _).toAlgHom.comp ((secondLeg _ C).comp Δ)
  let Φ : Matrix ι ι k ⊗[k] (S ⊗[R] A) →ₐ[k] Matrix ι ι (S ⊗[R] D) :=
    (matrixOfTensor ι k _).toAlgHom.comp (secondLeg _ C)
  have hd (a : A) : d a = (matrixOfTensor ι k A (δ a)).map c := matrixOfTensor_secondLeg _ _
  have hs {B : Type _} [Ring B] [Algebra k B] (b : B) (x : Matrix ι ι B) :
      matrixOfTensor ι k B (1 ⊗ₜ b) * x = x.map (b * ·) := by
    rw [matrixOfTensor_tmul, Matrix.map_one _ (map_zero _) (map_one _), smul_one_mul]
    rfl
  have hΦ (x) : Φ x = (matrixOfTensor ι k _ x).map C := matrixOfTensor_secondLeg _ _
  have hd' (s : S) (a : A) : d' (s ⊗ₜ a) = (d a).map fun x => s ⊗ₜ x := by
    change Φ (Δ (s ⊗ₜ a)) = _
    rw [hΦ, hΔ, map_mul, matrixOfTensor_secondLeg, hs, hd]
    ext i j
    simp [C]
  have hC (u : S ⊗[R] A) : C (θ u) = θ' (C u) := (hθ' u).symm
  have hΦτ (x : Matrix ι ι k ⊗[k] U) :
      Φ (secondLeg _ τ x) = (matrixOfTensor ι k U x).map fun u => θ' (1 ⊗ₜ c (j u)) := by
    rw [hΦ, matrixOfTensor_secondLeg, Matrix.map_map]
    refine congrArg (Matrix.map _) (funext fun u => ?_)
    rw [Function.comp_apply, ← hτ, hC]
    rfl
  refine ⟨d, d'.toRingHom, (hΘ.map Φ).unit, _, fun a => rfl, rfl, hd', fun u => ?_, ?_⟩
  · change Φ Θ * d' (θ u) = (d' u).map θ' * Φ Θ
    have hd'S (s : S) (u : S ⊗[R] A) : d' (s • u) = s • d' u := by
      induction u using TensorProduct.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | tmul t a => rw [smul_tmul', hd', hd']; rfl
      | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    have hθS (s : S) (u : S ⊗[R] A) : θ (s • u) = ψ s • θ u := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      exact congrArg (· * θ u) (hθ s)
    have hθ'S (s : S) (u : S ⊗[R] D) : θ' (s • u) = ψ s • θ' u := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      refine congrArg (· * θ' u) ?_
      have h := hC (s ⊗ₜ 1)
      rw [hθ] at h
      simpa [C] using h.symm
    have hsmul (s : S) {u : S ⊗[R] A} (hu : Φ Θ * d' (θ u) = (d' u).map θ' * Φ Θ) :
        Φ Θ * d' (θ (s • u)) = (d' (s • u)).map θ' * Φ Θ := by
      rw [hθS, hd'S, mul_smul_comm, hu, ← smul_mul_assoc, hd'S]
      refine congrArg (· * Φ Θ) (Matrix.ext fun i k => ?_)
      exact (hθ'S s _).symm
    have hadd {u v : S ⊗[R] A} (hu : Φ Θ * d' (θ u) = (d' u).map θ' * Φ Θ)
        (hv : Φ Θ * d' (θ v) = (d' v).map θ' * Φ Θ) :
        Φ Θ * d' (θ (u + v)) = (d' (u + v)).map θ' * Φ Θ := by
      rw [map_add, map_add, mul_add, hu, hv, map_add, Matrix.map_add _ (map_add θ'), add_mul]
    have h1 (a : A) : Φ Θ * d' (θ (1 ⊗ₜ a)) = (d' (1 ⊗ₜ a)).map θ' * Φ Θ := by
      induction hj.ge (Submodule.mem_top (x := a)) using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨u, rfl⟩ := ha
        rw [hτ]
        change Φ Θ * Φ (Δ (τ u)) = _
        rw [← map_mul, hΘU, map_mul, hΦτ, hd', hd, hδ, matrixOfTensor_secondLeg, Matrix.map_map,
          Matrix.map_map, Matrix.map_map]
        rfl
      | zero => simp
      | add a b _ _ ha hb =>
        rw [tmul_add]
        exact hadd ha hb
      | smul r a _ ha =>
        have h := hsmul (algebraMap R S r) ha
        rwa [algebraMap_smul, ← tmul_smul] at h
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      have h := hsmul s (h1 a)
      rwa [smul_tmul', smul_eq_mul, mul_one] at h
    | add u v hu hv => exact hadd hu hv
  · change Φ Θ * (matrixOfTensor ι k D _).map _ = (matrixOfTensor ι k D _).map _ * Φ Θ
    have h := congrArg Φ hX
    rw [map_mul, map_mul, hΦτ, hΦ (secondLeg _ _ X), matrixOfTensor_secondLeg, Matrix.map_map] at h
    rw [matrixOfTensor_secondLeg, Matrix.map_map, Matrix.map_map]
    exact h

end StatementNotions.GenusOne

end
