import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.FrameChanges

/-!
# The matrix between two level frames

Two level frames of a family of torsors differ by an invertible matrix over the parameters.  If a
derivation of the family kills one of them and is a constant change of the other, it acts on the
matrix by a multiplication.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUnit_of_isBaseChange`: modules with an action from the right.
* `SatakeTheory.MainEquivalence.exists_frameMatrix`: level frames.
-/

noncomputable section

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Modules

variable {k R Λ P : Type*} [CommRing k] [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]
  [AddCommGroup P] [Module k P] [Module R P] [IsScalarTower k R P]

/-- Two elements of a module with an action of an algebra from the right that generate it freely
differ by an invertible matrix.  A derivation that kills the multiples of one of them and multiplies
the other acts on the matrix by a multiplication. -/
theorem exists_isUnit_of_isBaseChange (β : P →ₗ[R] Λ →ₗ[k] P) (h₁ : ∀ p, β p 1 = p)
    (hβ : ∀ p M M', β (β p M) M' = β p (M * M')) {φ ψ : P} (hφ : IsBaseChange R (β φ))
    (hψ : IsBaseChange R (β ψ)) :
    ∃ g : R ⊗[k] Λ, IsUnit g ∧ ∀ (D : P →+ P) (D₀ : R →ₗ[k] R) (M : Λ),
      (∀ r p, D (r • p) = D₀ r • p + r • D p) → (∀ M, D (β ψ M) = 0) → D φ = β φ M →
        D₀.rTensor Λ g = g * 1 ⊗ₜ M := by
  let e (p : P) : R ⊗[k] Λ →ₗ[R] P := (β p).liftBaseChange R
  have he {p} (hp : IsBaseChange R (β p)) : Function.Bijective (e p) := hp.equiv.bijective
  have he₁ (p) : e p 1 = p := by simp [e, Algebra.TensorProduct.one_def, h₁]
  have hmul (p) (G : R ⊗[k] Λ) (M) : β (e p G) M = e p (G * 1 ⊗ₜ M) := by
    induction G with
    | zero => simp
    | add G G' h h' => simp [add_mul, h, h']
    | tmul s M' => simp [e, hβ]
  have hmul' (p) (G G' : R ⊗[k] Λ) : e (e p G) G' = e p (G * G') := by
    induction G' with
    | zero => simp
    | add G' G'' h h' => simp [mul_add, h, h']
    | tmul s M =>
      have h : s ⊗ₜ[k] M = s • (1 : R) ⊗ₜ M := by simp [TensorProduct.smul_tmul']
      rw [h, mul_smul_comm, map_smul, map_smul, ← hmul]
      simp [e]
  obtain ⟨g, hg⟩ := (he hψ).2 φ
  obtain ⟨g', hg'⟩ := (he hφ).2 ψ
  refine ⟨g, isUnit_iff_exists.2 ⟨g', (he hψ).1 ?_, (he hφ).1 ?_⟩,
    fun D D₀ M hD hψ' hφ' ↦ (he hψ).1 ?_⟩
  · rw [← hmul', hg, hg', he₁]
  · rw [← hmul', hg', hg, he₁]
  · have h (G : R ⊗[k] Λ) : e ψ (D₀.rTensor Λ G) = D (e ψ G) := by
      induction G with
      | zero => simp
      | add G G' h h' => simp [h, h']
      | tmul s M => simp [e, hD, hψ']
    rw [h, hg, hφ', ← hg, hmul]

end Modules

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n ℓ N : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R}

/-- **Two level frames differ by an invertible matrix** over the parameters.  A derivation that
kills one of them and is a constant change of the other acts on the matrix by a multiplication. -/
theorem exists_frameMatrix {φ ψ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})}
    (hφ : IsLevelFrame T φ) (hψ : IsLevelFrame T ψ) :
    ∃ g : R ⊗[k] LevelAlgebra k N ℓ, IsUnit g ∧ ∀ (D : Atiyah T) (M : LevelAlgebra k N ℓ),
      (∀ j, D.eval₀ (ψ j) = 0) → (∀ j, D.eval₀ (φ j) = changeFrame φ M j) →
        D.base.rTensor _ g = g * 1 ⊗ₜ M := by
  let β : (Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})) →ₗ[R] LevelAlgebra k N ℓ →ₗ[k]
      Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N}) :=
    { toFun := changeFrame
      map_add' := fun φ ψ ↦ LinearMap.ext fun M ↦ funext fun j ↦ by
        simp [changeFrame_apply, Finset.sum_add_distrib]
      map_smul' := fun s φ ↦ LinearMap.ext fun M ↦ funext fun j ↦ by
        simp [changeFrame_apply, Finset.smul_sum] }
  have h₁ (φ) : β φ 1 = φ := funext fun j ↦ by
    refine (changeFrame_apply φ 1 j).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Matrix.one_apply_ne hi]) (by simp)]
    simp
  obtain ⟨g, hg, h⟩ := exists_isUnit_of_isBaseChange β h₁ changeFrame_changeFrame
    hφ.isBaseChange_changeFrame hψ.isBaseChange_changeFrame
  refine ⟨g, hg, fun D M hD hM ↦ h (D.eval₀.compLeft (Fin ℓ)) D.base M
    (fun r p ↦ funext fun j ↦ ClassicalLanglands.IsFlatConnection.lie_smul D r (p j))
    (fun M' ↦ funext fun j ↦ ?_) (funext hM)⟩
  refine (eval₀_changeFrame D ψ M' j).trans ?_
  rw [funext hD]
  exact congrFun (LinearMap.congr_fun (map_zero β) M') j

end SatakeTheory.MainEquivalence
