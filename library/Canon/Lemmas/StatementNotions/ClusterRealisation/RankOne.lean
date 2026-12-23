import Canon.QuantumGroup.BorelDouble
import Canon.StatementNotions.ClusterRealisation.LogExtension
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.MatrixAlgebra

/-!
# The tensor square in rank one

For `n = 1` and `q = 4` over the rational numbers, a representation of the extension of
`D_q(𝔟) ⊗ D_q(𝔟)` by the logarithms of `K ⊗ 1` and `1 ⊗ K'`: the tensor square of the
three-dimensional representation, in which the logarithms are diagonal.  It tells elements of the
extension apart.

## Main results

* `StatementNotions.ClusterRealisation.exists_representation`: the representation.
* `StatementNotions.ClusterRealisation.of_ne_zero`: elements of the tensor square that stay non-zero.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup TensorProduct Matrix

/-- The parameter `4`. -/
abbrev four : ℚˣ := Units.mk0 4 four_ne_zero

/-- The parameter is no root of unity. -/
theorem four_pow_ne_one (j : ℕ) (hj : 0 < j) : (four : ℚ) ^ j ≠ 1 :=
  (one_lt_pow₀ (by norm_num) hj.ne').ne'

/-- The values of the generators in the three-dimensional representation. -/
def adjointGen : BorelDouble.Gen 1 → Matrix (Fin 3) (Fin 3) ℚ
  | .E _ => !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  | .F _ => !![0, 0, 0; 3825/64, 0, 0; 0, 3825/64, 0]
  | .K _ => !![16, 0, 0; 0, 1, 0; 0, 0, 1/16]
  | .Kinv _ => !![1/16, 0, 0; 0, 1, 0; 0, 0, 16]
  | .K' _ => !![1/16, 0, 0; 0, 1, 0; 0, 0, 16]
  | .K'inv _ => !![16, 0, 0; 0, 1, 0; 0, 0, 1/16]

/-- The Cartan matrix of `sl₂`. -/
theorem cartanMatrix_one_apply (i j : Fin 1) : CartanMatrix.A 1 i j = 2 := by
  simp [Subsingleton.elim i j, CartanMatrix.A]

/-- They satisfy the relations. -/
theorem lift_adjointGen_rel ⦃a b : FreeAlgebra ℚ (BorelDouble.Gen 1)⦄
    (h : BorelDouble.Rel ℚ four 1 a b) :
    FreeAlgebra.lift ℚ adjointGen a = FreeAlgebra.lift ℚ adjointGen b := by
  cases h <;>
  simp only [map_mul, map_sub, map_smul, map_one, FreeAlgebra.lift_ι_apply, adjointGen,
    cartanMatrix_one_apply]
  case E_F_ne i j hij => exact absurd (Subsingleton.elim i j) hij
  case serre_E i j hij => simp [cartanMatrix_one_apply] at hij
  case serre_F i j hij => simp [cartanMatrix_one_apply] at hij
  all_goals decide +kernel

/-- The three-dimensional representation. -/
noncomputable def adjointRep : BorelDouble ℚ four 1 →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ adjointGen, lift_adjointGen_rel⟩

/-- Its value at a generator. -/
theorem adjointRep_mk (a : BorelDouble.Gen 1) :
    adjointRep (BorelDouble.mk ℚ four 1 (FreeAlgebra.ι ℚ a)) = adjointGen a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ lift_adjointGen_rel _).trans
    (FreeAlgebra.lift_ι_apply _ _)

/-- The tensor square of the representation. -/
noncomputable def adjointSquare : BorelDouble ℚ four 1 ⊗[ℚ] BorelDouble ℚ four 1 →ₐ[ℚ]
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ :=
  (kroneckerAlgEquiv (Fin 3) (Fin 3) ℚ).toAlgHom.comp
    (Algebra.TensorProduct.map adjointRep adjointRep)

/-- Its entries at a pure tensor. -/
theorem adjointSquare_tmul (x y : BorelDouble ℚ four 1) (i j : Fin 3 × Fin 3) :
    adjointSquare (x ⊗ₜ y) i j = adjointRep x i.1 j.1 * adjointRep y i.2 j.2 := rfl

/-- The values of the logarithms of `K ⊗ 1` and `1 ⊗ K'` at the basis vectors. -/
def weight (i : Fin 3 × Fin 3) : (Fin 1 → ℤ) × (Fin 1 → ℤ) :=
  (fun _ => 1 - i.1, fun _ => i.2 - 1)

/-- The values at the functions of the logarithms. -/
noncomputable def diagonalRep : ((Fin 1 → ℤ) × (Fin 1 → ℤ) → ℚ) →ₐ[ℚ]
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ :=
  (diagonalAlgHom ℚ).comp (AlgHom.pi fun i => Pi.evalAlgHom ℚ _ (weight i))

/-- They are diagonal. -/
theorem diagonalRep_apply (f : (Fin 1 → ℤ) × (Fin 1 → ℤ) → ℚ) :
    diagonalRep f = diagonal fun i => f (weight i) := rfl

/-- The values of the logarithms in terms of the root lattice. -/
theorem mulVec_one (x : Fin 1 → ℤ) (i : Fin 1) : (CartanMatrix.A 1 *ᵥ x) i = 2 * x 0 := by
  simp [mulVec, dotProduct, cartanMatrix_one_apply]

/-- The inverse of the Cartan matrix of `sl₂`. -/
theorem inverseCartan_one_apply (i j : Fin 1) :
    QuantumGroup.ClusterRealisation.inverseCartan 1 i j = 1 / 2 := by
  simp [QuantumGroup.ClusterRealisation.inverseCartan, inv_subsingleton, Subsingleton.elim i j,
    CartanMatrix.A]

/-- The values at `K ⊗ 1` and `1 ⊗ K'` are those at their logarithms. -/
theorem adjointSquare_K (i : Fin 1) :
    adjointSquare (BorelDouble.K ℚ four 1 i ⊗ₜ 1) =
        diagonalRep (fun h => ((four ^ (CartanMatrix.A 1 *ᵥ h.1) i : ℚˣ) : ℚ)) ∧
      adjointSquare (1 ⊗ₜ BorelDouble.K' ℚ four 1 i) =
        diagonalRep (fun h => ((four ^ (CartanMatrix.A 1 *ᵥ h.2) i : ℚˣ) : ℚ)) := by
  constructor <;> ext a b <;>
  rw [adjointSquare_tmul, diagonalRep_apply, diagonal_apply, mulVec_one, map_one]
  · rw [BorelDouble.K, adjointRep_mk]
    revert i a b
    decide +kernel
  · rw [BorelDouble.K', adjointRep_mk]
    revert i a b
    decide +kernel

/-- A representation of the extension by logarithms. -/
theorem exists_representation :
    ∃ ρ : LogExtension four (fun i => BorelDouble.K ℚ four 1 i ⊗ₜ[ℚ] 1)
        (fun i => (1 : BorelDouble ℚ four 1) ⊗ₜ[ℚ] BorelDouble.K' ℚ four 1 i) →ₐ[ℚ]
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ,
      (∀ x, ρ (LogExtension.of _ _ _ x) = adjointSquare x) ∧
        ∀ f, ρ (LogExtension.ofFun _ _ _ f) = diagonal fun i => f (weight i) := by
  have hg : ∀ ⦃a b⦄, LogRel four (fun i => BorelDouble.K ℚ four 1 i ⊗ₜ[ℚ] 1)
        (fun i => (1 : BorelDouble ℚ four 1) ⊗ₜ[ℚ] BorelDouble.K' ℚ four 1 i) a b →
      FreeAlgebra.lift ℚ (Sum.elim adjointSquare diagonalRep) a =
        FreeAlgebra.lift ℚ (Sum.elim adjointSquare diagonalRep) b := by
    intro a b h
    have hl (x) : FreeAlgebra.lift ℚ (Sum.elim adjointSquare diagonalRep)
      (FreeAlgebra.ι ℚ (.inl x)) = adjointSquare x := FreeAlgebra.lift_ι_apply _ _
    have hr (f) : FreeAlgebra.lift ℚ (Sum.elim adjointSquare diagonalRep)
      (FreeAlgebra.ι ℚ (.inr f)) = diagonalRep f := FreeAlgebra.lift_ι_apply _ _
    cases h with
    | add x y => simp only [map_add, hl]
    | mul x y => simp only [map_mul, hl]
    | scalar c => simp only [hl, AlgHom.commutes]
    | add_fun f g => simp only [map_add, hr]
    | mul_fun f g => simp only [map_mul, hr]
    | scalar_fun c =>
      rw [hr, AlgHom.commutes]
      exact diagonalRep.commutes c
    | exp i => rw [hl, hr, (adjointSquare_K i).1]
    | exp' i => rw [hl, hr, (adjointSquare_K i).2]
    | shift f x w h h' =>
      have h1 := congrArg adjointSquare (h 0)
      have h2 := congrArg adjointSquare (h' 0)
      rw [map_smul, map_mul, map_mul, (adjointSquare_K 0).1] at h1
      rw [map_smul, map_mul, map_mul, (adjointSquare_K 0).2] at h2
      ext i j
      have h3 := congrFun (congrFun h1 i) j
      have h4 := congrFun (congrFun h2 i) j
      simp only [map_mul, hl, hr, diagonalRep_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
        mulVec_one, smul_eq_mul] at h3 h4 ⊢
      by_cases hx : adjointSquare x i j = 0
      · simp [hx]
      · have hz (a b c : ℤ) (h : ((four ^ (2 * a) : ℚˣ) : ℚ) * adjointSquare x i j =
            ((four ^ (2 * b) : ℚˣ) : ℚ) * (adjointSquare x i j * ((four ^ (2 * c) : ℚˣ) : ℚ))) :
            a = c + b := by
          rw [mul_left_comm, ← Units.val_mul, ← zpow_add, mul_comm (adjointSquare x i j)] at h
          have h' := mul_right_cancel₀ hx h
          simp only [Units.val_zpow_eq_zpow_val] at h'
          have := zpow_right_injective₀ (by norm_num) (by norm_num) h'
          omega
        have h5 : weight i = weight j + w := by
          ext l
          · rw [Subsingleton.elim l 0]
            exact hz _ _ _ h3
          · rw [Subsingleton.elim l 0]
            exact hz _ _ _ h4
        rw [h5, mul_comm]
  exact ⟨RingQuot.liftAlgHom ℚ ⟨_, hg⟩,
    fun x => (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ hg _).trans (FreeAlgebra.lift_ι_apply _ _),
    fun f => (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ hg _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

/-- An element of the tensor square with a non-zero matrix entry is not zero in the extension by
logarithms. -/
theorem of_ne_zero {x : BorelDouble ℚ four 1 ⊗[ℚ] BorelDouble ℚ four 1} {i j : Fin 3 × Fin 3}
    (h : adjointSquare x i j ≠ 0) :
    LogExtension.of four (fun i => BorelDouble.K ℚ four 1 i ⊗ₜ[ℚ] 1)
      (fun i => (1 : BorelDouble ℚ four 1) ⊗ₜ[ℚ] BorelDouble.K' ℚ four 1 i) x ≠ 0 := fun h0 => by
  obtain ⟨ρ, hρ, -⟩ := exists_representation
  exact h (by rw [← hρ, h0, map_zero, Matrix.zero_apply])

/-- The element `E ⊗ F` is not zero in the extension by logarithms. -/
theorem of_E_tmul_F_ne_zero :
    LogExtension.of four (fun i => BorelDouble.K ℚ four 1 i ⊗ₜ[ℚ] 1)
      (fun i => (1 : BorelDouble ℚ four 1) ⊗ₜ[ℚ] BorelDouble.K' ℚ four 1 i)
      (BorelDouble.E ℚ four 1 0 ⊗ₜ BorelDouble.F ℚ four 1 0) ≠ 0 :=
  of_ne_zero (i := (0, 1)) (j := (1, 0)) (by
    rw [adjointSquare_tmul, BorelDouble.E, BorelDouble.F, adjointRep_mk, adjointRep_mk]
    decide +kernel)

/-- A function of the logarithms that multiplies `E ⊗ 1` by `1 ⊗ K'` on conjugation, at the two
weights that `E ⊗ 1` connects. -/
theorem apply_weight_of_conjugation {g : (Fin 1 → ℤ) × (Fin 1 → ℤ) → ℚ}
    (h : LogExtension.ofFun four (fun i => BorelDouble.K ℚ four 1 i ⊗ₜ[ℚ] 1)
          (fun i => (1 : BorelDouble ℚ four 1) ⊗ₜ[ℚ] BorelDouble.K' ℚ four 1 i) g *
        LogExtension.of four _ _ (BorelDouble.E ℚ four 1 0 ⊗ₜ 1) =
      LogExtension.of four _ _ (BorelDouble.E ℚ four 1 0 ⊗ₜ BorelDouble.K' ℚ four 1 0) *
        LogExtension.ofFun four _ _ g) :
    g (fun _ => 1, fun _ => -1) = 1 / 16 * g (fun _ => 0, fun _ => -1) := by
  obtain ⟨ρ, h1, h2⟩ := exists_representation
  have h3 := congrFun (congrFun (congrArg ρ h) (0, 0)) (1, 0)
  rw [map_mul, map_mul, h1, h1, h2, diagonal_mul, mul_diagonal, adjointSquare_tmul,
    adjointSquare_tmul, BorelDouble.E, BorelDouble.K', adjointRep_mk, adjointRep_mk, map_one] at h3
  simpa [adjointGen, weight] using h3

/-- The constant coefficient of the quantum dilogarithm. -/
theorem coeff_zero_quantumDilog {k A : Type*} [Field k] [Ring A] [Algebra k A] (q : kˣ)
    (u : HahnSeries ℤ A) : (quantumDilog q u).coeff 0 = 1 := by
  have h : (quantumDilog q u).coeff 0 = ∑ j ∈ Finset.range 1,
      ClusterRealisation.dilogCoeff (q : k) j • (u ^ j).coeff 0 := rfl
  simp [h, ClusterRealisation.dilogCoeff]

/-- The coefficient in the degree `2` of the quantum dilogarithm of a single term. -/
theorem coeff_two_quantumDilog {k A : Type*} [Field k] [Ring A] [Algebra k A] (q : kˣ) (x : A) :
    (quantumDilog q (HahnSeries.single 2 x)).coeff 2 = ((-(q : k)) / (1 - (q : k) ^ 2)) • x ∧
      (quantumDilog q (HahnSeries.single 0 x)).coeff 2 = 0 := by
  have h : ∀ u : HahnSeries ℤ A, (quantumDilog q u).coeff 2 = ∑ j ∈ Finset.range 3,
      ClusterRealisation.dilogCoeff (q : k) j • (u ^ j).coeff 2 := fun u => rfl
  constructor
  · rw [h]
    simp [Finset.sum_range_succ, ClusterRealisation.dilogCoeff, HahnSeries.single_pow,
      HahnSeries.coeff_single_of_ne]
  · rw [h]
    simp [HahnSeries.single_pow, HahnSeries.coeff_single_of_ne]

end StatementNotions.ClusterRealisation
