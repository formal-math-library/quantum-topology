/-
The sign of the determinant of the matrix of the angles.
-/
import Canon.Lemmas.Walker.WallCrossing.AngleMatrix
import Canon.Lemmas.Walker.WallCrossing.LetterChange

/-!
# The sign of the matrix of the angles

The jump of the number of irreducible meetings is counted with the sign of the determinant of the
matrix of the angles of the two maps.  For the restrictions from two handlebodies this is the sign
of the map of the homology groups, and it is the same for the letters of every positive curve.

## Main results

* `ComparisonTheorems.Walker.HandleCurve.IsPositive.exists_angleMatrix`: other letters.
* `ComparisonTheorems.Walker.exists_angleMatrix_of_isPositiveBasis`: the restrictions.
-/

open Matrix SU2Rep WittenVolume Casson.IsCassonOrientation

namespace ComparisonTheorems.Walker

variable {g : ℕ} {κ Γ G G₁ G₂ : Type*} [Fintype κ] [Group Γ] [Group G] [Group G₁] [Group G₂]

/-- The matrix of the angles for other elements of the surface group. -/
theorem HasAngleMatrix.change {y y' : κ → Γ}
    {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {x : FreeGroupBasis (Fin g) G} {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ}
    {D : Matrix κ (Fin g) ℝ}
    (hD : HasAngleMatrix y f x σ₀ D) (h : ∀ γ, (f σ₀ γ).1 0 1 = 0) {A : Matrix κ κ ℝ}
    (hA : ∀ (w : Additive Γ →+ ℝ) p, w (.ofMul (y' p)) = ∑ q, A p q * w (.ofMul (y q))) :
    HasAngleMatrix y' f x σ₀ (A * D) := by
  intro θ
  obtain ⟨σ, Y, X, h0, hY, hX, hYθ, hXD⟩ := hD θ
  refine ⟨σ, Y, X, h0, hY, hX, hYθ, fun p => ?_⟩
  let w : Additive Γ →+ ℝ := AddMonoidHom.mk' (fun γ => (X γ.toMul 0 0).im) fun γ δ => by
    have h1 := congrFun (congrFun (hX.map_mul γ.toMul δ.toMul) 0) 0
    rw [Matrix.add_apply, (conj_apply_of_diag (by rw [h0, h]) _).2] at h1
    exact (congrArg Complex.im h1).trans (Complex.add_im _ _)
  rw [← mulVec_mulVec]
  exact (hA w p).trans (Finset.sum_congr rfl fun q _ => congrArg (A p q * ·) (hXD q))

variable {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}

/-- **The sign of the matrix of the angles does not depend on the letters**, as long as they belong
to positive curves. -/
theorem HandleCurve.IsPositive.exists_angleMatrix {T : HandleCurve Γ g} {a b : Fin g → Γ}
    (hT : T.IsPositive a b) (hab : IsStandardGenerators a b)
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ₀ : ∀ γ, (f σ₀ γ).1 0 1 = 0) (hτ₀ : ∀ γ, (h τ₀ γ).1 0 1 = 0)
    (hD : ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix (standardTuple a b) f x₁ σ₀ (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix (standardTuple a b) h x₂ τ₀ (of fun p j => -D p (sides g (Sum.inr j))) ∧
      0 < (-1) ^ g * D.det) :
    ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix (standardTuple T.a T.b) f x₁ σ₀ (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix (standardTuple T.a T.b) h x₂ τ₀ (of fun p j => -D p (sides g (Sum.inr j))) ∧
      0 < (-1) ^ g * D.det := by
  obtain ⟨D, h1, h2, h3⟩ := hD
  obtain ⟨A, hA, hAw⟩ := hT.exists_det_eq_one hab
  refine ⟨A * D, ?_, ?_, by rwa [det_mul, hA, one_mul]⟩
  · convert h1.change hσ₀ hAw using 1
    ext p j
    simp [Matrix.mul_apply]
  · convert h2.change hτ₀ hAw using 1
    ext p j
    simp [Matrix.mul_apply]

/-- **The sign of the matrix of the angles for the restrictions from two handlebodies**, also after
isotopies that fix the reducible representations. -/
theorem exists_angleMatrix_of_isPositiveBasis {F : Type*} [Group F] {c : Fin (2 * g) → F}
    {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    (hx : IsPositiveBasis c x₁ x₂ (j₁.comp p) (j₂.comp p))
    (hf : ∀ σ, ¬SU2Rep.IsIrreducible σ → f σ = σ.comp j₁)
    (hh : ∀ τ, ¬SU2Rep.IsIrreducible τ → h τ = τ.comp j₂)
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) (hτ₀ : ∀ γ, (τ₀ γ).1 0 1 = 0) :
    let y := standardTuple (fun i => p (evenTerms c i)) fun i => p (oddTerms c i)
    ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix y f x₁ σ₀ (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix y h x₂ τ₀ (of fun p j => -D p (sides g (Sum.inr j))) ∧
      0 < (-1) ^ g * D.det := by
  intro y
  let e : Fin g × Fin 2 ≃ Fin (2 * g) := finProdFinEquiv.trans (finCongr (mul_comm g 2))
  have he : ∀ s, (e (sides g s) : ℕ) = finSumFinEquiv s := fun s => val_sides s
  have hy : ∀ q, y q = p (c (e q)) := by
    rintro ⟨i, t⟩
    have h1 : (e (i, t) : ℕ) = t + 2 * i := rfl
    fin_cases t
    · exact congrArg (fun k => p (c k)) (Fin.ext (by rw [h1]; simp))
    · exact congrArg (fun k => p (c k)) (Fin.ext (by rw [h1]; simp [add_comm]))
  let M := (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).map (Int.castRingHom ℝ)
  let s : Fin g × Fin 2 → ℝ := Sum.elim (fun _ => 1) (fun _ => -1) ∘ (sides g).symm
  refine ⟨(M.submatrix e e)ᵀ * diagonal s, ?_, ?_, ?_⟩
  · convert hasAngleMatrix_of_comp y hf x₁ hσ₀ using 1
    ext q k
    have h1 : (e (sides g (Sum.inl k)) : ℕ) = k := by simp [he]
    simp [M, s, hy, homologyMatrix, h1]
  · convert hasAngleMatrix_of_comp y hh x₂ hτ₀ using 1
    ext q k
    have h1 : (e (sides g (Sum.inr k)) : ℕ) = g + k := by simp [he, add_comm]
    simp [M, s, hy, homologyMatrix, h1]
  · have h1 : ∏ q, s q = (-1) ^ g := by
      rw [← Equiv.prod_comp (sides g), Fintype.prod_sum_type]
      simp [s]
    have h2 : M.det = (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det :=
      ((Int.castRingHom ℝ).map_det _).symm
    rw [det_mul, det_transpose, det_submatrix_equiv_self, det_diagonal, h1, h2, mul_left_comm,
      ← mul_pow]
    have h3 : 0 < (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det := hx
    simpa using h3

end ComparisonTheorems.Walker
