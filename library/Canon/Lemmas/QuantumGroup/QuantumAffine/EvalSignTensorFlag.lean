/-
The flag of submodules of the product of two evaluation modules at q = i.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSignTensor

/-!
# The flag in the tensor product at `q = i`

On the product of the evaluation modules at `a` and `-a` the highest vector `top = e₀₀` spans,
with the invariant line of `socle = e₁₀ - i e₀₁`, a submodule, in which the Cartan series act on
`top` by the constant `-1`.  The vector `low = e₁₀` is carried onto `top` by `x⁺` and is fixed by
the constant term of the Cartan series.
-/

namespace QuantumGroup.QuantumAffine.EvalSign

open Matrix

variable (a : ℂˣ)

/-- The vector `e₀₀`. -/
noncomputable def top : RepModule (tensorEnd a) :=
  RepModule.of (tensorEnd a) (Pi.single (0, 0) 1)

/-- The vector `e₁₀`. -/
noncomputable def low : RepModule (tensorEnd a) :=
  RepModule.of (tensorEnd a) (Pi.single (1, 0) 1)

/-- The invariant vector `e₁₀ - i e₀₁`. -/
noncomputable def socle : RepModule (tensorEnd a) :=
  RepModule.of (tensorEnd a) (Pi.single (1, 0) 1 - Complex.I • Pi.single (0, 1) 1)

/-- Every element multiplies `socle` by a scalar and sends `top` into the plane of the two. -/
theorem smul_flag (z : QuantumAffine (CartanDatum.typeA 1) unitI) :
    (∃ c : ℂ, z • socle a = c • socle a) ∧ ∃ c d : ℂ, z • top a = c • top a + d • socle a := by
  obtain ⟨u, rfl⟩ := mk_surjective z
  simp only [socle, top, RepModule.smul_of, ← map_smul, ← map_add, EmbeddingLike.apply_eq_iff_eq,
    tensorEnd_apply, tensorHom, lift_mk]
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨⟨r, ?_⟩, r, 0, ?_⟩ <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.col_def, funext_iff, Matrix.one_apply, Pi.single_apply]
  | grade1 g =>
    simp only [FreeAlgebra.lift_ι_apply]
    rcases g with ⟨s, j, r⟩ | g | ⟨s, j⟩ | s
    · refine ⟨⟨0, ?_⟩, 0, if s = 1 then 0 else ((a ^ r : ℂˣ) : ℂ), ?_⟩ <;>
        funext ⟨p, p'⟩ <;> fin_cases p <;> fin_cases p' <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
          simp [tensorGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    · exact ⟨⟨0, by simp [tensorGen]⟩, 0, 0, by simp [tensorGen, Matrix.col_def, funext_iff]⟩
    · refine ⟨⟨1, ?_⟩, -1, 0, ?_⟩ <;>
        funext ⟨p, p'⟩ <;> fin_cases p <;> fin_cases p' <;>
          simp [tensorGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    · exact ⟨⟨1, by simp [tensorGen]⟩, 1, 0, by simp [tensorGen, Matrix.col_def, funext_iff, Matrix.one_apply, Pi.single_apply]⟩
  | mul u v hu hv =>
    obtain ⟨⟨c, hc⟩, c₁, d₁, h₁⟩ := hu
    obtain ⟨⟨c', hc'⟩, c₂, d₂, h₂⟩ := hv
    refine ⟨⟨c' * c, ?_⟩, c₂ * c₁, c₂ * d₁ + d₂ * c, ?_⟩
    · rw [map_mul, ← Matrix.mulVec_mulVec, hc', Matrix.mulVec_smul, hc, smul_smul]
    · rw [map_mul, ← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hc, h₁]
      module
  | add u v hu hv =>
    obtain ⟨⟨c, hc⟩, c₁, d₁, h₁⟩ := hu
    obtain ⟨⟨c', hc'⟩, c₂, d₂, h₂⟩ := hv
    refine ⟨⟨c + c', ?_⟩, c₁ + c₂, d₁ + d₂, ?_⟩
    · rw [map_add, Matrix.add_mulVec, hc, hc', add_smul]
    · rw [map_add, Matrix.add_mulVec, h₁, h₂]
      module

/-- `x⁺` kills `socle` and `top` and carries `low` to a multiple of `top`. -/
theorem x_plus_flag (j : Fin 1) (r : ℤ) :
    x (CartanDatum.typeA 1) unitI 1 j r • socle a = 0 ∧
      x (CartanDatum.typeA 1) unitI 1 j r • top a = 0 ∧
      x (CartanDatum.typeA 1) unitI 1 j r • low a =
        ((((-a) ^ r : ℂˣ) : ℂ) * Complex.I) • top a := by
  simp only [socle, top, low, RepModule.smul_of, ← map_smul,
    LinearEquiv.map_eq_zero_iff, EmbeddingLike.apply_eq_iff_eq, tensorEnd_apply, tensorHom, x,
    freeX, lift_mk, FreeAlgebra.lift_ι_apply]
  refine ⟨?_, ?_, ?_⟩ <;> funext ⟨p, p'⟩ <;> fin_cases p <;> fin_cases p' <;>
    simp [tensorGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- The Cartan series are the constant `-1` on `top` and the constant `1` on `low`. -/
theorem phi_flag (s : ℤˣ) (n : ℕ) :
    phi (CartanDatum.typeA 1) unitI s 0 ((s : ℤ) * n) • top a =
        (if n = 0 then -1 else 0 : ℂ) • top a ∧
      phi (CartanDatum.typeA 1) unitI s 0 ((s : ℤ) * n) • low a =
        (if n = 0 then 1 else 0 : ℂ) • low a := by
  simp only [top, low, RepModule.smul_of, ← map_smul, EmbeddingLike.apply_eq_iff_eq,
    tensorEnd_apply, tensorHom, phi, lift_mk, tensor_freePhi]
  rcases n with _ | n
  · refine ⟨?_, ?_⟩ <;> funext ⟨p, p'⟩ <;> fin_cases p <;> fin_cases p' <;>
      simp [tensorGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  · have hne' : ((n : ℤ) + 1) ≠ 0 := by omega
    simp [hne', Matrix.col_def, funext_iff]

/-- `top` is no multiple of `socle`. -/
theorem top_ne_smul_socle (c : ℂ) : top a ≠ c • socle a := fun h => by
  rw [top, socle, ← map_smul, EmbeddingLike.apply_eq_iff_eq] at h
  simpa using congrFun h (0, 0)

end QuantumGroup.QuantumAffine.EvalSign
