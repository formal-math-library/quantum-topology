import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.SiteOperator
import Canon.Lemmas.Quantum.GroundSpace
import Mathlib.Data.Real.Pointwise

/-!
# Rescaling a Hamiltonian schema

Multiplying all the terms of a Hamiltonian schema by a real number `a` gives a Hamiltonian
schema, whose Hamiltonians are those of the first schema multiplied by `a`. For `a > 0` the
energy levels are multiplied by `a` and the ground states do not change.

## Main declarations

* `Quantum.HamiltonianSchema.scale`: the rescaled schema.
* `Quantum.hasEigenvalue_smul_iff`, `Quantum.groundEnergy_smul`, `Quantum.groundSpace_smul`:
  the levels and the ground states of a rescaled operator.
-/

namespace Quantum

section LocalOpOn

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- `(a A) ⊗ Id` is `a (A ⊗ Id)`. -/
theorem localOpOn_smul (S : Finset X) (a : ℂ) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S (a • A) = a • localOpOn S A := by
  rw [localOpOn, localOpOn, ← map_smul]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end LocalOpOn

section Schema

variable {n : ℕ} {d : ℕ} {c : Set ℕ}

/-- The Hamiltonian schema `S` with all its terms multiplied by the real number `a`. -/
noncomputable def HamiltonianSchema.scale (a : ℝ) (S : HamiltonianSchema d c) :
    HamiltonianSchema d c where
  localTerm K s := (a : ℂ) • S.localTerm K s
  isHermitian_localTerm K s := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (S.isHermitian_localTerm K s).eq]
    simp
  localTerm_eq_zero K s hs := by rw [S.localTerm_eq_zero K s hs, smul_zero]
  localTerm_eq_zero_of_not_isSurfaceComplex K s hK := by
    rw [S.localTerm_eq_zero_of_not_isSurfaceComplex K s hK, smul_zero]
  localTerm_eq_of_isStarIso K K' s f hK hK' hf x y x' y' h := by
    rw [Matrix.smul_apply, Matrix.smul_apply,
      S.localTerm_eq_of_isStarIso K K' s f hK hK' hf x y x' y' h]
  exists_isSiteLocal := ⟨1, one_pos, fun K _ => isSiteLocal_sumLocalTerms _ fun s hs => by
    rw [S.localTerm_eq_zero K s fun h => hs h.2, smul_zero]⟩

/-- A sum of terms of the rescaled schema is the rescaled sum of the terms. -/
theorem sum_localOpOn_scale (a : ℝ) (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) (F : Finset (Finset (Fin n))) :
    ∑ s ∈ F, localOpOn (L := fun _ : sites c K => Fin d) (starSites c K s)
        ((S.scale a).localTerm K s) =
      (a : ℂ) • ∑ s ∈ F, localOpOn (L := fun _ : sites c K => Fin d) (starSites c K s)
        (S.localTerm K s) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => localOpOn_smul _ _ _

/-- The Hamiltonians of the rescaled schema are the rescaled Hamiltonians. -/
theorem HamiltonianSchema.scale_hamiltonian (a : ℝ) (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) :
    (S.scale a).hamiltonian K = (a : ℂ) • S.hamiltonian K :=
  sum_localOpOn_scale a S K Finset.univ

/-- Rescaling by `1` does not change the terms. -/
theorem HamiltonianSchema.scale_one_localTerm (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)) :
    (S.scale 1).localTerm K s = S.localTerm K s := by
  show ((1 : ℝ) : ℂ) • S.localTerm K s = S.localTerm K s
  rw [Complex.ofReal_one, one_smul]

/-- Two Hamiltonian schemas with the same terms are equal. -/
theorem HamiltonianSchema.ext_localTerm {S S' : HamiltonianSchema d c}
    (h : ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
      S.localTerm K s = S'.localTerm K s) : S = S' := by
  cases S
  cases S'
  simp only [HamiltonianSchema.mk.injEq]
  funext n K s
  exact h n K s

/-- Rescaling by `1` does not change the schema. -/
theorem HamiltonianSchema.scale_one (S : HamiltonianSchema d c) : S.scale 1 = S :=
  HamiltonianSchema.ext_localTerm fun _ K s => S.scale_one_localTerm K s

/-- The terms of the rescaled schema. -/
theorem HamiltonianSchema.scale_localTerm (a : ℝ) (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)) :
    (S.scale a).localTerm K s = (a : ℂ) • S.localTerm K s :=
  rfl

end Schema

section Levels

open Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The eigenspaces of a rescaled operator are the eigenspaces of the operator. -/
theorem eigenspace_smul (H : E →L[ℂ] E) {b : ℝ} (hb : b ≠ 0) (μ : ℝ) :
    Module.End.eigenspace ((((b : ℂ) • H : E →L[ℂ] E)) : E →ₗ[ℂ] E) ((b * μ : ℝ) : ℂ) =
      Module.End.eigenspace (H : E →ₗ[ℂ] E) (μ : ℂ) := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb
  ext x
  simp only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
    smul_apply, Complex.ofReal_mul, mul_smul]
  exact ⟨fun h => smul_right_injective E hb' h, fun h => by rw [h]⟩

/-- The real eigenvalues of a rescaled operator are the rescaled eigenvalues. -/
theorem hasEigenvalue_smul_iff (H : E →L[ℂ] E) {b : ℝ} (hb : b ≠ 0) (μ : ℝ) :
    Module.End.HasEigenvalue ((((b : ℂ) • H : E →L[ℂ] E)) : E →ₗ[ℂ] E) ((b * μ : ℝ) : ℂ) ↔
      Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ) := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, eigenspace_smul H hb]

/-- The ground energy of an operator rescaled by `b > 0` is the rescaled ground energy. -/
theorem groundEnergy_smul (H : E →L[ℂ] E) {b : ℝ} (hb : 0 < b) :
    groundEnergy ((b : ℂ) • H) = b * groundEnergy H := by
  have hset : {ν : ℝ | Module.End.HasEigenvalue ((((b : ℂ) • H : E →L[ℂ] E)) : E →ₗ[ℂ] E)
      (ν : ℂ)} = b • {μ : ℝ | Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)} := by
    ext ν
    rw [Set.mem_smul_set]
    constructor
    · intro hν
      refine ⟨ν / b, ?_, by rw [smul_eq_mul, mul_div_cancel₀ _ hb.ne']⟩
      rw [Set.mem_ofPred_eq, ← hasEigenvalue_smul_iff H hb.ne', mul_div_cancel₀ _ hb.ne']
      exact hν
    · rintro ⟨μ, hμ, rfl⟩
      exact (hasEigenvalue_smul_iff H hb.ne' μ).2 hμ
  rw [groundEnergy, hset, Real.sInf_smul_of_nonneg hb.le, groundEnergy, smul_eq_mul]

/-- A non-zero real multiple of an operator on a Hilbert space is Hermitian exactly when the
operator is. -/
theorem isSelfAdjoint_ofReal_smul_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (H : F →L[ℂ] F) {b : ℝ} (hb : b ≠ 0) :
    IsSelfAdjoint ((b : ℂ) • H) ↔ IsSelfAdjoint H := by
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  constructor
  · intro h
    have h2 := (hr b⁻¹).smul h
    rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hb, Complex.ofReal_one, one_smul] at h2
  · exact fun h => (hr b).smul h

/-- The ground space of an operator on `ℂ^ι` does not change when the operator is rescaled by
`b > 0`. -/
theorem groundSpace_smul {ι : Type*} [Fintype ι]
    (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) {b : ℝ} (hb : 0 < b) :
    groundSpace ((b : ℂ) • H) = groundSpace H := by
  by_cases hH : IsSelfAdjoint H
  · rw [groundSpace_eq_eigenspace hH,
      groundSpace_eq_eigenspace ((isSelfAdjoint_ofReal_smul_iff H hb.ne').mpr hH),
      groundEnergy_smul H hb, eigenspace_smul H hb.ne']
  · rw [groundSpace_of_not_isSelfAdjoint hH,
      groundSpace_of_not_isSelfAdjoint (mt (isSelfAdjoint_ofReal_smul_iff H hb.ne').mp hH)]

end Levels

end Quantum
