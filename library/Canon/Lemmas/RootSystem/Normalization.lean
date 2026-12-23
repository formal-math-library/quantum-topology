/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tilting.Linkage.Separation
import Canon.RootSystem.Highest
import Canon.QuantumInvariant.WeightForm
import Canon.Verlinde.Basic

/-!
# Multiples of a symmetrizer

Two Cartan data with the same Cartan matrix whose symmetrizers differ by a positive factor have
the same roots, Weyl group, characters, dual Coxeter number, weights of a level and characters
of the torus at a level.  A datum of finite type that is indecomposable is such a multiple of a
normalised one, that is of a simple datum.

## Main definitions

* `QuantumGroup.CartanDatum.IsMultiple`: the symmetrizer is a multiple.

## Main results

* `QuantumGroup.CartanDatum.exists_isMultiple_isSimple`: the normalised datum.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

variable {I : Type*} {C C' : CartanDatum I}

/-- The data `C` and `C'` have the same Cartan matrix and the symmetrizer of `C` is `m` times
that of `C'`. -/
structure IsMultiple (C C' : CartanDatum I) (m : ℕ) : Prop where
  /-- The Cartan matrices agree. -/
  cartan_eq : C'.cartan = C.cartan
  /-- The symmetrizers differ by the factor. -/
  d_eq : ∀ i, C.d i = m * C'.d i
  /-- The factor is positive. -/
  pos : 0 < m

namespace IsMultiple

variable {m : ℕ} (h : IsMultiple C C' m)

include h

/-- The Weyl groups agree. -/
theorem weylGroup_eq : C'.weylGroup = C.weylGroup := by
  unfold weylGroup simpleReflection simpleRoot
  rw [h.cartan_eq]

/-- The alternants of the weights agree. -/
theorem weylAlternant_eq (x : I → ℤ) : C'.weylAlternant x = C.weylAlternant x := by
  unfold weylAlternant
  rw [h.weylGroup_eq]

/-- The Weyl characters agree. -/
theorem weylCharacter_eq (x : I → ℤ) : C'.weylCharacter x = C.weylCharacter x := by
  classical
  have key : ∀ a b : AddMonoidAlgebra ℤ (I → ℤ), ∀ a' b', a' = a → b' = b →
      (if h : a' ≠ 0 ∧ ∃ χ, a' * χ = b' then h.2.choose else 0) =
        if h : a ≠ 0 ∧ ∃ χ, a * χ = b then h.2.choose else 0 := by
    rintro a b a' b' rfl rfl
    rfl
  exact key _ _ _ _ (h.weylAlternant_eq _) (h.weylAlternant_eq _)

variable [Fintype I]

/-- The weights of elements of the root lattice agree. -/
theorem toWeight_eq : C'.toWeight = C.toWeight := by
  funext β
  unfold toWeight simpleRoot
  rw [h.cartan_eq]

/-- The roots agree. -/
theorem roots_eq : C'.roots = C.roots := by
  unfold roots IsSimpleReflection
  rw [h.toWeight_eq]

/-- The highest roots agree. -/
theorem highestRoot_eq : C'.highestRoot = C.highestRoot := by
  unfold highestRoot
  rw [h.roots_eq]

/-- The invariant forms differ by the factor. -/
theorem form_eq (β x : I → ℤ) : C.form β x = m * C'.form β x := by
  simp only [form, Finset.mul_sum, h.d_eq, Nat.cast_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The square lengths differ by the factor. -/
theorem rootNorm_eq (β : I → ℤ) : C.rootNorm β = m * C'.rootNorm β := by
  rw [rootNorm, h.form_eq, rootNorm, h.toWeight_eq]

/-- The pairings with coroots agree. -/
theorem corootPairing_eq (β x : I → ℤ) : C'.corootPairing β x = C.corootPairing β x := by
  simp only [corootPairing, h.form_eq, h.rootNorm_eq]
  rw [mul_left_comm, Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast h.pos)]

/-- The dual Coxeter numbers agree. -/
theorem dualCoxeterNumber_eq : C'.dualCoxeterNumber = C.dualCoxeterNumber := by
  simp only [dualCoxeterNumber, h.highestRoot_eq, h.corootPairing_eq, show C'.rho = C.rho from rfl]

/-- Being of finite type does not depend on the factor. -/
theorem isFiniteType_iff : C'.IsFiniteType ↔ C.IsFiniteType := by
  refine forall₂_congr fun β _ => ?_
  rw [h.rootNorm_eq]
  exact (mul_pos_iff_of_pos_left (by exact_mod_cast h.pos)).symm

/-- Being indecomposable does not depend on the factor. -/
theorem isIndecomposable_iff : C'.IsIndecomposable ↔ C.IsIndecomposable := by
  rw [IsIndecomposable, IsIndecomposable, h.cartan_eq]

/-- The weights of a level agree. -/
theorem levelWeights_eq (k : ℕ) : Verlinde.levelWeights C' k = Verlinde.levelWeights C k := by
  have hs : C'.levelWeights k = C.levelWeights k := by
    simp only [levelWeights, h.isFiniteType_iff, h.isIndecomposable_iff, h.highestRoot_eq,
      h.corootPairing_eq, show C'.IsDominant = C.IsDominant from rfl]
  unfold Verlinde.levelWeights
  rw [hs]

/-- The entries of the normalized form on coroots agree. -/
theorem cartan_mul_rootNorm_div (i i' : I) :
    ((C'.cartan i i' : ℝ) * C'.rootNorm C'.highestRoot / (2 * C'.d i') : ℝ) =
      (C.cartan i i' : ℝ) * C.rootNorm C.highestRoot / (2 * C.d i') := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [h.cartan_eq, h.highestRoot_eq, h.rootNorm_eq, h.d_eq]
  push_cast
  field_simp

variable [DecidableEq I]

/-- The characters of the torus at a level agree. -/
theorem torusCharacter_eq (k : ℕ) (μ σ : I → ℤ) :
    Verlinde.torusCharacter C' k μ σ = Verlinde.torusCharacter C k μ σ := by
  have hs : C.scaledWeightForm μ (σ + C.rho) = m * C'.scaledWeightForm μ (σ + C'.rho) := by
    have hmat : Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate =
        (m : ℤ) • (Matrix.diagonal (fun i => (C'.d i : ℤ)) * C'.cartan.adjugate) := by
      rw [← smul_mul_assoc, ← Matrix.diagonal_smul, h.cartan_eq]
      congr 2
      funext i
      simp [h.d_eq i]
    rw [scaledWeightForm, hmat, Matrix.smul_mulVec, dotProduct_smul, scaledWeightForm, smul_eq_mul]
    rfl
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [Verlinde.torusCharacter, Verlinde.torusCharacter, hs, h.highestRoot_eq, h.rootNorm_eq,
    h.dualCoxeterNumber_eq, index, index, h.cartan_eq]
  congr 1
  push_cast
  field_simp

/-- The classes of the weights at a level agree. -/
theorem simpleClass_eq (k : ℕ) (x : I → ℤ) (σ : {σ // σ ∈ Verlinde.levelWeights C k})
    (σ' : {σ // σ ∈ Verlinde.levelWeights C' k}) (hσ : σ'.1 = σ.1) :
    Verlinde.simpleClass C' k x σ' = Verlinde.simpleClass C k x σ := by
  simp only [Verlinde.simpleClass, h.weylCharacter_eq, h.torusCharacter_eq, hσ]

end IsMultiple

/-- **An indecomposable datum of finite type is a multiple of a simple one.** -/
theorem exists_isMultiple_isSimple [Fintype I] (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    ∃ (C' : CartanDatum I) (m : ℕ), IsMultiple C C' m ∧ C'.IsSimple := by
  classical
  have := hI.1
  obtain ⟨i₀, -, hmin⟩ := Finset.univ.exists_min_image C.d Finset.univ_nonempty
  have hdvd : ∀ i, C.d i₀ ∣ C.d i := fun i => by
    obtain ⟨r, hr, h | h⟩ := hC.exists_d_eq_mul hI i₀ i
    · exact ⟨r, by rw [h, mul_comm]⟩
    · have hle := hmin i (Finset.mem_univ i)
      rcases hr with rfl | rfl | rfl
      · exact ⟨1, by omega⟩
      all_goals exfalso; have := C.d_pos i; omega
  have hm : 0 < C.d i₀ := C.d_pos i₀
  let C' : CartanDatum I :=
    { cartan := C.cartan
      d := fun i => C.d i / C.d i₀
      cartan_diag := C.cartan_diag
      cartan_nonpos := C.cartan_nonpos
      d_pos := fun i => Nat.div_pos (Nat.le_of_dvd (C.d_pos i) (hdvd i)) hm
      symm := fun i j => by
        refine mul_left_cancel₀ (show (C.d i₀ : ℤ) ≠ 0 by exact_mod_cast hm.ne') ?_
        rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
          Nat.mul_div_cancel' (hdvd i), Nat.mul_div_cancel' (hdvd j)]
        exact C.symm i j }
  have h : IsMultiple C C' (C.d i₀) :=
    ⟨rfl, fun i => (Nat.mul_div_cancel' (hdvd i)).symm, hm⟩
  exact ⟨C', _, h, h.isFiniteType_iff.2 hC, h.isIndecomposable_iff.2 hI, i₀, Nat.div_self hm⟩

end QuantumGroup.CartanDatum
