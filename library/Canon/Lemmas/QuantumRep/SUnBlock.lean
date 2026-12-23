/-
Representations of a genus two surface group in degree zero: an irreducible one in SU(2) and a
block diagonal one in SU(3).
-/
import Canon.Lemmas.QuantumRep.SUnDeformation

/-!
# Representations in degree zero

Both handles of the surface of genus two go to the same pair of anticommuting elements of
`SU(2)`, so that the product of the two commutators is `(-1) * (-1) = 1`.  In `SU(2)` this is
irreducible; followed by the embedding `A ↦ diag(A, 1)` into `SU(3)` it is reducible, although its
image is not abelian.
-/

noncomputable section

namespace QuantumRep.SUn.Deformation

open FlatConnection Matrix Complex

/-- The values `a₁, a₂ ↦ diag(i, -i)` and `b₁, b₂ ↦` the other quaternion, with trivial central
element. -/
def doubleValue : Option (Fin 2 × Fin 2) → specialUnitaryGroup (Fin 2) ℂ
  | none => (specialUnitaryCentre 2 0).1
  | some (_, w) => if w = 0 then quatI else quatJ

/-- The diagonal matrix `diag(i, -i, 1)`. -/
def blockI : specialUnitaryGroup (Fin 3) ℂ :=
  ⟨!![I, 0, 0; 0, -I, 0; 0, 0, 1], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_three]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]⟩

/-- The matrix with rows `(0, 1, 0)`, `(-1, 0, 0)` and `(0, 0, 1)`. -/
def blockJ : specialUnitaryGroup (Fin 3) ℂ :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 1], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_three]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]⟩

/-- The values of `doubleValue` followed by the embedding of `SU(2)` in the upper left block of
`SU(3)`. -/
def blockValue : Option (Fin 2 × Fin 2) → specialUnitaryGroup (Fin 3) ℂ
  | none => (specialUnitaryCentre 3 0).1
  | some (_, w) => if w = 0 then blockI else blockJ

/-- In degree zero the central element is the identity. -/
theorem centre_zero (n : ℕ) [NeZero n] : (specialUnitaryCentre n 0).1 = 1 := by
  refine Subtype.ext ?_
  simp [specialUnitaryCentre]

/-- A family with values `a, b, a, b` on the handles, with `[a, b]² = 1`, is a representation of
degree zero. -/
theorem mem_of_commutator {n : ℕ} [NeZero n] (a b : specialUnitaryGroup (Fin n) ℂ)
    (hab : a * b * a⁻¹ * b⁻¹ * (a * b * a⁻¹ * b⁻¹) = 1)
    (f : Option (Fin 2 × Fin 2) → specialUnitaryGroup (Fin n) ℂ)
    (hn : f none = (specialUnitaryCentre n 0).1) (ha : ∀ i, f (some (i, 0)) = a)
    (hb : ∀ i, f (some (i, 1)) = b) :
    f ∈ centralHolonomyVariety 2 _ (specialUnitaryCentre n 0) := by
  refine ⟨fun r hr => ?_, hn⟩
  rcases hr with rfl | ⟨x, rfl⟩
  · rw [FreeGroup.map.mk, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_mk,
      hn, centre_zero, inv_one, mul_one]
    simpa [surfaceWord, List.finRange_succ, ha, hb, mul_assoc] using hab
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hn, centre_zero, one_mul, inv_one,
      mul_one, mul_inv_cancel]

/-- `doubleValue` is a representation of degree zero. -/
theorem doubleValue_mem :
    doubleValue ∈ centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0) := by
  refine mem_of_commutator quatI quatJ ?_ _ rfl (fun i => rfl) fun i => rfl
  refine Subtype.ext ?_
  have h : ((quatI * quatJ * quatI⁻¹ * quatJ⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    show !![I, 0; 0, -I] * !![0, 1; -1, 0] * star !![I, 0; 0, -I] *
      star !![(0 : ℂ), 1; -1, 0] = -1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [Submonoid.coe_mul, h, neg_mul_neg, one_mul]
  rfl

/-- `blockValue` is a representation of degree zero. -/
theorem blockValue_mem :
    blockValue ∈ centralHolonomyVariety 2 _ (specialUnitaryCentre 3 0) := by
  refine mem_of_commutator blockI blockJ ?_ _ rfl (fun i => rfl) fun i => rfl
  refine Subtype.ext ?_
  have h : ((blockI * blockJ * blockI⁻¹ * blockJ⁻¹ : specialUnitaryGroup (Fin 3) ℂ) :
      Matrix (Fin 3) (Fin 3) ℂ) = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
    show !![I, 0, 0; 0, -I, 0; 0, 0, 1] * !![0, 1, 0; -1, 0, 0; 0, 0, 1] *
      star !![I, 0, 0; 0, -I, 0; 0, 0, 1] * star !![(0 : ℂ), 1, 0; -1, 0, 0; 0, 0, 1] =
        !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  rw [Submonoid.coe_mul, h]
  show _ = (1 : Matrix (Fin 3) (Fin 3) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- `doubleValue` is irreducible: its first handle is that of the deformations. -/
theorem doubleValue_irreducible : IsIrreducible doubleValue :=
  ⟨two_pos, fun W hW => (deformationValue_irreducible 0 0).2 W fun x v hv => by
    have hc : ((specialUnitaryCentre 2 1).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ W := by
      rw [centre_val, neg_mulVec, one_mulVec]
      exact W.neg_mem hv
    rcases x with _ | ⟨i, w⟩
    · exact hc
    · fin_cases i
      · fin_cases w
        · exact hW (some (0, 0)) v hv
        · exact hW (some (0, 1)) v hv
      · have h1 : diagonalPhase 0 = 1 := Subtype.ext (by simp [diagonalPhase, ← Matrix.one_fin_two])
        simpa [deformationValue, h1] using hv⟩

/-- The image of `blockValue` is not abelian. -/
theorem blockValue_not_commute :
    blockValue (some (0, 0)) * blockValue (some (0, 1)) ≠
      blockValue (some (0, 1)) * blockValue (some (0, 0)) := by
  intro h
  have h1 : (!![I, 0, 0; 0, -I, 0; 0, 0, 1] * !![0, 1, 0; -1, 0, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℂ) =
      !![0, 1, 0; -1, 0, 0; 0, 0, 1] * !![I, 0, 0; 0, -I, 0; 0, 0, 1] :=
    congrArg Subtype.val h
  have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 1).im) h1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h2
  norm_num at h2

end QuantumRep.SUn.Deformation

end
