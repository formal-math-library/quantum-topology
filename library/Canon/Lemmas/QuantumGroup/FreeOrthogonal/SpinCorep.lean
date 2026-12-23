import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ClebschGordan
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Spin
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.WordPower

/-!
# The irreducible pieces of the tensor powers of a fundamental unitary

Let `w` be a unitary over a star algebra whose tensor powers have exactly the Temperley–Lieb
operators of a cup datum as intertwiners. Compressing the tensor powers to the pieces killed by all
contractions gives an irreducible family indexed by `ℕ`, starting with the trivial unitary and one
equivalent to `w`, which fuses with `w` by the rule of `SU(2)` and generates every tensor power.

## Main definitions

* `FreeOrth.spinRep`: the compression of the `k`-th tensor power to the `k`-th piece.
* `FreeOrth.spinOneIso`: the unitary identification of the first piece with `ℂⁿ`.

## Main results

* `FreeOrth.isIrreducibleFamily_spinRep`, `FreeOrth.hasStep_spinRep`,
  `FreeOrth.isGenerated_spinRep_wordPow`.
-/

noncomputable section

namespace FreeOrth

open Matrix CupData
open scoped Kronecker

variable {n k l : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The compression of the `k`-th tensor power of `w` to the piece killed by all contractions. -/
def spinRep (D : CupData n) (w : Matrix (Fin n) (Fin n) A) (k : ℕ) :
    Matrix (Fin (spinDim D k)) (Fin (spinDim D k)) A :=
  compress (spinIso D k) (wordPow w k)

/-- The first piece is all of `ℂⁿ`: the isometry onto it, read with rows in `Fin n`. -/
def spinOneIso (D : CupData n) : Matrix (Fin n) (Fin (spinDim D 1)) ℂ :=
  (spinIso D 1).submatrix (Equiv.funUnique (Fin 1) (Fin n)).symm id

/-- The identification of the first piece is isometric. -/
theorem spinOneIso_isometry (D : CupData n) : (spinOneIso D)ᴴ * spinOneIso D = 1 := by
  rw [spinOneIso, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id, spinIso_isometry]

/-- The identification of the first piece is surjective. -/
theorem spinOneIso_coisometry (D : CupData n) : spinOneIso D * (spinOneIso D)ᴴ = 1 := by
  rw [spinOneIso, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv,
    spinProj_eq_one D (by omega), submatrix_one_equiv]

variable (D : CupData n)

/-- The zeroth piece is trivial. -/
theorem spinRep_zero (w : Matrix (Fin n) (Fin n) A) : spinRep D w 0 = 1 := by
  rw [spinRep, compress, wordPow_zero, Matrix.mul_one, ← scalarMat_mul, spinIso_isometry,
    scalarMat_one]

/-- A piece with a factor added intertwines into the next tensor power. -/
theorem addFactor_mem_intertwiners {ι : Type*} [Fintype ι] (w : Matrix (Fin n) (Fin n) A)
    {v : Matrix ι ι A} {V : Matrix (Fin k → Fin n) ι ℂ}
    (hV : V ∈ intertwiners v (wordPow w k)) :
    addFactor V ∈ intertwiners (v ⊗ₖ w) (wordPow w (k + 1)) := by
  let e : (Fin (k + 1) → Fin n) ≃ (Fin k → Fin n) × Fin n :=
    ((Fin.snocEquiv fun _ => Fin n).symm.trans (Equiv.prodComm _ _))
  have h := submatrix_mem_intertwiners (Equiv.refl _) e
    (kronecker_mem_intertwiners hV (one_mem_intertwiners w))
  have e₁ : wordPow w (k + 1) = (wordPow w k ⊗ₖ w).submatrix e e := by
    ext I J
    exact wordPow_succ_apply' w I J
  have e₂ : addFactor V = (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix e id := by
    ext I a
    change (if I (Fin.last k) = a.2 then V (Fin.init I) a.1 else 0) =
      V (Fin.init I) a.1 * (1 : Matrix (Fin n) (Fin n) ℂ) (I (Fin.last k)) a.2
    simp [Matrix.one_apply]
  rw [e₁, e₂]
  simpa using h

variable [StarRing A] [StarModule ℂ A] {w : Matrix (Fin n) (Fin n) A}
  (hw : w ∈ unitary (Matrix (Fin n) (Fin n) A))
  (hTL : ∀ k l, TL D k l ≤ intertwiners (wordPow w k) (wordPow w l))

include hw hTL in
/-- Each piece is a unitary with the parametrisation as intertwiner into the tensor power. -/
theorem spinRep_mem (k : ℕ) :
    spinRep D w k ∈ unitary (Matrix (Fin (spinDim D k)) (Fin (spinDim D k)) A) ∧
      spinIso D k ∈ intertwiners (spinRep D w k) (wordPow w k) :=
  compress_mem (wordPow_mem_unitary w hw k) (spinIso_isometry D k)
    (hTL k k (spinProj_mem_TL D k))

include hw hTL in
/-- The pieces are irreducible and pairwise disjoint. -/
theorem isIrreducibleFamily_spinRep (hn : 2 ≤ n)
    (hfull : ∀ k l, intertwiners (wordPow w k) (wordPow w l) ≤ TL D k l) :
    IsIrreducibleFamily (spinRep D w) := by
  have key : ∀ i j, ∀ T ∈ intertwiners (spinRep D w i) (spinRep D w j),
      ∃ x ∈ TL D i j, (spinIso D j)ᴴ * x * spinIso D i = T := by
    intro i j T hT
    obtain ⟨hui, hWi⟩ := spinRep_mem D hw hTL i
    obtain ⟨-, hWj⟩ := spinRep_mem D hw hTL j
    refine ⟨spinIso D j * T * (spinIso D i)ᴴ, hfull i j (mul_mem_intertwiners
      (mul_mem_intertwiners hWj hT)
      (conjTranspose_mem_intertwiners hui (wordPow_mem_unitary w hw i) hWi)), ?_⟩
    simp only [Matrix.mul_assoc, spinIso_isometry, Matrix.mul_one]
    rw [← Matrix.mul_assoc, spinIso_isometry, Matrix.one_mul]
  refine ⟨fun k => (spinRep_mem D hw hTL k).1, fun k => ⟨⟨0, spinDim_pos D hn k⟩⟩,
    fun k T hT => ?_, fun i j hij T hT => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := key k k T hT
    exact spinIso_TL_spinIso hx
  · obtain ⟨x, hx, rfl⟩ := key i j T hT
    exact TL.eq_zero_of_ne hx hij (killed_spinIso D i) (killed_spinIso D j)

include hw hTL in
/-- The first piece is unitarily equivalent to `w`. -/
theorem spinOneIso_mem_intertwiners : spinOneIso D ∈ intertwiners (spinRep D w 1) w := by
  have h := submatrix_mem_intertwiners (Equiv.refl (Fin (spinDim D 1)))
    (Equiv.funUnique (Fin 1) (Fin n)).symm (spinRep_mem D hw hTL 1).2
  have e : w = (wordPow w 1).submatrix (Equiv.funUnique (Fin 1) (Fin n)).symm
      (Equiv.funUnique (Fin 1) (Fin n)).symm := by
    ext i j
    simp [wordPow_one_apply]
  rw [← e] at h
  simpa [spinOneIso] using h

include hw hTL in
/-- The piece `k + 1` tensored with the first piece splits into the pieces `k + 2` and `k`. -/
theorem hasStep_spinRep (hn : 2 ≤ n) : HasStep (spinRep D w) := by
  intro k
  obtain ⟨U, V, hUU, hVV, hUV, hsum, hSU, x, hx, hSV⟩ :=
    exists_spin_succ_decomp D k (spinDim_pos D hn _) (spinDim_pos D hn _)
  obtain ⟨hu, hW⟩ := spinRep_mem D hw hTL (k + 1)
  set S := addFactor (spinIso D (k + 1)) with hS
  set T : Matrix (Fin (spinDim D (k + 1)) × Fin n)
      (Fin (spinDim D (k + 1)) × Fin (spinDim D 1)) ℂ :=
    (1 : Matrix (Fin (spinDim D (k + 1))) (Fin (spinDim D (k + 1))) ℂ) ⊗ₖ spinOneIso D with hT
  have hu1 := (spinRep_mem D hw hTL 1).1
  have hTmem : T ∈
      intertwiners (spinRep D w (k + 1) ⊗ₖ spinRep D w 1) (spinRep D w (k + 1) ⊗ₖ w) :=
    kronecker_mem_intertwiners (one_mem_intertwiners _) (spinOneIso_mem_intertwiners D hw hTL)
  have hTT : T * Tᴴ = 1 := by
    rw [hT, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
      spinOneIso_coisometry, one_kronecker_one]
  have hTT' : Tᴴ * T = 1 := by
    rw [hT, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
      spinOneIso_isometry, one_kronecker_one]
  have hSmem : Tᴴ * Sᴴ ∈ intertwiners (wordPow w (k + 1 + 1))
      (spinRep D w (k + 1) ⊗ₖ spinRep D w 1) :=
    mul_mem_intertwiners
      (conjTranspose_mem_intertwiners (kronecker_mem_unitary hu hu1)
        (kronecker_mem_unitary hu hw) hTmem)
      (conjTranspose_mem_intertwiners (kronecker_mem_unitary hu hw) (wordPow_mem_unitary w hw _)
        (addFactor_mem_intertwiners w hW))
  have hSS : Sᴴ * S = 1 := by
    rw [hS, addFactor_conjTranspose_mul, spinIso_isometry, one_kronecker_one]
  refine ⟨Tᴴ * U, Tᴴ * V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Tᴴ * U = Tᴴ * Sᴴ * spinIso D (k + 2) := by
      rw [← hSU, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hSS, Matrix.one_mul]
    rw [h]
    exact mul_mem_intertwiners hSmem (spinRep_mem D hw hTL (k + 2)).2
  · have h : Tᴴ * V = Tᴴ * Sᴴ * (x * spinIso D k) := by
      rw [← hSV, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hSS, Matrix.one_mul]
    rw [h]
    exact mul_mem_intertwiners hSmem
      (mul_mem_intertwiners (hTL k (k + 2) hx) (spinRep_mem D hw hTL k).2)
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc T,
      hTT, Matrix.one_mul, hUU]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc T,
      hTT, Matrix.one_mul, hVV]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc T,
      hTT, Matrix.one_mul, hUV]
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, Matrix.mul_assoc Tᴴ, ← Matrix.mul_assoc V,
      ← Matrix.mul_add, ← Matrix.add_mul, hsum, Matrix.one_mul, hTT']

include hw hTL in
/-- Every tensor power is generated by the pieces. -/
theorem isGenerated_spinRep_wordPow (hn : 2 ≤ n)
    (hfull : ∀ k l, intertwiners (wordPow w k) (wordPow w l) ≤ TL D k l) (k : ℕ) :
    IsGenerated (spinRep D w) (wordPow w k) := by
  have : Unique (Fin (spinDim D 0)) := by
    rw [spinDim_of_lt_two D (k := 0) (by omega), pow_zero]
    infer_instance
  have hkron := isGenerated_kronecker (isIrreducibleFamily_spinRep D hw hTL hn hfull)
    (spinRep_zero D w) (hasStep_spinRep D hw hTL hn)
  induction k with
  | zero =>
    refine .of_cover (o := Unit) (fun _ => IsGenerated.member (spinRep D w) 0)
      (fun _ => spinIso D 0) (fun _ => (spinRep_mem D hw hTL 0).2) ?_
    simp [spinProj_eq_one D (k := 0) (by omega)]
  | succ k ih =>
    have hwg : IsGenerated (spinRep D w) w := by
      refine .of_cover (o := Unit) (fun _ => IsGenerated.member (spinRep D w) 1)
        (fun _ => spinOneIso D) (fun _ => spinOneIso_mem_intertwiners D hw hTL) ?_
      simp [spinOneIso_coisometry]
    refine .of_cover (o := Unit) (fun _ => ih.kronecker hkron hwg)
      (fun _ => addFactor (1 : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ))
      (fun _ => addFactor_mem_intertwiners w (one_mem_intertwiners _)) ?_
    simp [addFactor_mul_conjTranspose]

end FreeOrth
