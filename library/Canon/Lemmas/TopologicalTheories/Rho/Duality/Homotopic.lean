/-
Locally homotopic matrices, and the symmetrisation of a duality.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalCommute
import Canon.Lemmas.TopologicalFour.LTwoSignature.PoincareAlgebra
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.Abel

/-!
# Symmetrising a duality on matrices

Rational matrices are locally homotopic, for two differentials, if their difference is `L H + H R`
with `H` local.  If a chain map `P` to the dual and a chain map `χ` back have both `P χ` and
`Pᵀ χ` homotopic to a transposed endomorphism `t` up to a matrix on a top part which they do not
meet, and both see only `t`, then the symmetrisations of `P` and `χ` form a hermitian pair with
`φ ψ φ ≃ φ`.

## Main definitions

* `FarTopology.Rho.Duality.IsHomotopicWithin`: the relation.
* `FarTopology.Rho.Duality.IsSupportedIn`: matrices on a part of the indices.
* `FarTopology.Rho.Duality.symmetrise`: half the sum of a matrix and its transpose.

## Main results

* `FarTopology.Rho.Duality.exists_symmetrised`: the hermitian pair.
-/

open Matrix TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho.Duality

variable {X : Type*} [PseudoMetricSpace X] {J : Type} [Fintype J] [DecidableEq J] {p : J → X}

omit [Fintype J] [DecidableEq J] in
/-- The transpose of a local matrix is local. -/
theorem isLocal_transpose {r : ℝ} {A : Matrix J J ℚ} (h : IsLocal p p r A) :
    IsLocal p p r Aᵀ :=
  fun i j hij => dist_comm (p i) (p j) ▸ h j i hij

/-- The matrices `a` and `b` are homotopic for the differentials `L`, `R` by an `r`-local
matrix. -/
def IsHomotopicWithin (p : J → X) (r : ℝ) (L R a b : Matrix J J ℚ) : Prop :=
  ∃ H, IsLocal p p r H ∧ a - b = L * H + H * R

namespace IsHomotopicWithin

variable {r s : ℝ} {L R a b c L' R' : Matrix J J ℚ}

omit [DecidableEq J] in
/-- A larger radius serves as well. -/
theorem mono (h : IsHomotopicWithin p r L R a b) (hrs : r ≤ s) :
    IsHomotopicWithin p s L R a b :=
  let ⟨H, hH, e⟩ := h
  ⟨H, hH.mono hrs, e⟩

omit [DecidableEq J] in
/-- The relation is symmetric. -/
theorem symm (h : IsHomotopicWithin p r L R a b) : IsHomotopicWithin p r L R b a :=
  let ⟨H, hH, e⟩ := h
  ⟨-H, hH.neg, by rw [← neg_sub, e, Matrix.mul_neg, Matrix.neg_mul, neg_add]⟩

omit [DecidableEq J] in
/-- The relation is transitive. -/
theorem trans (h : IsHomotopicWithin p r L R a b) (h' : IsHomotopicWithin p r L R b c) :
    IsHomotopicWithin p r L R a c :=
  let ⟨H, hH, e⟩ := h
  let ⟨K, hK, e'⟩ := h'
  ⟨H + K, hH.add hK, by rw [← sub_add_sub_cancel a b c, e, e', mul_add, add_mul]; abel⟩

omit [DecidableEq J] in
/-- Transposition exchanges the differentials. -/
theorem transpose (h : IsHomotopicWithin p r L R a b) :
    IsHomotopicWithin p r Rᵀ Lᵀ aᵀ bᵀ :=
  let ⟨H, hH, e⟩ := h
  ⟨Hᵀ, isLocal_transpose hH, by
    rw [← Matrix.transpose_sub, e, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, add_comm]⟩

omit [DecidableEq J] in
/-- A local chain map may be multiplied from the left. -/
theorem mul_left (h : IsHomotopicWithin p r L R a b) (hc : IsLocal p p s c)
    (hL : c * L = L' * c) : IsHomotopicWithin p (s + r) L' R (c * a) (c * b) :=
  let ⟨H, hH, e⟩ := h
  ⟨c * H, hc.mul hH, by
    rw [← mul_sub, e, mul_add, ← mul_assoc, hL, mul_assoc, mul_assoc c H R]⟩

omit [DecidableEq J] in
/-- A local chain map may be multiplied from the right. -/
theorem mul_right (h : IsHomotopicWithin p r L R a b) (hc : IsLocal p p s c)
    (hR : R * c = c * R') : IsHomotopicWithin p (r + s) L R' (a * c) (b * c) :=
  let ⟨H, hH, e⟩ := h
  ⟨H * c, hH.mul hc, by
    rw [← sub_mul, e, add_mul, mul_assoc H R, hR, mul_assoc, mul_assoc H c]⟩

omit [DecidableEq J] in
/-- Half sums of homotopic matrices are homotopic to the common partner. -/
theorem half_add (h : IsHomotopicWithin p r L R a c) (h' : IsHomotopicWithin p r L R b c) :
    IsHomotopicWithin p r L R ((1 / 2 : ℚ) • (a + b)) c :=
  let ⟨H, hH, e⟩ := h
  let ⟨K, hK, e'⟩ := h'
  ⟨(1 / 2 : ℚ) • (H + K), (hH.add hK).smul _, by
    rw [show (1 / 2 : ℚ) • (a + b) - c = (1 / 2 : ℚ) • ((a - c) + (b - c)) by module, e, e']
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
    module⟩

omit [DecidableEq J] in
/-- Every matrix is homotopic to itself. -/
theorem refl (p : J → X) (r : ℝ) (L R a : Matrix J J ℚ) : IsHomotopicWithin p r L R a a :=
  ⟨0, isLocal_zero r, by simp⟩

end IsHomotopicWithin

/-- The nonzero entries of the matrix have both indices in `S`. -/
def IsSupportedIn (S : J → Prop) (A : Matrix J J ℚ) : Prop :=
  ∀ i j, A i j ≠ 0 → S i ∧ S j

omit [Fintype J] [DecidableEq J] in
/-- The transpose lives on the same part. -/
theorem IsSupportedIn.transpose {S : J → Prop} {A : Matrix J J ℚ} (h : IsSupportedIn S A) :
    IsSupportedIn S Aᵀ :=
  fun i j hij => (h j i hij).symm

omit [DecidableEq J] in
/-- Matrices on disjoint parts multiply to zero. -/
theorem IsSupportedIn.mul_eq_zero {S T : J → Prop} {A B : Matrix J J ℚ} (hA : IsSupportedIn S A)
    (hB : IsSupportedIn T B) (hST : ∀ i, S i → ¬T i) : A * B = 0 := by
  refine Matrix.ext fun i j => Finset.sum_eq_zero fun k _ => ?_
  by_contra hne
  exact hST k (hA i k (left_ne_zero_of_mul hne)).2 (hB k j (right_ne_zero_of_mul hne)).1

/-- Half the sum of a matrix and its transpose. -/
def symmetrise (A : Matrix J J ℚ) : Matrix J J ℚ :=
  (1 / 2 : ℚ) • (A + Aᵀ)

omit [Fintype J] [DecidableEq J] in
/-- It is symmetric. -/
theorem transpose_symmetrise (A : Matrix J J ℚ) : (symmetrise A)ᵀ = symmetrise A := by
  rw [symmetrise, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

omit [Fintype J] [DecidableEq J] in
/-- It is local if the matrix is. -/
theorem isLocal_symmetrise {r : ℝ} {A : Matrix J J ℚ} (h : IsLocal p p r A) :
    IsLocal p p r (symmetrise A) :=
  (h.add (isLocal_transpose h)).smul _

/-- **The symmetrised duality.** -/
theorem exists_symmetrised {S T : J → Prop} (hST : ∀ i, S i → ¬T i) {r : ℝ} (hr : 0 ≤ r)
    {d t P χ : Matrix J J ℚ} (hdd : d * d = 0) (hP : dᵀ * P = P * d)
    (hχ : d * χ = χ * dᵀ) (hPl : IsLocal p p r P) (hχl : IsLocal p p r χ)
    (hPS : IsSupportedIn S P) (hχS : IsSupportedIn S χ)
    (htP : IsHomotopicWithin p r dᵀ d (tᵀ * P) P)
    (htχ : IsHomotopicWithin p r d dᵀ (t * χ) χ)
    (h₁ : ∃ H E, IsLocal p p r H ∧ IsSupportedIn T E ∧
      P * χ - tᵀ = dᵀ * H + H * dᵀ + E)
    (h₂ : ∃ H E, IsLocal p p r H ∧ IsSupportedIn T E ∧
      Pᵀ * χ - tᵀ = dᵀ * H + H * dᵀ + E) :
    HermitianPair d (symmetrise P) (symmetrise χ) ∧
      IsHomotopicWithin p (10 * r) dᵀ d
        (symmetrise P * symmetrise χ * symmetrise P) (symmetrise P) ∧
      IsHomotopicWithin p (10 * r) dᵀ d (symmetrise P) P := by
  obtain ⟨H₁, E₁, hH₁, hE₁, e₁⟩ := h₁
  obtain ⟨H₂, E₂, hH₂, hE₂, e₂⟩ := h₂
  have hPT : dᵀ * Pᵀ = Pᵀ * d := by
    rw [← Matrix.transpose_mul, ← hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hχT : d * χᵀ = χᵀ * dᵀ := by
    have h := congrArg Matrix.transpose hχ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at h
    exact h.symm
  have hPTl : IsLocal p p r Pᵀ := isLocal_transpose hPl
  have hχTl : IsLocal p p r χᵀ := isLocal_transpose hχl
  have e₂' : χᵀ * P - t = d * H₂ᵀ + H₂ᵀ * d + E₂ᵀ := by
    have h := congrArg Matrix.transpose e₂
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose] at h
    rw [h]
    abel
  -- the symmetry of the inverse
  have hχsym : IsHomotopicWithin p (4 * r) d dᵀ χᵀ χ := by
    have s1 : IsHomotopicWithin p (4 * r) d dᵀ χᵀ (χᵀ * tᵀ) := by
      have h := (htχ.transpose.mono (show r ≤ 4 * r by linarith)).symm
      rwa [Matrix.transpose_transpose, Matrix.transpose_mul] at h
    have s2 : IsHomotopicWithin p (4 * r) d dᵀ (χᵀ * (P * χ)) (χᵀ * tᵀ) := by
      refine ⟨χᵀ * H₁, (hχTl.mul hH₁).mono (by linarith), ?_⟩
      rw [← mul_sub, e₁, mul_add, (hχS.transpose.mul_eq_zero hE₁ hST), add_zero, mul_add,
        ← mul_assoc, ← hχT, mul_assoc, mul_assoc χᵀ H₁]
    have s3 : IsHomotopicWithin p (4 * r) d dᵀ (χᵀ * (P * χ)) (t * χ) := by
      refine ⟨H₂ᵀ * χ, ((isLocal_transpose hH₂).mul hχl).mono (by linarith), ?_⟩
      rw [← mul_assoc, ← sub_mul, e₂', add_mul,
        hE₂.transpose.mul_eq_zero hχS (fun i h h' => hST i h' h), add_zero, add_mul, mul_assoc,
        mul_assoc H₂ᵀ d, hχ, ← mul_assoc H₂ᵀ χ]
    exact s1.trans (s2.symm.trans (s3.trans (htχ.mono (by linarith))))
  -- the symmetry of the product
  have hPsym : IsHomotopicWithin p (6 * r) dᵀ d Pᵀ P := by
    have s1 : IsHomotopicWithin p (6 * r) dᵀ d Pᵀ (Pᵀ * t) := by
      have h := (htP.transpose.mono (show r ≤ 6 * r by linarith)).symm
      rwa [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at h
    have s2 : IsHomotopicWithin p (6 * r) dᵀ d (Pᵀ * (χᵀ * P)) (Pᵀ * t) := by
      refine ⟨Pᵀ * H₂ᵀ, (hPTl.mul (isLocal_transpose hH₂)).mono (by linarith), ?_⟩
      rw [← mul_sub, e₂', mul_add, hPS.transpose.mul_eq_zero hE₂.transpose hST, add_zero,
        mul_add, ← mul_assoc, ← hPT, mul_assoc, mul_assoc Pᵀ H₂ᵀ]
    have s3 : IsHomotopicWithin p (6 * r) dᵀ d (Pᵀ * (χᵀ * P)) (Pᵀ * (χ * P)) := by
      have h := (hχsym.mul_right hPl hP).mul_left hPTl hPT.symm
      exact h.mono (by linarith)
    have s4 : IsHomotopicWithin p (6 * r) dᵀ d (Pᵀ * (χ * P)) (tᵀ * P) := by
      refine ⟨H₂ * P, (hH₂.mul hPl).mono (by linarith), ?_⟩
      rw [← mul_assoc, ← sub_mul, e₂, add_mul, hE₂.mul_eq_zero hPS (fun i h h' => hST i h' h),
        add_zero, add_mul, mul_assoc, mul_assoc H₂ dᵀ, hP, ← mul_assoc H₂ P]
    exact s1.trans (s2.symm.trans (s3.trans (s4.trans (htP.mono (by linarith)))))
  set φ := symmetrise P with hφdef
  set ψ := symmetrise χ with hψdef
  have hφP : IsHomotopicWithin p (6 * r) dᵀ d φ P :=
    (IsHomotopicWithin.refl p _ _ _ P).half_add hPsym
  have hψχ : IsHomotopicWithin p (4 * r) d dᵀ ψ χ :=
    (IsHomotopicWithin.refl p _ _ _ χ).half_add hχsym
  have hφd : dᵀ * φ = φ * d := by
    rw [hφdef, symmetrise, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hP, hPT]
  have hψd : d * ψ = ψ * dᵀ := by
    rw [hψdef, symmetrise, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hχ, hχT]
  have hψl : IsLocal p p r ψ := isLocal_symmetrise hχl
  have hφl : IsLocal p p r φ := isLocal_symmetrise hPl
  have hstar : ∀ A : Matrix J J ℚ, star A = Aᵀ := fun A => by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨⟨hdd, ?_, ?_, ?_, ?_⟩, ?_, hφP.mono (by linarith)⟩
  · rw [hstar, transpose_symmetrise]
  · rw [hstar, transpose_symmetrise]
  · rw [hstar]
    exact hφd
  · rw [hstar]
    exact hψd
  have hψφ : d * (ψ * φ) = ψ * φ * d := by rw [← mul_assoc, hψd, mul_assoc, hφd, mul_assoc]
  have a1 : IsHomotopicWithin p (10 * r) dᵀ d (φ * ψ * φ) (P * ψ * φ) := by
    have h := (hφP.mul_right (hψl.mul hφl) hψφ).mono (show 6 * r + (r + r) ≤ 10 * r by linarith)
    simpa only [mul_assoc] using h
  have a2 : IsHomotopicWithin p (10 * r) dᵀ d (P * ψ * φ) (P * χ * φ) := by
    have h := ((hψχ.mul_right hφl hφd).mul_left hPl hP.symm).mono
      (show r + (4 * r + r) ≤ 10 * r by linarith)
    simpa only [mul_assoc] using h
  have a3 : IsHomotopicWithin p (10 * r) dᵀ d (P * χ * φ) (P * χ * P) := by
    refine (hφP.mul_left (hPl.mul hχl) (L' := dᵀ) ?_).mono (by linarith)
    rw [mul_assoc, ← hχ, ← mul_assoc, ← hP, mul_assoc]
  have a4 : IsHomotopicWithin p (10 * r) dᵀ d (P * χ * P) (tᵀ * P) := by
    refine ⟨H₁ * P, (hH₁.mul hPl).mono (by linarith), ?_⟩
    rw [← sub_mul, e₁, add_mul, hE₁.mul_eq_zero hPS (fun i h h' => hST i h' h), add_zero,
      add_mul, mul_assoc, mul_assoc H₁ dᵀ, hP, ← mul_assoc H₁ P]
  exact a1.trans (a2.trans (a3.trans (a4.trans ((htP.mono (by linarith)).trans
    (hφP.mono (by linarith)).symm))))

end FarTopology.Rho.Duality

end
