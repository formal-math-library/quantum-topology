/-
The extended symmetry group of a stabilization is an extension of the group of two elements.
-/
import Canon.Lemmas.SymmetryType.ExtendedGroup
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The extended symmetry group as an extension

Let `(H_m, ρ_m, i_m)` be a stabilization of a symmetry type, with extended groups `Ĥ_m`.  The
kernel of the sign `Ĥ_m → {±1}` is a copy of `H_m`: the elements of `Ĥ_m` of sign `1` lie over the
matrices `diag(A, I₃)` of `O(m + 3)`, the image of `H_m` in `H_{m+3}` lies over the matrices
`diag(I₃, A)`, and a permutation matrix of determinant `1`, or its product with `diag(I, -I₃)`,
conjugates the second kind to the first.  Lifting this matrix to `H_{m+3}` gives an injective
homomorphism `j : H_m → Ĥ_m` over `A ↦ (1, A)` whose image is the kernel of the sign.  The
homomorphism depends on the lift.

## Main statements

* `SymmetryType.exists_conj_succEmbedding_eq_signBlock`: some orthogonal matrix of determinant `1`
  conjugates `diag(I₃, A)` to `diag(A, I₃)` for all `A`.
* `SymmetryType.Stabilization.exists_extendedGroup_hom`: the homomorphism `j`.
* `SymmetryType.Stabilization.exists_extendedGroup_hom_eq_conj`: the same, with the conjugation.
-/

open Matrix

universe u

namespace Matrix

variable {n : ℕ}

/-- The map of `Fin (n + 3)` that moves the last three indices to the front: `i ↦ i + 3` for
`i < n`, and `n + t ↦ t` for `t < 3`. -/
def frontThree (n : ℕ) : Fin (n + 3) → Fin (n + 3) :=
  Fin.addCases (fun i : Fin n => i.succ.succ.succ) ![0, Fin.succ 0, Fin.succ (Fin.succ 0)]

/-- The map `frontThree n` takes an index `i < n` to `i + 3`. -/
theorem frontThree_castAdd (i : Fin n) : frontThree n (Fin.castAdd 3 i) = i.succ.succ.succ :=
  Fin.addCases_left i

/-- The map `frontThree n` takes the index `n + t`, for `t < 3`, to `t`. -/
theorem frontThree_natAdd (t : Fin 3) :
    frontThree n (Fin.natAdd n t) = ![0, Fin.succ 0, Fin.succ (Fin.succ 0)] t :=
  Fin.addCases_right t

/-- As a natural number, the image under `frontThree n` of an index `i < n` is `i + 3`. -/
theorem val_frontThree_castAdd (i : Fin n) : (frontThree n (Fin.castAdd 3 i)).val = i.val + 3 := by
  rw [frontThree_castAdd]
  rfl

/-- As a natural number, the image under `frontThree n` of the index `n + t`, for `t < 3`, is `t`.
-/
theorem val_frontThree_natAdd (t : Fin 3) : (frontThree n (Fin.natAdd n t)).val = t.val := by
  rw [frontThree_natAdd]
  fin_cases t <;> rfl

/-- The map `frontThree n` is injective. -/
theorem frontThree_injective (n : ℕ) : Function.Injective (frontThree n) := by
  intro a b h
  have h' := congrArg Fin.val h
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      rw [val_frontThree_castAdd, val_frontThree_castAdd] at h'
      exact congrArg (Fin.castAdd 3) (Fin.ext (by omega))
    | right t =>
      rw [val_frontThree_castAdd, val_frontThree_natAdd] at h'
      omega
  | right s =>
    induction b using Fin.addCases with
    | left j =>
      rw [val_frontThree_castAdd, val_frontThree_natAdd] at h'
      omega
    | right t =>
      rw [val_frontThree_natAdd, val_frontThree_natAdd] at h'
      exact congrArg (Fin.natAdd n) (Fin.ext h')

/-- The matrix `diag(A, I₃)` is the matrix `diag(I₃, A)` with its last three indices moved to the
front. -/
theorem succDiag_frontThree (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin (n + 3)) :
    succDiag (succDiag (succDiag A)) (frontThree n a) (frontThree n b) =
      blockDiagThree A 1 a b := by
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      rw [frontThree_castAdd, frontThree_castAdd, blockDiagThree_castAdd_castAdd,
        succDiag_succ_succ, succDiag_succ_succ, succDiag_succ_succ]
    | right t =>
      rw [frontThree_castAdd, frontThree_natAdd, blockDiagThree_castAdd_natAdd]
      fin_cases t <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, succDiag_succ_zero, succDiag_succ_succ]
  | right s =>
    induction b using Fin.addCases with
    | left j =>
      rw [frontThree_castAdd, frontThree_natAdd, blockDiagThree_natAdd_castAdd]
      fin_cases s <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, succDiag_zero_succ, succDiag_succ_succ]
    | right t =>
      rw [frontThree_natAdd, frontThree_natAdd, blockDiagThree_natAdd_natAdd]
      fin_cases s <;> fin_cases t <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, succDiag_zero_zero, succDiag_zero_succ,
          succDiag_succ_zero, succDiag_succ_succ] <;> rfl

/-- The permutation of `Fin (n + 3)` that moves the last three indices to the front. -/
noncomputable def frontThreePerm (n : ℕ) : Equiv.Perm (Fin (n + 3)) :=
  Equiv.ofBijective (frontThree n) (Finite.injective_iff_bijective.1 (frontThree_injective n))

/-- Conjugation by a permutation matrix carries `diag(I₃, A)` to `diag(A, I₃)`. -/
theorem permMatrix_mul_succDiag_mul (A : Matrix (Fin n) (Fin n) ℝ) :
    (frontThreePerm n).permMatrix ℝ * succDiag (succDiag (succDiag A)) *
      ((frontThreePerm n).permMatrix ℝ)ᵀ = blockDiagThree A 1 := by
  rw [transpose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  exact succDiag_frontThree A a b

/-- The permutation matrix of a permutation of a finite type is orthogonal. -/
theorem permMatrix_mem_orthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    (σ : Equiv.Perm m) : σ.permMatrix ℝ ∈ orthogonalGroup m ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel,
    permMatrix_one]

end Matrix

namespace SymmetryType

open Matrix

/-- Some orthogonal matrix of determinant `1` conjugates `diag(I₃, A)` to `diag(A, I₃)` for all
orthogonal matrices `A` of size `n`. -/
theorem exists_conj_succEmbedding_eq_signBlock (n : ℕ) :
    ∃ W : orthogonalGroup (Fin (n + 3)) ℝ,
      (W : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).det = 1 ∧
        ∀ A : orthogonalGroup (Fin n) ℝ,
          W * orthogonalGroup.succEmbedding (n + 2) (orthogonalGroup.succEmbedding (n + 1)
            (orthogonalGroup.succEmbedding n A)) * W⁻¹ = signBlock n (1, A) := by
  let W₀ : orthogonalGroup (Fin (n + 3)) ℝ :=
    ⟨(frontThreePerm n).permMatrix ℝ, permMatrix_mem_orthogonalGroup _⟩
  have hW₀ : ∀ A : orthogonalGroup (Fin n) ℝ,
      W₀ * orthogonalGroup.succEmbedding (n + 2) (orthogonalGroup.succEmbedding (n + 1)
        (orthogonalGroup.succEmbedding n A)) * W₀⁻¹ = signBlock n (1, A) := by
    intro A
    refine Subtype.ext ?_
    have h := permMatrix_mul_succDiag_mul (A : Matrix (Fin n) (Fin n) ℝ)
    rw [coe_signBlock]
    simp only [Units.val_one, Int.cast_one]
    show (W₀ : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) *
      succDiag (succDiag (succDiag (A : Matrix (Fin n) (Fin n) ℝ))) *
        star (W₀ : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) = _
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact h
  have hdet : (W₀ : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).det *
      (W₀ : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).det = 1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin (n + 3)) ℝ).1 W₀.2)
    rwa [det_mul, det_transpose, det_one] at h
  rcases mul_self_eq_one_iff.1 hdet with h | h
  · exact ⟨W₀, h, hW₀⟩
  · refine ⟨signBlock n (-1, 1) * W₀, ?_, fun A => ?_⟩
    · rw [Submonoid.coe_mul, det_mul, h, coe_signBlock, det_blockDiagThree]
      simp only [OneMemClass.coe_one, det_one, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one]
      norm_num
    · calc signBlock n (-1, 1) * W₀ * orthogonalGroup.succEmbedding (n + 2)
            (orthogonalGroup.succEmbedding (n + 1) (orthogonalGroup.succEmbedding n A)) *
              (signBlock n (-1, 1) * W₀)⁻¹
          = signBlock n (-1, 1) * (W₀ * orthogonalGroup.succEmbedding (n + 2)
              (orthogonalGroup.succEmbedding (n + 1) (orthogonalGroup.succEmbedding n A)) *
                W₀⁻¹) * (signBlock n (-1, 1))⁻¹ := by group
        _ = signBlock n ((-1, 1) * (1, A) * (-1, 1)⁻¹) := by
          rw [hW₀ A, map_mul, map_mul, map_inv]
        _ = signBlock n (1, A) := by
          congr 1
          exact Prod.ext (by simp) (by simp)

end SymmetryType

namespace SymmetryType.Stabilization

open Matrix

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k : ℕ)

/-- The composite `i_{m+2} ∘ i_{m+1} ∘ i_m : H_m → H_{m+3}`. -/
def inclThree : T.group k →* T.group (k + 3) :=
  (T.incl (k + 2)).comp ((T.incl (k + 1)).comp (T.incl k))

/-- The representation of a stabilization takes `inclThree k h` to the image of `ρ k h` under three
successive block embeddings `A ↦ diag(1, A)`. -/
theorem ρ_inclThree (h : T.group k) :
    T.ρ (k + 3) (T.inclThree k h) =
      orthogonalGroup.succEmbedding (n + k + 2) (orthogonalGroup.succEmbedding (n + k + 1)
        (orthogonalGroup.succEmbedding (n + k) (T.ρ k h))) := by
  have h1 := T.ρ_incl k h
  have h2 := T.ρ_incl (k + 1) (T.incl k h)
  have h3 := T.ρ_incl (k + 2) (T.incl (k + 1) (T.incl k h))
  rw [h2, h1] at h3
  exact h3

/-- The composite `inclThree k` of three homomorphisms of a stabilization is injective. -/
theorem inclThree_injective : Function.Injective (T.inclThree k) :=
  (T.incl_injective (k + 2)).comp ((T.incl_injective (k + 1)).comp (T.incl_injective k))

/-- The composite `inclThree k` of three homomorphisms of a stabilization is continuous. -/
theorem continuous_inclThree : Continuous (T.inclThree k) :=
  (T.continuous_incl (k + 2)).comp ((T.continuous_incl (k + 1)).comp (T.continuous_incl k))

/-- The three squares over `A ↦ diag(I₃, A)` form a pullback. -/
theorem exists_inclThree_eq (g : T.group (k + 3)) (A : orthogonalGroup (Fin (n + k)) ℝ)
    (hg : T.ρ (k + 3) g = orthogonalGroup.succEmbedding (n + k + 2)
      (orthogonalGroup.succEmbedding (n + k + 1) (orthogonalGroup.succEmbedding (n + k) A))) :
    ∃ h, T.inclThree k h = g ∧ T.ρ k h = A := by
  obtain ⟨h₂, ⟨hi₂, hρ₂⟩, -⟩ := T.existsUnique_incl_eq (k + 2) g _ hg
  obtain ⟨h₁, ⟨hi₁, hρ₁⟩, -⟩ := T.existsUnique_incl_eq (k + 1) h₂ _ hρ₂
  obtain ⟨h₀, ⟨hi₀, hρ₀⟩, -⟩ := T.existsUnique_incl_eq k h₁ _ hρ₁
  exact ⟨h₀, by rw [← hi₂, ← hi₁, ← hi₀]; rfl, hρ₀⟩

/-- The homomorphism `j : H_m → Ĥ_m` over `A ↦ (1, A)` whose image is the kernel of the sign, with
an element `P` of `H_{m+3}` that conjugates the image of `H_m` in `H_{m+3}` to that of `j`. -/
theorem exists_extendedGroup_hom_eq_conj :
    ∃ (P : T.group (k + 3)) (j : T.group k →* T.extendedGroup k), Function.Injective j ∧
      Continuous j ∧ (∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) ∧
        (∀ g, (T.extendedHom k g).1 = 1 → ∃ h, j h = g) ∧
          ∀ h, T.extendedFst k (j h) = P * T.inclThree k h * P⁻¹ := by
  obtain ⟨W, hW, hconj⟩ := exists_conj_succEmbedding_eq_signBlock (n + k)
  obtain ⟨P, hP⟩ := T.exists_ρ_eq_of_det_eq_one (k + 3) W hW
  have hmem : ∀ h : T.group k,
      (P * T.inclThree k h * P⁻¹, ((1 : ℤˣ), T.ρ k h)) ∈ T.extendedGroup k := fun h => by
    rw [T.mem_extendedGroup_iff]
    show T.ρ (k + 3) (P * T.inclThree k h * P⁻¹) = signBlock (n + k) (1, T.ρ k h)
    rw [map_mul, map_mul, map_inv, hP, T.ρ_inclThree, hconj]
  let j : T.group k →* T.extendedGroup k :=
    { toFun := fun h => ⟨(P * T.inclThree k h * P⁻¹, ((1 : ℤˣ), T.ρ k h)), hmem h⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  refine ⟨P, j, fun a b hab => ?_, ?_, fun h => rfl, fun g hg => ?_, fun h => rfl⟩
  · have h1 : P * T.inclThree k a * P⁻¹ = P * T.inclThree k b * P⁻¹ :=
      congrArg (fun x : T.extendedGroup k => x.1.1) hab
    exact T.inclThree_injective k (mul_left_cancel (mul_right_cancel h1))
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk continuous_const
      (T.continuous_ρ k))) _
    exact (continuous_const.mul (T.continuous_inclThree k)).mul continuous_const
  · have hρ : T.ρ (k + 3) (P⁻¹ * T.extendedFst k g * P) =
        orthogonalGroup.succEmbedding (n + k + 2) (orthogonalGroup.succEmbedding (n + k + 1)
          (orthogonalGroup.succEmbedding (n + k) (T.extendedHom k g).2)) := by
      have h1 : T.extendedHom k g = (1, (T.extendedHom k g).2) := Prod.ext hg rfl
      rw [map_mul, map_mul, map_inv, hP, T.ρ_extendedFst, h1, ← hconj]
      group
    obtain ⟨h, hh, hρh⟩ := T.exists_inclThree_eq k _ _ hρ
    refine ⟨h, T.extendedFst_injective k ?_⟩
    show P * T.inclThree k h * P⁻¹ = T.extendedFst k g
    rw [hh]
    group

/-- The extended group `Ĥ_m` is an extension of `{±1}` by `H_m`: some injective continuous
homomorphism `j : H_m → Ĥ_m` lies over `A ↦ (1, A)` and has the kernel of the sign as its
image. -/
theorem exists_extendedGroup_hom :
    ∃ j : T.group k →* T.extendedGroup k, Function.Injective j ∧ Continuous j ∧
      (∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) ∧
        ∀ g, (T.extendedHom k g).1 = 1 → ∃ h, j h = g := by
  obtain ⟨-, j, hj, hc, hρ, hs, -⟩ := T.exists_extendedGroup_hom_eq_conj k
  exact ⟨j, hj, hc, hρ, hs⟩

end SymmetryType.Stabilization
