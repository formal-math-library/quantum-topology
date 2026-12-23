import Canon.Other.Proofs.Lemmas.LinearAlgebra.MatchingExpansion
import Canon.Other.Proofs.Lemmas.LinearAlgebra.StableBlockClearing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Invariants of forms with a distinguished index set

Consider symmetric integer matrices with a unimodular first block and a fixed second index set. A
function of them that is unchanged by split entries `±1`, by slides over the first block and by
renaming it depends only on the Schur complement of the first block.

## Main results

* `Canon.apply_eq_schur`
* `Canon.apply_negCoordinate_congruence`: such a function does not see the signs of the first block.
-/

namespace Canon

open Matrix

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- A congruence by a matrix with vanishing lower left block acts on the first block alone. -/
theorem toBlocks₁₁_congruence {m : Type*} [Fintype m] (Q Λ : Matrix (m ⊕ σ) (m ⊕ σ) ℤ)
    (hQ : Q.toBlocks₂₁ = 0) :
    (Qᵀ * Λ * Q).toBlocks₁₁ = Q.toBlocks₁₁ᵀ * Λ.toBlocks₁₁ * Q.toBlocks₁₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks Q, ← fromBlocks_toBlocks Λ, hQ]
  simp [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_assoc]

/-- The Schur complement of the first block is kept by the congruences that fix the second
coordinates modulo the first. -/
theorem schur_congruence {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m m ℤ)
    (Y : Matrix m σ ℤ) (Λ : Matrix (m ⊕ σ) (m ⊕ σ) ℤ) (hA : IsUnit Λ.toBlocks₁₁.det)
    (hP : IsUnit P.det) :
    let Λ' := (fromBlocks P Y 0 1)ᵀ * Λ * fromBlocks P Y 0 1
    Λ'.toBlocks₂₂ - Λ'.toBlocks₂₁ * Λ'.toBlocks₁₁⁻¹ * Λ'.toBlocks₁₂ =
      Λ.toBlocks₂₂ - Λ.toBlocks₂₁ * Λ.toBlocks₁₁⁻¹ * Λ.toBlocks₁₂ := by
  obtain ⟨A, B, D, C, rfl⟩ : ∃ A B D C, Λ = fromBlocks A B D C :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Λ).symm⟩
  rw [toBlocks_fromBlocks₁₁] at hA
  simp only [fromBlocks_transpose, fromBlocks_multiply, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, transpose_zero,
    transpose_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero]
  have hPt : IsUnit Pᵀ.det := by rwa [det_transpose]
  have key : (Yᵀ * A + D) * P * (Pᵀ * A * P)⁻¹ * (Pᵀ * A * Y + Pᵀ * B) =
      (Yᵀ * A + D) * Y + (Yᵀ * B + D * A⁻¹ * B) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc Pᵀ A Y, ← Matrix.mul_add]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hPt,
      mul_nonsing_inv_cancel_left _ _ hP]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hA,
      mul_nonsing_inv_cancel_left _ _ hA]
  rw [key]
  simp only [Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Six slides between two coordinates change both of their signs. -/
theorem transvection_pow_eq_negCoordinate {ι : Type*} [Fintype ι] [DecidableEq ι] {i u : ι}
    (h : i ≠ u) :
    (transvection i u (1 : ℤ) * transvection u i (-1) * transvection i u 1) ^ 2 =
      negCoordinate i * negCoordinate u := by
  rw [negCoordinate, negCoordinate, diagonal_mul_diagonal, pow_two]
  simp only [Matrix.mul_assoc]
  ext a b
  rcases eq_or_ne a i with rfl | ha
  · simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h.symm]
    rcases eq_or_ne b a with rfl | hb <;> rcases eq_or_ne b u with rfl | hb' <;>
      simp_all [transvection, single, one_apply, eq_comm]
  rcases eq_or_ne a u with rfl | hu
  · simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h.symm]
    rcases eq_or_ne b a with rfl | hb <;> rcases eq_or_ne b i with rfl | hb' <;>
      simp_all [transvection, single, one_apply, eq_comm]
  · simp only [transvection_mul_apply_of_ne _ _ _ _ ha, transvection_mul_apply_of_ne _ _ _ _ hu]
    rcases eq_or_ne a b with rfl | hab <;>
      simp_all [transvection, single, one_apply, Ne.symm]

section Invariant

variable {W : Type*} {g : ∀ (m : Type) [Fintype m] [DecidableEq m], Matrix (m ⊕ σ) (m ⊕ σ) ℤ → W}

/-- A function kept by split units and by slides over the first block is kept by the sign changes
there. -/
theorem apply_negCoordinate_congruence
    (hblow : ∀ (m : Type) [Fintype m] [DecidableEq m] (A : Matrix m m ℤ) (B : Matrix m σ ℤ)
      (C : Matrix σ σ ℤ), A.IsSymm → IsUnit A.det → C.IsSymm → ∀ (k : ℕ) (e : Fin k → ℤ),
        (∀ i, IsUnit (e i)) → g (m ⊕ Fin k) (fromBlocks (fromBlocks A 0 0 (diagonal e))
          (fromRows B 0) (fromRows B 0)ᵀ C) = g m (fromBlocks A B Bᵀ C))
    (hslide : ∀ (m : Type) [Fintype m] [DecidableEq m] (Λ : Matrix (m ⊕ σ) (m ⊕ σ) ℤ),
      Λ.IsSymm → IsUnit Λ.toBlocks₁₁.det → ∀ (b : m) (a : m ⊕ σ), a ≠ Sum.inl b → ∀ c : ℤˣ,
        g m ((transvection (Sum.inl b) a (c : ℤ))ᵀ * Λ * transvection (Sum.inl b) a (c : ℤ)) =
          g m Λ)
    {m : Type} [Fintype m] [DecidableEq m] {Λ : Matrix (m ⊕ σ) (m ⊕ σ) ℤ} (hΛ : Λ.IsSymm)
    (hu : IsUnit Λ.toBlocks₁₁.det) (i : m) :
    g m ((negCoordinate (Sum.inl i))ᵀ * Λ * negCoordinate (Sum.inl i)) = g m Λ := by
  obtain ⟨A, B, C, rfl⟩ : ∃ A B C, Λ = fromBlocks A B Bᵀ C := ⟨_, _, Λ.toBlocks₂₂, by
    conv_lhs => rw [← fromBlocks_toBlocks Λ]
    congr 1
    ext a b
    exact hΛ.apply _ _⟩
  obtain ⟨hA, -, -, hC⟩ := isSymm_fromBlocks_iff.1 hΛ
  rw [toBlocks_fromBlocks₁₁] at hu
  set N := negCoordinate i with hN
  have hNΛ : (negCoordinate (Sum.inl i))ᵀ * fromBlocks A B Bᵀ C * negCoordinate (Sum.inl i) =
      fromBlocks (Nᵀ * A * N) (Nᵀ * B) (Nᵀ * B)ᵀ C := by
    rw [show negCoordinate (Sum.inl i : m ⊕ σ) = fromBlocks N 0 0 1 by
      ext (a | a) (b | b) <;>
        simp [hN, negCoordinate, diagonal_apply, Function.update_apply, one_apply]]
    simp [fromBlocks_transpose, fromBlocks_multiply, transpose_mul]
  rw [hNΛ, ← hblow m _ _ C (by simp [IsSymm, transpose_mul, Matrix.mul_assoc, hA.eq])
    (by rw [det_mul, det_mul, det_transpose, det_negCoordinate]; simpa using hu) hC 1 1
      fun _ => isUnit_one, ← hblow m A B C hA hu hC 1 1 fun _ => isUnit_one]
  set Λ₁ := fromBlocks (fromBlocks A 0 0 (diagonal (1 : Fin 1 → ℤ))) (fromRows B 0)
    (fromRows B 0)ᵀ C
  set x : (m ⊕ Fin 1) ⊕ σ := Sum.inl (Sum.inl i)
  set y : (m ⊕ Fin 1) ⊕ σ := Sum.inl (Sum.inr 0)
  have hxy : x ≠ y := by simp [x, y]
  -- slides keep the value and the hypotheses
  have key : ∀ (l : List (((m ⊕ Fin 1)) × ((m ⊕ Fin 1)) × ℤˣ)), (∀ t ∈ l, t.1 ≠ t.2.1) →
      ∀ Λ : Matrix ((m ⊕ Fin 1) ⊕ σ) ((m ⊕ Fin 1) ⊕ σ) ℤ, Λ.IsSymm →
        IsUnit Λ.toBlocks₁₁.det →
        g _ ((l.map fun t => transvection (Sum.inl t.1 : (m ⊕ Fin 1) ⊕ σ) (Sum.inl t.2.1)
              (t.2.2 : ℤ)).prodᵀ * Λ *
          (l.map fun t => transvection (Sum.inl t.1 : (m ⊕ Fin 1) ⊕ σ) (Sum.inl t.2.1)
              (t.2.2 : ℤ)).prod) = g _ Λ := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      intro hl Λ hΛ hu
      have ht := hl t List.mem_cons_self
      rw [List.map_cons, List.prod_cons, transpose_mul]
      refine (congrArg (g _) (by simp only [Matrix.mul_assoc])).trans ((ih
        (fun s hs => hl s (List.mem_cons_of_mem _ hs))
        ((transvection (Sum.inl t.1) (Sum.inl t.2.1) (t.2.2 : ℤ))ᵀ * Λ *
          transvection (Sum.inl t.1) (Sum.inl t.2.1) (t.2.2 : ℤ))
        (by simp [IsSymm, transpose_mul, Matrix.mul_assoc, hΛ.eq]) ?_).trans
          (hslide _ Λ hΛ hu t.1 (Sum.inl t.2.1) (by simpa using ht.symm) t.2.2))
      rw [toBlocks₁₁_congruence _ _ (by ext a b; simp [toBlocks₂₁, transvection, single]),
        show (transvection (Sum.inl t.1 : (m ⊕ Fin 1) ⊕ σ) (Sum.inl t.2.1)
            (t.2.2 : ℤ)).toBlocks₁₁ = transvection t.1 t.2.1 (t.2.2 : ℤ) by
          ext a b; simp [toBlocks₁₁, transvection, single, one_apply],
        det_mul, det_mul, det_transpose, det_transvection_of_ne _ _ ht]
      simpa using hu
  let i' : m ⊕ Fin 1 := Sum.inl i
  let u : m ⊕ Fin 1 := Sum.inr 0
  have := key [(i', u, 1), (u, i', -1), (i', u, 1), (i', u, 1), (u, i', -1), (i', u, 1)]
    (by simp [i', u]) Λ₁ ((hA.fromBlocks transpose_zero (isSymm_diagonal _)).fromBlocks rfl hC) (by
      rw [toBlocks_fromBlocks₁₁, det_fromBlocks_zero₂₁, det_diagonal]
      simpa using hu)
  rw [show ([(i', u, 1), (u, i', -1), (i', u, 1), (i', u, 1), (u, i', -1), (i', u, 1)].map
      fun t : (m ⊕ Fin 1) × (m ⊕ Fin 1) × ℤˣ => transvection (Sum.inl t.1 : (m ⊕ Fin 1) ⊕ σ)
        (Sum.inl t.2.1) (t.2.2 : ℤ)).prod = negCoordinate x * negCoordinate y by
    rw [← transvection_pow_eq_negCoordinate hxy]
    simp [pow_two, Matrix.mul_assoc, i', u, x, y]] at this
  refine (congrArg (g _) ?_).trans this
  rw [show negCoordinate x * negCoordinate y =
      fromBlocks (fromBlocks N 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 0 (1 : Matrix σ σ ℤ) by
    rw [negCoordinate, negCoordinate, diagonal_mul_diagonal]
    ext ((a | a) | a) ((b | b) | b) <;>
      simp [x, y, hN, negCoordinate, diagonal_apply, Function.update_apply, one_apply,
        Subsingleton.elim _ (0 : Fin 1)]]
  simp [Λ₁, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_mul_fromRows, transpose_fromRows,
    fromCols_mul_fromBlocks, transpose_mul]

/-- A function kept by split units, slides and renaming depends only on the Schur complement. -/
theorem apply_eq_schur
    (hblow : ∀ (m : Type) [Fintype m] [DecidableEq m] (A : Matrix m m ℤ) (B : Matrix m σ ℤ)
      (C : Matrix σ σ ℤ), A.IsSymm → IsUnit A.det → C.IsSymm → ∀ (k : ℕ) (e : Fin k → ℤ),
        (∀ i, IsUnit (e i)) → g (m ⊕ Fin k) (fromBlocks (fromBlocks A 0 0 (diagonal e))
          (fromRows B 0) (fromRows B 0)ᵀ C) = g m (fromBlocks A B Bᵀ C))
    (hslide : ∀ (m : Type) [Fintype m] [DecidableEq m] (Λ : Matrix (m ⊕ σ) (m ⊕ σ) ℤ),
      Λ.IsSymm → IsUnit Λ.toBlocks₁₁.det → ∀ (b : m) (a : m ⊕ σ), a ≠ Sum.inl b → ∀ c : ℤˣ,
        g m ((transvection (Sum.inl b) a (c : ℤ))ᵀ * Λ * transvection (Sum.inl b) a (c : ℤ)) =
          g m Λ)
    (hreindex : ∀ (m m' : Type) [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
      (e : m ≃ m') (A : Matrix m m ℤ) (C : Matrix σ σ ℤ), A.IsSymm → IsUnit A.det → C.IsSymm →
        g m' (fromBlocks (reindex e e A) 0 0 C) = g m (fromBlocks A 0 0 C))
    {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℤ} {B : Matrix m σ ℤ}
    {C : Matrix σ σ ℤ} (hA : A.IsSymm) (hu : IsUnit A.det) (hC : C.IsSymm) :
    g m (fromBlocks A B Bᵀ C) = g (Fin 0) (fromBlocks 0 0 0 (C - Bᵀ * A⁻¹ * B)) := by
  let S : ∀ {m' : Type} [Fintype m'] [DecidableEq m'],
      Matrix (m' ⊕ σ) (m' ⊕ σ) ℤ → Matrix σ σ ℤ := fun Λ =>
    Λ.toBlocks₂₂ - Λ.toBlocks₂₁ * Λ.toBlocks₁₁⁻¹ * Λ.toBlocks₁₂
  obtain ⟨k, d, C', hd, hC', -, -, hp, hS⟩ : ∃ (k : ℕ) (d : m ⊕ Fin k → ℤ) (C' : Matrix σ σ ℤ),
      (∀ i, IsUnit (d i)) ∧ C'.IsSymm ∧ (fromBlocks (diagonal d) 0 0 C').IsSymm ∧
        IsUnit (fromBlocks (diagonal d) 0 0 C').toBlocks₁₁.det ∧
        g (m ⊕ Fin k) (fromBlocks (diagonal d) 0 0 C') = g m (fromBlocks A B Bᵀ C) ∧
          S (fromBlocks (diagonal d) 0 0 C') = C - Bᵀ * A⁻¹ * B := by
    refine exists_cleared_of_unimodular
      (fun m' _ _ Λ => Λ.IsSymm ∧ IsUnit Λ.toBlocks₁₁.det ∧ g m' Λ = g m (fromBlocks A B Bᵀ C) ∧
        S Λ = C - Bᵀ * A⁻¹ * B)
      (fun m' _ _ A' B' C₁ ⟨hΛ, hu', hg, hS⟩ k e he => ?_)
      (fun m' _ _ Λ ⟨hΛ, hu', hg, hS⟩ b a hab c => ?_)
      (fun m' _ _ Λ ⟨hΛ, hu', hg, hS⟩ i => ?_) hA hu hC
      ⟨hA.fromBlocks rfl hC, by rwa [toBlocks_fromBlocks₁₁], rfl, by simp [S]⟩
    · obtain ⟨hA', -, -, hC₁⟩ := isSymm_fromBlocks_iff.1 hΛ
      rw [toBlocks_fromBlocks₁₁] at hu'
      refine ⟨(hA'.fromBlocks transpose_zero (isSymm_diagonal e)).fromBlocks
        rfl hC₁, ?_, (hblow m' A' B' C₁ hA' hu' hC₁ k e he).trans hg, ?_⟩
      · rw [toBlocks_fromBlocks₁₁, det_fromBlocks_zero₂₁, det_diagonal]
        exact hu'.mul (IsUnit.prod_univ_iff.2 he)
      · have hinv : (fromBlocks A' 0 0 (diagonal e))⁻¹ = fromBlocks A'⁻¹ 0 0 (diagonal e) := by
          refine inv_eq_right_inv ?_
          rw [fromBlocks_multiply, diagonal_mul_diagonal]
          simp [mul_nonsing_inv _ hu', fun i => (Int.isUnit_iff.1 (he i)).elim
            (fun h => show e i * e i = 1 by simp [h]) fun h => show e i * e i = 1 by simp [h]]
        rw [← hS]
        simp only [S, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
          toBlocks_fromBlocks₂₂, hinv]
        simp [transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    · obtain ⟨hQ, hP⟩ : transvection (Sum.inl b : m' ⊕ σ) a (c : ℤ) =
          fromBlocks (transvection (Sum.inl b : m' ⊕ σ) a (c : ℤ)).toBlocks₁₁
            (transvection (Sum.inl b : m' ⊕ σ) a (c : ℤ)).toBlocks₁₂ 0 1 ∧
          (transvection (Sum.inl b : m' ⊕ σ) a (c : ℤ)).toBlocks₁₁.det = 1 := by
        refine ⟨?_, ?_⟩
        · ext (i | i) (j | j) <;> simp [toBlocks₁₁, toBlocks₁₂, transvection, single, one_apply]
        rcases a with a | a
        · rw [show (transvection (Sum.inl b) (Sum.inl a) (c : ℤ)).toBlocks₁₁ =
              transvection b a (c : ℤ) by
            ext i j; simp [toBlocks₁₁, transvection, single, one_apply],
            det_transvection_of_ne b a fun h => hab (by rw [h])]
        · rw [show (transvection (Sum.inl b : m' ⊕ σ) (Sum.inr a) (c : ℤ)).toBlocks₁₁ = 1 by
            ext i j; simp [toBlocks₁₁, transvection, single, one_apply], det_one]
      refine ⟨?_, ?_, (hslide m' Λ hΛ hu' b a hab c).trans hg, ?_⟩
      · simp [IsSymm, transpose_mul, Matrix.mul_assoc, hΛ.eq]
      · rw [toBlocks₁₁_congruence _ _ (by rw [hQ, toBlocks_fromBlocks₂₁]), det_mul, det_mul,
          det_transpose, hP]
        simpa using hu'
      · rw [← hS, hQ]
        exact schur_congruence _ _ Λ hu' (by rw [hP]; exact isUnit_one)
    · have hQ : negCoordinate (Sum.inl i : m' ⊕ σ) = fromBlocks (negCoordinate i) 0 0 1 := by
        ext (r | r) (s | s) <;>
          simp [negCoordinate, diagonal_apply, Function.update_apply, one_apply]
      have hP : IsUnit (negCoordinate i).det := by rw [det_negCoordinate]; exact isUnit_one.neg
      refine ⟨?_, ?_, (apply_negCoordinate_congruence hblow hslide hΛ hu' i).trans hg, ?_⟩
      · simp [IsSymm, transpose_mul, Matrix.mul_assoc, hΛ.eq]
      · rw [toBlocks₁₁_congruence _ _ (by rw [hQ, toBlocks_fromBlocks₂₁]), det_mul, det_mul,
          det_transpose, hQ, toBlocks_fromBlocks₁₁]
        exact (hP.mul hu').mul hP
      · rw [← hS, hQ]
        exact schur_congruence _ _ Λ hu' hP
  rw [← hp, ← hS]
  -- the first block is split away
  let ε := Fintype.equivFin (m ⊕ Fin k)
  have h0 : IsUnit (0 : Matrix (Fin 0) (Fin 0) ℤ).det := by simp
  have hsplit := hblow (Fin 0) 0 0 C' (by simp [IsSymm]) h0 hC' _ (d ∘ ε.symm) fun i => hd _
  have hre := hreindex (m ⊕ Fin k) (Fin 0 ⊕ Fin (Fintype.card (m ⊕ Fin k)))
    (ε.trans (Equiv.emptySum _ _).symm) (diagonal d) C' (isSymm_diagonal d)
    (by rw [det_diagonal]; exact IsUnit.prod_univ_iff.2 hd) hC'
  rw [transpose_zero] at hsplit
  rw [show S (fromBlocks (diagonal d) 0 0 C') = C' by simp [S], ← hre, ← hsplit]
  congr 1
  ext (i | i) (j | j)
  · rcases i with i | i
    · exact i.elim0
    rcases j with j | j
    · exact j.elim0
    simp [diagonal_apply, ε.symm.injective.eq_iff]
  all_goals first | rfl | (rcases i with i | i <;> simp) | (rcases j with j | j <;> simp)

end Invariant

end Canon
