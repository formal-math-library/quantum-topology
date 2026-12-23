import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.ResidueIsotropic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unimodular forms that are rationally diagonal with unit entries

If a unimodular integral form `A` is congruent over `ℚ` to a diagonal form `f` with unit entries,
then `A ⊕ -f` has an integral Lagrangian, so after one further identity block it is congruent over
`ℤ` to a diagonal form with unit entries.

## Main results

* `Canon.exists_matrixCongruent_diagonal_of_rational`
-/

namespace Canon

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A symmetric unimodular matrix with blocks `0`, `1`, `1`, `S` becomes diagonal with unit entries
after an identity block is added. -/
theorem exists_matrixCongruent_diagonal_metabolic (S : Matrix κ κ ℤ) (hS : S.IsSymm) :
    ∃ g : (κ ⊕ κ) ⊕ κ → ℤ, (∀ i, IsUnit (g i)) ∧
      MatrixCongruent (fromBlocks (fromBlocks (0 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ) 1 S) 0 0
        (1 : Matrix κ κ ℤ)) (diagonal g) := by
  let T : Matrix κ κ ℤ := of fun i k =>
    if Fintype.equivFin κ i < Fintype.equivFin κ k then S i k
    else if i = k then S i i / 2 else 0
  have hT : S - T - Tᵀ = diagonal fun i => S i i % 2 := by
    ext i k
    simp only [Matrix.sub_apply, transpose_apply, T, of_apply, diagonal_apply]
    rcases lt_trichotomy (Fintype.equivFin κ i) (Fintype.equivFin κ k) with h | h | h
    · have hne : i ≠ k := fun e => h.ne (congrArg _ e)
      simp [h, h.not_gt, hne, hne.symm]
    · obtain rfl := (Fintype.equivFin κ).injective h
      simp only [lt_irrefl, if_false, if_true]
      omega
    · have hne : i ≠ k := fun e => h.ne (congrArg _ e.symm)
      simp [h, h.not_gt, hne, hS.apply i k]
  have h1 : MatrixCongruent
      (fromBlocks (fromBlocks (0 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ) 1 S) 0 0 (1 : Matrix κ κ ℤ))
      (fromBlocks (fromBlocks (0 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ) 1
        (diagonal fun i => S i i % 2)) 0 0 (1 : Matrix κ κ ℤ)) := by
    refine MatrixCongruent.fromBlocks ?_ (.refl _)
    have hd : IsUnit (fromBlocks (1 : Matrix κ κ ℤ) (-T) 0 1).det := by simp
    refine (congrArg (MatrixCongruent _) ?_).mp (MatrixCongruent.of_isUnit_det _ hd)
    simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      transpose_neg, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
      zero_add, ← hT]
    congr 1
    abel
  let ψ : Fin 3 × κ ≃ (κ ⊕ κ) ⊕ κ :=
    { toFun := fun x => ![Sum.inl (Sum.inl x.2), Sum.inl (Sum.inr x.2), Sum.inr x.2] x.1
      invFun := Sum.elim (Sum.elim (fun i => (0, i)) fun i => (1, i)) fun i => (2, i)
      left_inv := fun ⟨a, i⟩ => by fin_cases a <;> rfl
      right_inv := by rintro ((i | i) | i) <;> rfl }
  let X : κ → Matrix (Fin 3) (Fin 3) ℤ := fun i => !![0, 1, 0; 1, S i i % 2, 0; 0, 0, 1]
  have h2 : (fromBlocks (fromBlocks (0 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ) 1
      (diagonal fun i => S i i % 2)) 0 0
      (1 : Matrix κ κ ℤ)).submatrix ψ ψ = blockDiagonal X := by
    ext ⟨a, i⟩ ⟨b, k⟩
    rcases eq_or_ne i k with rfl | hik
    · fin_cases a <;> fin_cases b <;> simp [ψ, X, blockDiagonal_apply]
    · fin_cases a <;> fin_cases b <;> simp [ψ, blockDiagonal_apply, hik]
  have h3 : MatrixCongruent (blockDiagonal X)
      (blockDiagonal fun _ : κ => diagonal (![-1, 1, 1] : Fin 3 → ℤ)) := by
    have : ∀ i, ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
        IsUnit P.det ∧ Pᵀ * X i * P = diagonal ![-1, 1, 1] := by
      intro i
      rcases Int.emod_two_eq_zero_or_one (S i i) with h | h
      · refine ⟨!![1, 0, -1; -1, 1, 0; -1, 1, 1], ?_, ?_⟩
        · rw [det_fin_three]; simp
        · simp only [X, h]; decide
      · refine ⟨!![1, 0, 0; -1, 1, 0; 0, 0, 1], ?_, ?_⟩
        · rw [det_fin_three]; simp
        · simp only [X, h]; decide
    choose P hP hPX using this
    have hd : IsUnit (blockDiagonal P).det := by
      rw [det_blockDiagonal]; exact IsUnit.prod_iff.2 fun i _ => hP i
    refine (congrArg (MatrixCongruent _) ?_).mp (MatrixCongruent.of_isUnit_det _ hd)
    rw [blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext hPX)
  refine ⟨fun x => ![-1, 1, 1] (ψ.symm x).1, fun x => ?_,
    (h1.trans (MatrixCongruent.of_equiv _ ψ)).trans (h2 ▸ h3.trans ?_)⟩
  · dsimp only
    generalize (ψ.symm x).1 = a
    fin_cases a <;> simp
  · rw [blockDiagonal_diagonal]
    refine (congrArg (MatrixCongruent _) ?_).mp (MatrixCongruent.of_equiv _ ψ.symm)
    rw [submatrix_diagonal_equiv]
    rfl

/-- A unimodular form congruent over `ℚ` to a diagonal form `f` with unit entries is, after the
blocks `-f` and the identity are added, congruent over `ℤ` to such a diagonal form. -/
theorem exists_matrixCongruent_diagonal_of_rational {A : Matrix κ κ ℤ} (hA : A.IsSymm)
    (hu : IsUnit A.det) {f : κ → ℤ} (hf : ∀ i, IsUnit (f i))
    (h : MatrixCongruent (A.map (Int.castRingHom ℚ)) (diagonal fun i => (f i : ℚ))) :
    ∃ g : (κ ⊕ κ) ⊕ κ → ℤ, (∀ i, IsUnit (g i)) ∧
      MatrixCongruent (fromBlocks (fromBlocks A 0 0 (diagonal (-f))) 0 0 (1 : Matrix κ κ ℤ))
        (diagonal g) := by
  obtain ⟨P, -, -, -, hc⟩ := h
  obtain ⟨N, P₀, hN, hP₀⟩ := exists_smul_eq_map_intCast P
  set L : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := fromBlocks A 0 0 (diagonal (-f)) with hLdef
  have hLs : L.IsSymm := hA.fromBlocks (transpose_zero) (isSymm_diagonal _)
  have hLu : IsUnit L.det := by
    rw [hLdef, det_fromBlocks_zero₂₁, det_diagonal]
    exact hu.mul (IsUnit.prod_iff.2 fun i _ => (hf i).neg)
  -- the lattice points of the rational Lagrangian
  let φ : (κ ⊕ κ → ℤ) →ₗ[ℤ] (κ → ℚ) :=
    { toFun := fun x => (fun i => (x (Sum.inl i) : ℚ)) - P *ᵥ fun i => (x (Sum.inr i) : ℚ)
      map_add' := fun x y => by
        ext i
        simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x => by
        ext i
        simp [mulVec, dotProduct, mul_sub, Finset.mul_sum, mul_left_comm] }
  let U := LinearMap.ker φ
  have hrank : Module.finrank ℤ U = Fintype.card κ := by
    let up : (κ → ℤ) →ₗ[ℤ] U := LinearMap.codRestrict U
      { toFun := fun y => Sum.elim (P₀ *ᵥ y) (N • y)
        map_add' := fun y z => by ext (i | i) <;> simp [mulVec_add]
        map_smul' := fun r y => by
          ext (i | i)
          · exact congrFun (mulVec_smul P₀ r y) i
          · simp [mul_left_comm] }
      fun y => by
        rw [LinearMap.mem_ker]
        ext i
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
          Pi.zero_apply, sub_eq_zero, mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := congrFun (congrFun hP₀ i) k
        simp only [map_apply, eq_intCast, Matrix.smul_apply, smul_eq_mul] at this
        rw [this]; ring
    let down : U →ₗ[ℤ] (κ → ℤ) := (LinearMap.funLeft ℤ ℤ Sum.inr).comp U.subtype
    refine le_antisymm ((LinearMap.finrank_le_finrank_of_injective (f := down) ?_).trans_eq
      (Module.finrank_fintype_fun_eq_card ℤ))
      ((Module.finrank_fintype_fun_eq_card ℤ).symm.trans_le
        (LinearMap.finrank_le_finrank_of_injective (f := up) ?_))
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      have h0' : ∀ i, x (Sum.inr i) = 0 := congrFun h0
      refine Subtype.ext (funext ?_)
      rintro (i | i)
      · have := congrFun (LinearMap.mem_ker.1 hx) i
        simpa [φ, mulVec, dotProduct, h0'] using this
      · exact h0' i
    · intro y z hyz
      have := congrArg (fun u : U => fun i => (u : κ ⊕ κ → ℤ) (Sum.inr i)) hyz
      exact smul_right_injective (κ → ℤ) hN this
  let b : Module.Basis κ ℤ U :=
    (Module.finBasisOfFinrankEq ℤ U hrank).reindex (Fintype.equivFin κ).symm
  -- it is a direct summand
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id
    φ.surjective_rangeRestrict
  let π : (κ ⊕ κ → ℤ) →ₗ[ℤ] U := LinearMap.codRestrict U (LinearMap.id - σ ∘ₗ φ.rangeRestrict)
    fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
      exact (congrArg Subtype.val (LinearMap.congr_fun hσ (φ.rangeRestrict x))).symm
  have hπ : ∀ u : U, π (u : κ ⊕ κ → ℤ) = u := fun u => by
    have : φ.rangeRestrict (u : κ ⊕ κ → ℤ) = 0 := Subtype.ext u.2
    exact Subtype.ext (by simp [π, this])
  let c : κ → (κ ⊕ κ → ℤ) := fun i j => b.coord i (π (Pi.single j 1))
  let w : κ → (κ ⊕ κ → ℤ) := fun i => L⁻¹ *ᵥ c i
  have hcw : ∀ i (x : κ ⊕ κ → ℤ), x ⬝ᵥ L *ᵥ w i = b.coord i (π x) := by
    intro i x
    rw [mulVec_mulVec, mul_nonsing_inv L hLu, one_mulVec]
    conv_rhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, map_sum, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (x j) = x j • (Pi.single j (1 : ℤ) : κ ⊕ κ → ℤ) by
      rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul]
  have hiso : ∀ x ∈ U, ∀ x' ∈ U, x ⬝ᵥ L *ᵥ x' = 0 := by
    intro x hx x' hx'
    apply Int.cast_injective (α := ℚ)
    have e : ∀ (z : κ ⊕ κ → ℤ), z ∈ U → (fun i => (z (Sum.inl i) : ℚ)) =
        P *ᵥ fun i => (z (Sum.inr i) : ℚ) := fun z hz => sub_eq_zero.1 (LinearMap.mem_ker.1 hz)
    have h1 := congrArg (fun M => (fun i => (x (Sum.inr i) : ℚ)) ⬝ᵥ
      M *ᵥ fun i => (x' (Sum.inr i) : ℚ)) hc
    simp only [← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose, ← e x hx,
      ← e x' hx'] at h1
    have h2 : ((x ⬝ᵥ L *ᵥ x' : ℤ) : ℚ) =
        (fun i => (x (Sum.inl i) : ℚ)) ⬝ᵥ
            A.map (Int.castRingHom ℚ) *ᵥ (fun i => (x' (Sum.inl i) : ℚ)) -
          (fun i => (x (Sum.inr i) : ℚ)) ⬝ᵥ
            (diagonal fun i => (f i : ℚ)) *ᵥ (fun i => (x' (Sum.inr i) : ℚ)) := by
      rw [hLdef]
      simp [dotProduct, mulVec, Fintype.sum_sum_type, diagonal_apply, sub_eq_add_neg,
        Finset.sum_neg_distrib]
    rw [h2, h1, sub_self, Int.cast_zero]
  let T : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ :=
    of fun j => Sum.elim (fun k => (b k : κ ⊕ κ → ℤ) j) fun k => w k j
  have hentry : ∀ s t, (Tᵀ * L * T) s t = (fun j => T j s) ⬝ᵥ L *ᵥ fun j => T j t := fun s t => by
    rw [Matrix.mul_assoc]
    rfl
  have hsym : ∀ x y : κ ⊕ κ → ℤ, x ⬝ᵥ L *ᵥ y = y ⬝ᵥ L *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hLs.eq, dotProduct_comm]
  have hdual : ∀ i k, (b i : κ ⊕ κ → ℤ) ⬝ᵥ L *ᵥ w k = if i = k then 1 else 0 := fun i k => by
    rw [hcw, hπ, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  let S : Matrix κ κ ℤ := of fun i k => w i ⬝ᵥ L *ᵥ w k
  have hG : Tᵀ * L * T = fromBlocks 0 1 1 S := by
    ext (i | i) (k | k) <;> rw [hentry]
    · exact hiso _ (b i).2 _ (b k).2
    · exact (hdual i k).trans (Matrix.one_apply).symm
    · exact (hsym _ _).trans ((hdual k i).trans (by simp [Matrix.one_apply, eq_comm]))
    · rfl
  have hGu : IsUnit (fromBlocks 0 1 1 S : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ).det :=
    isUnit_det_of_right_inverse (B := fromBlocks (-S) 1 1 0) (by
      simp [fromBlocks_multiply, fromBlocks_one])
  have hTu : IsUnit T.det := by
    rw [← hG, det_mul, det_mul, det_transpose] at hGu
    exact isUnit_of_mul_isUnit_right hGu
  obtain ⟨g, hg, hgc⟩ :=
    exists_matrixCongruent_diagonal_metabolic S (Matrix.IsSymm.ext fun i k => hsym _ _)
  exact ⟨g, hg, ((hG ▸ MatrixCongruent.of_isUnit_det L hTu).fromBlocks (.refl _)).trans hgc⟩

end Canon
