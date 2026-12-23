import Canon.Lemmas.SharedLemmas.Switch.Woronowicz.Unitarisation
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Complete reducibility

The entries of every finite-dimensional unitary corepresentation are matrix coefficients: a unitary
corepresentation that is not irreducible commutes with a hermitian complex matrix that is not
scalar, and splits along its eigenspaces.
-/

noncomputable section

open Matrix CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace SharedLemmas.Woronowicz

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- If the only hermitian complex matrices that commute with a unitary matrix are scalar, so are all
complex matrices that commute with it. -/
theorem eq_smul_one_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Matrix ι ι A}
    (hv : v ∈ unitary (Matrix ι ι A))
    (h : ∀ T : Matrix ι ι ℂ, T.IsHermitian →
      Commute (T.map (algebraMap ℂ A)) v → ∃ c : ℂ, T = c • 1)
    {T : Matrix ι ι ℂ} (hT : Commute (T.map (algebraMap ℂ A)) v) : ∃ c : ℂ, T = c • 1 := by
  have hstar : Commute (Tᴴ.map (algebraMap ℂ A)) v := by
    have := hT.star_star
    rw [star_eq_conjTranspose, ← conjTranspose_map _ algebraMap_star_comm] at this
    exact (Commute.units_inv_right_iff (u := Unitary.toUnits ⟨v, hv⟩)).1 this
  obtain ⟨c, hc⟩ := h (T + Tᴴ) (isHermitian_add_transpose_self T) (by
    rw [Matrix.map_add _ (map_add _)]; exact hT.add_left hstar)
  obtain ⟨d, hd⟩ := h (Complex.I • (T - Tᴴ)) (by
      simp [IsHermitian, conjTranspose_smul, smul_sub, neg_add_eq_sub]) (by
    have : (Complex.I • (T - Tᴴ)).map (algebraMap ℂ A) =
        Complex.I • (T.map (algebraMap ℂ A) - Tᴴ.map (algebraMap ℂ A)) := by
      ext; simp [Algebra.algebraMap_eq_smul_one, sub_smul, mul_smul, smul_sub]
    rw [this]
    exact (hT.sub_left hstar).smul_left _)
  refine ⟨(c - Complex.I * d) / 2, ?_⟩
  calc T = (2⁻¹ : ℂ) • ((T + Tᴴ) - Complex.I • Complex.I • (T - Tᴴ)) := by
        rw [smul_smul, Complex.I_mul_I]; module
    _ = _ := by rw [hc, hd]; module

/-- A unitary matrix that commutes with a complex matrix that is not scalar is block diagonal, with
more than one block, in another orthonormal basis. -/
theorem exists_block {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Matrix ι ι A}
    (hv : v ∈ unitary (Matrix ι ι A))
    (hs : ¬∀ T : Matrix ι ι ℂ, Commute (T.map (algebraMap ℂ A)) v → ∃ c : ℂ, T = c • 1) :
    ∃ U ∈ unitary (Matrix ι ι ℂ), ∃ f : ι → ℝ, (∀ c, ∃ k, f k ≠ c) ∧ ∀ k l, f k ≠ f l →
      ((star U).map (algebraMap ℂ A) * v * U.map (algebraMap ℂ A)) k l = 0 := by
  obtain ⟨T, hT, hTv, hTs⟩ : ∃ T : Matrix ι ι ℂ, T.IsHermitian ∧
      Commute (T.map (algebraMap ℂ A)) v ∧ ∀ c : ℂ, T ≠ c • 1 := by
    by_contra! h
    exact hs fun T => eq_smul_one_of_isHermitian hv h
  set U : Matrix ι ι ℂ := hT.eigenvectorUnitary.1
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hD : star U * T * U = diagonal (RCLike.ofReal ∘ hT.eigenvalues) := by
    rw [← hT.conjStarAlgAut_star_eigenvectorUnitary]
    exact (Unitary.conjStarAlgAut_star_apply ..).symm
  refine ⟨U, hT.eigenvectorUnitary.2, hT.eigenvalues, fun c => ?_, fun k l hkl => ?_⟩
  · by_contra! h
    refine hTs c ?_
    have hc : RCLike.ofReal ∘ hT.eigenvalues = fun _ => (c : ℂ) := funext fun k => by simp [h k]
    rw [hT.spectral_theorem, hc, ← smul_one_eq_diagonal, map_smul, map_one]
  · have hUx (x : Matrix ι ι A) :
        U.map (algebraMap ℂ A) * ((star U).map (algebraMap ℂ A) * x) = x := by
      rw [← mul_assoc, ← Matrix.map_mul, hU, Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    set w := (star U).map (algebraMap ℂ A) * v * U.map (algebraMap ℂ A)
    have : (star U * T * U).map (algebraMap ℂ A) * w =
        w * (star U * T * U).map (algebraMap ℂ A) := by
      simp only [Matrix.map_mul, w, mul_assoc, hUx]
      rw [← mul_assoc _ v, hTv.eq, mul_assoc]
    have := congrFun₂ this k l
    rw [hD, diagonal_map (map_zero _), diagonal_mul, mul_diagonal] at this
    simp only [Function.comp_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one] at this
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at this
    exact this.resolve_left fun h => hkl (smul_left_injective ℝ one_ne_zero h)

/-- The entries of a unitary corepresentation are matrix coefficients. -/
theorem mem_matrixCoefficients {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Matrix ι ι A}
    (hv : v ∈ unitary (Matrix ι ι A)) (hΔ : ∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j))
    (i j : ι) : v i j ∈ matrixCoefficients Δ := by
  induction hN : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ N ih
  by_cases hs : ∀ T : Matrix ι ι ℂ, Commute (T.map (algebraMap ℂ A)) v → ∃ c : ℂ, T = c • 1
  · set e := Fintype.equivFin ι
    refine Submodule.subset_span ⟨_, v.submatrix e.symm e.symm, ⟨?_, fun k l => ?_⟩,
      ⟨Fintype.card_pos_iff.2 ⟨i⟩, fun T hT => ?_⟩, e i, e j, by simp⟩
    · rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
        submatrix_mul_equiv, ← star_eq_conjTranspose, hv.1, hv.2, submatrix_one_equiv]
      exact ⟨rfl, rfl⟩
    · simp only [submatrix_apply, hΔ]
      exact (e.symm.sum_comp fun k => _).symm
    · obtain ⟨c, hc⟩ := hs (T.submatrix e e) (by
        have := congrArg (·.submatrix e e) hT
        simpa [← submatrix_mul_equiv _ _ e e e, Commute, SemiconjBy, submatrix_map] using this)
      have := congrArg (·.submatrix e.symm e.symm) hc
      exact ⟨c, by simpa [submatrix_smul] using this⟩
  · obtain ⟨U, hU, f, hf, hw⟩ := exists_block hv hs
    have hU' : U.map (algebraMap ℂ A) ∈ unitary (Matrix ι ι A) := by
      rw [Unitary.mem_iff, star_eq_conjTranspose, ← conjTranspose_map _ algebraMap_star_comm,
        ← Matrix.map_mul, ← Matrix.map_mul, ← star_eq_conjTranspose, hU.1, hU.2,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact ⟨rfl, rfl⟩
    have hUs : (star U).map (algebraMap ℂ A) = star (U.map (algebraMap ℂ A)) :=
      conjTranspose_map _ algebraMap_star_comm
    have hwΔ := comul_conj hΔ hU.2
    have hwu : (star U).map (algebraMap ℂ A) * v * U.map (algebraMap ℂ A) ∈
        unitary (Matrix ι ι A) :=
      mul_mem (mul_mem (hUs ▸ Unitary.star_mem hU') hv) hU'
    have hvw := conj_conj (v := v) hU.2
    generalize (star U).map (algebraMap ℂ A) * v * U.map (algebraMap ℂ A) = w at hw hwΔ hwu hvw
    rw [← hvw]
    refine conj_mem (fun k l => ?_) _ _ i j
    by_cases hkl : f k = f l
    · have hsum {X : Type _} [AddCommMonoid X] (g : ι → X) (hg : ∀ m, f m ≠ f l → g m = 0) :
          ∑ m : {m // f m = f l}, g m = ∑ m, g m :=
        Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun m hm => hg m (by simpa using hm))
          fun _ => rfl
      have hw0 (m) (b : {m // f m = f l}) (hm : f m ≠ f l) : w m b = 0 :=
        hw m b (by rwa [b.2])
      have hw0' (m) (b : {m // f m = f l}) (hm : f m ≠ f l) : w b m = 0 :=
        hw b m (by rwa [b.2, ne_comm])
      refine ih _ ?_ (v := w.submatrix (↑) (↑)) ⟨?_, ?_⟩ (fun a b => ?_)
          (⟨k, hkl⟩ : {m // f m = f l}) ⟨l, rfl⟩ rfl
      · obtain ⟨m, hm⟩ := hf (f l)
        exact hN ▸ Fintype.card_subtype_lt hm
      · ext a b
        refine (hsum (fun m => star (w m a) * w m b) fun m hm => ?_).trans
          ((congrFun₂ hwu.1 a b).trans ?_)
        · rw [hw0 m b hm, mul_zero]
        · simp [Matrix.one_apply, Subtype.ext_iff]
      · ext a b
        refine (hsum (fun m => w a m * star (w b m)) fun m hm => ?_).trans
          ((congrFun₂ hwu.2 a b).trans ?_)
        · rw [hw0' m a hm, zero_mul]
        · simp [Matrix.one_apply, Subtype.ext_iff]
      · refine (hwΔ a b).trans (hsum (fun m => tmul (w a m) (w m b)) fun m hm => ?_).symm
        rw [hw0 m b hm, tmul, TensorProduct.tmul_zero, map_zero]
    · rw [hw k l hkl]
      exact zero_mem _

end SharedLemmas.Woronowicz
