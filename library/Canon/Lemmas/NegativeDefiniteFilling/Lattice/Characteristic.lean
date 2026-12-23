/-
Characteristic covectors of a negative definite integral form and the degree shifts they give.
-/
import Canon.Lemmas.Inertia.CartanE8
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.SchurSquare
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.Signature
import Mathlib.Data.Int.LeastGreatest

/-!
# Characteristic covectors

The first Chern classes of the `Spin^c` structures of a four-manifold with intersection matrix `M`
are covectors `c` with `c i + M i i` even.  Those that restrict to one structure of the boundary
differ by `2 M v`.  Their squares differ by multiples of eight, so the degree shifts
`(c² + b₂) / 4` differ by even integers; in a negative definite manifold one of them is greatest.

## Main results

* `Matrix.two_dvd_dotProduct_add`: a characteristic covector has the parity of the square on all
  vectors.
* `Matrix.dotProduct_inv_mulVec_translate`: the square of `c + 2 M v`.
* `Matrix.exists_square_translate`: the squares in a class differ by multiples of eight.
* `Matrix.exists_forall_square_translate_le`: a class has a covector of greatest square.
* `CartanMatrix.isGreatest_square_neg_E₈`: for the negative definite `E₈` lattice the greatest
  shift is `2`.
-/

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a characteristic covector `c` of a symmetric integral matrix, `c v + v M v` is even. -/
theorem two_dvd_dotProduct_add {M : Matrix n n ℤ} (hM : M.IsSymm) {c : n → ℤ}
    (hc : ∀ i, 2 ∣ c i + M i i) (v : n → ℤ) : 2 ∣ c ⬝ᵥ v + v ⬝ᵥ M *ᵥ v := by
  let φ : (n → ℤ) →+ ZMod 2 :=
    AddMonoidHom.mk' (fun v => ((c ⬝ᵥ v + v ⬝ᵥ M *ᵥ v : ℤ) : ZMod 2)) fun u w => by
      have hsym : w ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ w := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
      rw [← Int.cast_add, ← sub_eq_zero, ← Int.cast_sub]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨u ⬝ᵥ M *ᵥ w, ?_⟩
      simp only [dotProduct_add, add_dotProduct, mulVec_add, hsym]
      push_cast
      ring
  have hφ : φ = 0 := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    have h1 : (Pi.single i x : n → ℤ) = x • Pi.single i (1 : ℤ) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [h1, map_zsmul, AddMonoidHom.zero_apply]
    refine smul_eq_zero_of_right x ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ?_)
    simpa [mulVec_single] using hc i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (DFunLike.congr_fun hφ v)

/-- The square of `c + 2 M v` exceeds that of `c` by `4 (c v + v M v)`. -/
theorem dotProduct_inv_mulVec_translate {K : Type*} [Field K] {M : Matrix n n K}
    (hM : IsUnit M.det) (hMs : M.IsSymm) (c v : n → K) :
    (c + (2 : K) • M *ᵥ v) ⬝ᵥ M⁻¹ *ᵥ (c + (2 : K) • M *ᵥ v) =
      c ⬝ᵥ M⁻¹ *ᵥ c + 4 * (c ⬝ᵥ v + v ⬝ᵥ M *ᵥ v) := by
  have h1 : M⁻¹ *ᵥ (M *ᵥ v) = v := by rw [mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]
  have h2 : (M *ᵥ v) ⬝ᵥ M⁻¹ *ᵥ c = c ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hMs.eq, h1, dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, h1, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, h2, smul_eq_mul, dotProduct_comm (M *ᵥ v) v]
  ring

/-- The squares of characteristic covectors with one restriction to the boundary differ by
multiples of eight, so the degree shifts `(c² + n) / 4` differ by even integers. -/
theorem exists_square_translate {M : Matrix n n ℤ} (hM : M.IsSymm)
    (hdet : IsUnit (M.map (Int.cast : ℤ → ℚ)).det) {c : n → ℤ} (hc : ∀ i, 2 ∣ c i + M i i)
    (v : n → ℤ) :
    ∃ k : ℤ, (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
        (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ)) =
      (fun i => (c i : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun i => (c i : ℚ)) + 8 * k := by
  obtain ⟨k, hk⟩ := two_dvd_dotProduct_add hM hc v
  refine ⟨k, ?_⟩
  have he : (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ)) = (fun i => (c i : ℚ)) +
      (2 : ℚ) • M.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (v i : ℚ) := by
    ext i
    simp [mulVec, dotProduct]
  have hk' : (((fun i => (c i : ℚ)) ⬝ᵥ fun i => (v i : ℚ)) + (fun i => (v i : ℚ)) ⬝ᵥ
      M.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (v i : ℚ)) = 2 * k := by
    have := congrArg (Int.cast : ℤ → ℚ) hk
    simpa [mulVec, dotProduct] using this
  rw [he, dotProduct_inv_mulVec_translate hdet (hM.map _), hk']
  ring

/-- In a negative definite integral form one of the covectors `c + 2 M v` has the greatest
square. -/
theorem exists_forall_square_translate_le {M : Matrix n n ℤ}
    (hM : (-(M.map (Int.cast : ℤ → ℚ))).PosDef) (c : n → ℤ) :
    ∃ v₀ : n → ℤ, ∀ v : n → ℤ,
      (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
          (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ)) ≤
        (fun i => (((c + 2 • M *ᵥ v₀) i : ℤ) : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
          fun i => (((c + 2 • M *ᵥ v₀) i : ℤ) : ℚ) := by
  classical
  set A := M.map (Int.cast : ℤ → ℚ) with hA
  have hdet : IsUnit A.det := isUnit_det_of_negDef hM
  have hs : A.IsSymm := by
    have := hM.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, neg_inj] at this
  let cq : n → ℚ := fun i => (c i : ℚ)
  let g : (n → ℤ) → ℤ := fun v => c ⬝ᵥ v + v ⬝ᵥ M *ᵥ v
  have hq : ∀ v : n → ℤ,
      (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ)) ⬝ᵥ
          A⁻¹ *ᵥ (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ)) =
        cq ⬝ᵥ A⁻¹ *ᵥ cq + 4 * (g v : ℚ) := fun v => by
    have he : (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ)) =
        cq + (2 : ℚ) • A *ᵥ fun i => (v i : ℚ) := by
      ext i
      simp [cq, hA, mulVec, dotProduct]
    rw [he, dotProduct_inv_mulVec_translate hdet hs]
    simp [g, cq, hA, mulVec, dotProduct]
  obtain ⟨B, hB⟩ := exists_nat_ge (-(cq ⬝ᵥ A⁻¹ *ᵥ cq) / 4)
  obtain ⟨_, ⟨v₀, rfl⟩, hv₀⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ v, g v = z)
    ⟨(B : ℤ), fun z ⟨v, hv⟩ => by
      subst hv
      have := dotProduct_inv_mulVec_nonpos hM (fun i => (((c + 2 • M *ᵥ v) i : ℤ) : ℚ))
      rw [hq v] at this
      have h : (g v : ℚ) ≤ (B : ℚ) := by linarith
      exact_mod_cast h⟩ ⟨g 0, 0, rfl⟩
  refine ⟨v₀, fun v => ?_⟩
  simp only [hq]
  have : (g v : ℚ) ≤ g v₀ := by exact_mod_cast hv₀ _ ⟨v, rfl⟩
  linarith

end Matrix

namespace CartanMatrix

/-- The negative of `E₈` is even, so that zero is a characteristic covector. -/
theorem two_dvd_neg_E₈_apply (i : Fin 8) : 2 ∣ (0 : Fin 8 → ℤ) i + (-E₈) i i := by
  revert i
  decide

/-- Minus `E₈` is negative definite over the rationals. -/
theorem negDef_neg_E₈ : (-((-E₈).map (Int.cast : ℤ → ℚ))).PosDef := by
  have hT : (E₈Triangular.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [← Int.cast_det, det_E₈Triangular]
    norm_num
  have h : (Matrix.diagonal fun i => (((![2, 2, 6, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i : ℤ) : ℚ))
      |>.PosDef := by
    refine Matrix.PosDef.diagonal fun i => ?_
    fin_cases i <;> norm_num
  have e : (E₈Triangular.map (Int.cast : ℤ → ℚ))ᵀ * E₈.map (Int.cast : ℤ → ℚ) *
      E₈Triangular.map (Int.cast : ℤ → ℚ) =
        Matrix.diagonal fun i => ((![2, 2, 6, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i : ℚ) := by
    have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M.map (Int.cast : ℤ → ℚ))
      E₈Triangular_transpose_mul_E₈_mul
    rw [← Matrix.diagonal_map (by simp : ((0 : ℤ) : ℚ) = 0), ← h]
    ext i j
    simp [Matrix.mul_apply]
  rw [show -((-E₈).map (Int.cast : ℤ → ℚ)) = E₈.map Int.cast by ext; simp]
  rw [← (isUnit_iff_isUnit_det _ |>.2 (IsUnit.mk0 _ hT)).posDef_star_left_conjugate_iff,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, e]
  exact h

/-- For the negative definite `E₈` lattice the greatest shift `(c² + 8) / 4` of a characteristic
covector is `2`, taken at `c = 0`. -/
theorem isGreatest_square_neg_E₈ :
    IsGreatest {r : ℚ | ∃ c : Fin 8 → ℤ, (∀ i, 2 ∣ c i + (-E₈) i i) ∧
      r = ((fun i => (c i : ℚ)) ⬝ᵥ ((-E₈).map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun i => (c i : ℚ)) + 8) /
        4}
      2 := by
  refine ⟨⟨0, two_dvd_neg_E₈_apply, ?_⟩, ?_⟩
  · simp [dotProduct]
    norm_num
  · rintro r ⟨c, -, rfl⟩
    linarith [dotProduct_inv_mulVec_nonpos negDef_neg_E₈ (fun i => (c i : ℚ))]

end CartanMatrix
