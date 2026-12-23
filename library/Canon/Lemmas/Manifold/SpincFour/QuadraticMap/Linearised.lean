/-
The derivative of the quadratic map at a nonzero spinor.
-/
import Canon.Lemmas.Manifold.SpincFour.QuadraticMap.Field

/-!
# The quadratic map at a nonzero spinor

At a point where the spinor `ψ` is nonzero the linear map `φ ↦ σ(ψ, φ)` into self-dual two-forms
is onto, in the form that a self-dual form orthogonal to its values vanishes, and its kernel is
the line of `i ψ`.

## Main results

* `eq_zero_of_cliffordTwoForm_mulVec_eq_zero`: a self-dual form killing a nonzero spinor vanishes.
* `eq_zero_of_forall_sum_spinorTwoForm`: the map is onto.
* `spinorTwoForm_eq_zero_iff`: its kernel.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {i : S.Index} {x : M}

/-- A trace-free skew-Hermitian matrix of size two killing a nonzero vector vanishes. -/
theorem eq_zero_of_mulVec_eq_zero {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : Tᴴ = -T)
    (h0 : T.trace = 0) {ψ : Fin 2 → ℂ} (hψ : ψ ≠ 0) (h : T *ᵥ ψ = 0) : T = 0 := by
  have h11 : T 1 1 = -T 0 0 := by
    rw [trace_fin_two] at h0
    linear_combination h0
  have hsq : T * T = (T 0 0 * T 0 0 + T 0 1 * T 1 0) • 1 := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;> ring
  have hc : T 0 0 * T 0 0 + T 0 1 * T 1 0 = 0 := by
    have h2 : (T * T) *ᵥ ψ = 0 := by rw [← mulVec_mulVec, h, mulVec_zero]
    rw [hsq, smul_mulVec, one_mulVec, smul_eq_zero] at h2
    exact h2.resolve_right hψ
  open scoped ComplexOrder in
    refine trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
  rw [hT, Matrix.neg_mul, hsq, hc, zero_smul, neg_zero, trace_zero]

/-- The action of the zero form. -/
theorem cliffordTwoForm_zero : S.cliffordTwoForm i x 0 = 0 := by
  obtain ⟨B, hB, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin x
  simp [cliffordTwoForm_eq_sum _ hB]

/-- **A self-dual form killing a nonzero spinor vanishes.** -/
theorem eq_zero_of_cliffordTwoForm_mulVec_eq_zero (hx : x ∈ S.baseSet i)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : hodgeStar g o 2 β x = β x)
    {ψ : Fin 2 → ℂ} (hψ : ψ ≠ 0) (h : S.cliffordTwoForm i x (β x) *ᵥ ψ = 0) : β x = 0 := by
  rw [← twoFormOfMatrix_cliffordTwoForm hx hβ, eq_zero_of_mulVec_eq_zero
    (conjTranspose_cliffordTwoForm _) (trace_cliffordTwoForm hx _) hψ h, map_zero]

/-- **The map is onto**: a self-dual form orthogonal to all `σ(ψ, φ)` vanishes. -/
theorem eq_zero_of_forall_sum_spinorTwoForm (hx : x ∈ S.baseSet i)
    {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : hodgeStar g o 2 β x = β x)
    {ψ : Fin 2 → ℂ} (hψ : ψ ≠ 0)
    (h : ∀ φ, ∑ k, ∑ l, β x ![b k, b l] * S.spinorTwoForm i x ψ φ ![b k, b l] = 0) : β x = 0 := by
  set w := (Complex.I • S.cliffordTwoForm i x (β x)) *ᵥ ψ with hw
  have h0 : (star w ⬝ᵥ w).re = 0 := by
    conv_lhs => arg 1; arg 2; rw [hw]
    rw [re_dotProduct_cliffordTwoForm hb, h, mul_zero]
  have hw0 : w = 0 := by
    rw [dotProduct, Complex.re_sum] at h0
    funext k
    have hn : ∀ j, (star w j * w j).re = Complex.normSq (w j) := fun j => by
      rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    simp only [hn] at h0
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => Complex.normSq_nonneg (w j)).1 h0 k (Finset.mem_univ k))
  rw [hw, smul_mulVec, smul_eq_zero] at hw0
  exact eq_zero_of_cliffordTwoForm_mulVec_eq_zero hx hβ hψ (hw0.resolve_left Complex.I_ne_zero)

/-- **The kernel**: `σ(ψ, φ) = 0` exactly for the real multiples `φ` of `i ψ`. -/
theorem spinorTwoForm_eq_zero_iff (hx : x ∈ S.baseSet i) {ψ φ : Fin 2 → ℂ} (hψ : ψ ≠ 0) :
    S.spinorTwoForm i x ψ φ = 0 ↔ ∃ t : ℝ, φ = ((t : ℂ) * Complex.I) • ψ := by
  constructor
  · intro h
    -- the Hermitian polar matrix is scalar
    set m := vecMulVec ψ (star φ) + vecMulVec φ (star ψ) with hm
    set c : ℂ := m.trace / 2
    have hmh : mᴴ = m := by
      rw [hm, conjTranspose_add, conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star,
        star_star, add_comm]
    have hc : star c = c := by
      rw [star_div₀, star_ofNat, ← trace_conjTranspose, hmh]
    have hz : S.twoFormOfMatrix i x (-Complex.I • (m - c • 1)) = 0 := by
      rw [smul_sub, map_sub, smul_smul, twoFormOfMatrix_smul_one hx, sub_zero, hm, smul_add,
        map_add, ← spinorTwoForm_apply, ← spinorTwoForm_apply, spinorTwoForm_comm φ ψ, h, add_zero]
    have key := cliffordTwoForm_twoFormOfMatrix (S := S) (T := -Complex.I • (m - c • 1)) hx
      (by rw [conjTranspose_smul, conjTranspose_sub, hmh, conjTranspose_smul, conjTranspose_one,
        hc, star_neg, Complex.star_def, Complex.conj_I, ← neg_smul, neg_neg])
      (by simp [c, trace_fin_two])
    rw [hz, cliffordTwoForm_zero, eq_comm, smul_eq_zero, or_iff_right
      (neg_ne_zero.2 Complex.I_ne_zero), sub_eq_zero] at key
    -- applied to `ψ`, it shows that `φ` is a multiple of `ψ`
    set a := star ψ ⬝ᵥ ψ
    have hv : (star φ ⬝ᵥ ψ) • ψ + a • φ = c • ψ := by
      have := congrArg (· *ᵥ ψ) key
      rw [hm, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, smul_mulVec, one_mulVec] at this
      simp only [op_smul_eq_smul] at this
      exact this
    have ha : a ≠ 0 := by
      open scoped ComplexOrder in exact fun h0 => hψ (dotProduct_star_self_eq_zero.1 h0)
    set lam := (c - star φ ⬝ᵥ ψ) / a
    have hφ : φ = lam • ψ := by
      have h2 : a • φ = (c - star φ ⬝ᵥ ψ) • ψ := by
        rw [sub_smul, ← hv, add_sub_cancel_left]
      rw [show lam = (c - star φ ⬝ᵥ ψ) / a from rfl, div_eq_inv_mul, mul_smul, ← h2,
        inv_smul_smul₀ ha]
    -- a multiple of a projection is scalar only if it vanishes
    have hre : lam.re = 0 := by
      have e : ∀ p q, (2 * lam.re : ℂ) * (ψ p * star (ψ q)) =
          c * (1 : Matrix (Fin 2) (Fin 2) ℂ) p q := by
        intro p q
        have := congrFun (congrFun key p) q
        simp only [hm, hφ, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
          smul_eq_mul, star_mul', Matrix.smul_apply] at this
        have hl : (2 * lam.re : ℂ) = lam + star lam := by
          rw [Complex.star_def, Complex.add_conj]
          push_cast
          ring
        rw [← this, hl]
        ring
      have e01 := e 0 1
      have e00 := e 0 0
      have e11 := e 1 1
      simp only [zero_ne_one, ne_eq, not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply_eq,
        mul_zero, mul_one, mul_eq_zero, star_eq_zero] at e01 e00 e11
      rcases e01 with hl | hl | hl
      · simpa using hl
      · rw [hl, zero_mul, mul_zero] at e00
        rw [← e00, mul_eq_zero] at e11
        rcases e11 with h2 | h2
        · simpa using h2
        · exact absurd (funext (Fin.forall_fin_two.2 ⟨hl, by simpa using h2⟩) : ψ = 0) hψ
      · rw [hl, zero_mul, mul_zero] at e11
        rw [← e11, mul_eq_zero] at e00
        rcases e00 with h2 | h2
        · simpa using h2
        · exact absurd (funext (Fin.forall_fin_two.2 ⟨by simpa using h2, hl⟩) : ψ = 0) hψ
    refine ⟨lam.im, ?_⟩
    rw [hφ]
    congr 1
    apply Complex.ext <;> simp [hre]
  · rintro ⟨t, rfl⟩
    have e : -Complex.I • vecMulVec ψ (star (((t : ℂ) * Complex.I) • ψ)) =
        (-t : ℂ) • vecMulVec ψ (star ψ) := by
      ext p q
      simp [vecMulVec_apply]
      ring_nf
      simp
    have h := S.twoFormOfMatrix_conjTranspose (i := i) (x := x) ((-t : ℂ) • vecMulVec ψ (star ψ))
    rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_neg, Complex.star_def,
      Complex.conj_ofReal] at h
    rw [spinorTwoForm_apply, e]
    have h2 : (2 : ℝ) • S.twoFormOfMatrix i x ((-t : ℂ) • vecMulVec ψ (star ψ)) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Manifold.SpincStructureFour
