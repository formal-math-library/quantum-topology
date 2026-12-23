/-
Frames of the real hyperplanes of the complex plane.
-/
import Canon.Lemmas.Manifold3.SteinFillable.LeviPositive
import Canon.Manifold3.SteinFillable

/-!
# Frames of real hyperplanes

The kernel of a real functional on `ℂ²` is a real hyperplane, which contains one complex line.  The
boundary orientation of the hyperplane is that of the frames `i n, v, i v`, where `n` points to the
positive side, `i n` lies in the hyperplane and `v` spans its complex line.

## Main results

* `Manifold3.SteinFillable.isBoundaryFrame_of_complexFrame`
* `Manifold3.SteinFillable.forall_isBoundaryFrame_iff`: an alternating form on the hyperplane is
  positive if and only if it is on the frames with a complex line.
-/

open Module

noncomputable section

namespace Manifold3.SteinFillable

/-- The determinant in the real coordinates of the complex plane. -/
def realDet : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap
    { toFun := fun v : ℂ × ℂ => ![v.1.re, v.1.im, v.2.re, v.2.im]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }

/-- The determinant as that of a matrix. -/
theorem realDet_eq_det (u : Fin 4 → ℂ × ℂ) : realDet u =
    (Matrix.of fun i => ![(u i).1.re, (u i).1.im, (u i).2.re, (u i).2.im]).det :=
  rfl

/-- A frame is positive if its determinant is. -/
theorem isPositiveFrame_iff_realDet (u : Fin 4 → ℂ × ℂ) :
    IsSteinFillable.IsPositiveFrame u ↔ 0 < realDet u :=
  Iff.rfl

/-- The determinant of two vectors and a complex line. -/
theorem realDet_apply (n r u : ℂ × ℂ) :
    realDet ![n, r, u, Complex.I • u] =
      ((starRingEnd ℂ) (n.1 * u.2 - n.2 * u.1) * (r.1 * u.2 - r.2 * u.1)).im := by
  rw [realDet_eq_det]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The values of two alternating forms of top degree are proportional. -/
theorem apply_mul_apply_comm (ω η : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ) (u v : Fin 4 → ℂ × ℂ) :
    ω u * η v = ω v * η u := by
  let b : Basis (Fin 4) ℝ (ℂ × ℂ) :=
    (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv
  rw [ω.eq_smul_basis_det b, η.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  ring

variable {φ : ℂ × ℂ →L[ℝ] ℝ}

/-- A non-zero functional has a complex frame: a vector `n` on which it is `1` with `i n` in the
kernel, and a non-zero vector `v` with `v` and `i v` in the kernel. -/
theorem exists_complexFrame (hφ : φ ≠ 0) : ∃ n v : ℂ × ℂ, φ n = 1 ∧ φ (Complex.I • n) = 0 ∧
    v ≠ 0 ∧ φ v = 0 ∧ φ (Complex.I • v) = 0 := by
  obtain ⟨L, -, hre, him⟩ := exists_re_eq φ
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact hφ (ContinuousLinearMap.ext fun w => by rw [← hre, h, Complex.zero_re, zero_apply])
  have h1 : L ((L w)⁻¹ • w) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  have h2 : L (L (0, 1), -L (1, 0)) = 0 := by
    have h3 : ((L (0, 1), -L (1, 0)) : ℂ × ℂ) = L (0, 1) • (1, 0) - L (1, 0) • (0, 1) := by
      simp
    rw [h3, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  refine ⟨(L w)⁻¹ • w, (L (0, 1), -L (1, 0)), by rw [← hre, h1, Complex.one_re], ?_, fun h => hw ?_,
    by rw [← hre, h2, Complex.zero_re], ?_⟩
  · rw [← neg_eq_zero, ← him, h1, Complex.one_im]
  · have h4 : w = w.1 • (1, 0) + w.2 • (0, 1) := by simp
    rw [Prod.mk_eq_zero, neg_eq_zero] at h
    rw [h4, map_add, map_smul, map_smul, h.1, h.2, smul_zero, smul_zero, add_zero]
  · rw [← neg_eq_zero, ← him, h2, Complex.zero_im]

/-- A complex frame gives a boundary frame. -/
theorem isBoundaryFrame_of_complexFrame {n v : ℂ × ℂ} (hn : φ n = 1) (hn' : φ (Complex.I • n) = 0)
    (hv0 : v ≠ 0) (hv : φ v = 0) (hv' : φ (Complex.I • v) = 0) :
    IsSteinFillable.IsBoundaryFrame φ ![Complex.I • n, v, Complex.I • v] := by
  obtain ⟨L, -, hre, him⟩ := exists_re_eq φ
  have hLn : L n = 1 := Complex.ext (by rw [hre, hn, Complex.one_re])
    (by rw [him, hn', neg_zero, Complex.one_im])
  have hLv : L v = 0 := Complex.ext (by rw [hre, hv, Complex.zero_re])
    (by rw [him, hv', neg_zero, Complex.zero_im])
  -- the determinant with `v` is proportional to `L`
  have hLm : ∀ m : ℂ × ℂ, L m = m.1 * L (1, 0) + m.2 * L (0, 1) := fun m => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  have hD : ∀ m : ℂ × ℂ, m.1 * v.2 - m.2 * v.1 = L m * (n.1 * v.2 - n.2 * v.1) := fun m => by
    rw [hLm] at hLn hLv ⊢
    linear_combination (m.1 * n.2 - m.2 * n.1) * hLv - (m.1 * v.2 - m.2 * v.1) * hLn
  have hD0 : n.1 * v.2 - n.2 * v.1 ≠ 0 := fun h => hv0 (Prod.ext
    (by simpa [h] using hD (0, 1)) (by simpa [h] using hD (1, 0)))
  intro m hm
  have h1 : (Fin.cons m ![Complex.I • n, v, Complex.I • v] : Fin 4 → ℂ × ℂ) =
    ![m, Complex.I • n, v, Complex.I • v] := rfl
  have h2 : ∀ a d : ℂ, ((starRingEnd ℂ) (a * d) * (Complex.I • 1 * d)).im =
      a.re * Complex.normSq d := fun a d => by
    simp [Complex.normSq_apply]
    ring
  rw [h1, isPositiveFrame_iff_realDet, realDet_apply, hD m, hD (Complex.I • n), map_smul,
    hLn, h2, hre]
  exact mul_pos hm (Complex.normSq_pos.2 hD0)

/-- **Positive forms on a real hyperplane.**  Let the value of an alternating form on the frames
`r, v, i v` of the kernel of `φ`, where `v` spans its complex line, be `-φ (i r) L v`.  Then it is
positive on all boundary frames of the kernel if and only if `L` is positive. -/
theorem forall_isBoundaryFrame_iff (hφ : φ ≠ 0) {η : (ℂ × ℂ) [⋀^Fin 3]→ₗ[ℝ] ℝ} {L : ℂ × ℂ → ℝ}
    (hη : ∀ r v, φ r = 0 → φ v = 0 → φ (Complex.I • v) = 0 →
      η ![r, v, Complex.I • v] = -φ (Complex.I • r) * L v) :
    (∀ e : Fin 3 → ℂ × ℂ, (∀ j, φ (e j) = 0) → IsSteinFillable.IsBoundaryFrame φ e → 0 < η e) ↔
      ∀ v, v ≠ 0 → φ v = 0 → φ (Complex.I • v) = 0 → 0 < L v := by
  obtain ⟨n, v, hn, hn', hv0, hv, hv'⟩ := exists_complexFrame hφ
  have hηL : ∀ v, φ v = 0 → φ (Complex.I • v) = 0 → η ![Complex.I • n, v, Complex.I • v] = L v := by
    intro v hv hv'
    rw [hη _ _ hn' hv hv', smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hn, neg_neg, one_mul]
  constructor
  · intro h v hv0 hv hv'
    rw [← hηL v hv hv']
    refine h _ (fun j => ?_) (isBoundaryFrame_of_complexFrame hn hn' hv0 hv hv')
    fin_cases j
    exacts [hn', hv, hv']
  · intro h e he hpos
    -- the forms of top degree `φ ∧ η` and the determinant are proportional
    let Ψ : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
      AlternatingMap.alternatizeUncurryFin (φ.toLinearMap.smulRight η)
    have hΨ : ∀ e : Fin 3 → ℂ × ℂ, (∀ j, φ (e j) = 0) → Ψ (Fin.cons n e) = η e := fun e he => by
      simp [Ψ, AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ, he, hn]
    have h1 := apply_mul_apply_comm Ψ realDet (Fin.cons n e)
      (Fin.cons n ![Complex.I • n, v, Complex.I • v])
    have h2 : 0 < realDet (Fin.cons n e) := hpos n (hn ▸ one_pos)
    have h3 : 0 < realDet (Fin.cons n ![Complex.I • n, v, Complex.I • v]) :=
      isBoundaryFrame_of_complexFrame hn hn' hv0 hv hv' n (hn ▸ one_pos)
    rw [hΨ e he, hΨ _ fun j => by fin_cases j; exacts [hn', hv, hv'], hηL v hv hv'] at h1
    exact (mul_pos_iff_of_pos_right h3).1 (h1 ▸ mul_pos (h v hv0 hv hv') h2)

end Manifold3.SteinFillable
