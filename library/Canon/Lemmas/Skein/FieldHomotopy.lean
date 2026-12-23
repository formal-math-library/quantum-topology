/-
Homotopy of transverse vector fields along an arc of a curve of `ℝ³`.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Transverse fields along an arc are homotopic

Along an arc of a curve of `ℝ³` with velocity `T`, two smooth fields `ν₀`, `ν₁` which are nowhere
multiples of `T` are joined by a smooth family of such fields, and the family may be kept equal
to `ν₀` near the ends of the arc.  This is what makes the framing of a band free over a window
of its core: the set of directions transverse to `T` is connected, and the window is an
interval.

## Main result

* `Skein.exists_field_homotopy`: the homotopy, relative to the ends of the window.

## Proof

The fields are first composed with a smooth map of the line into the window which fixes the
inner window, so that they are transverse everywhere.  In the frame `T`, `ν₀`, `T × ν₀` the
field `ν₁` has coordinates `α`, `x`, `y` with `(x, y) ≠ 0`, and `ν₀` has coordinates
`0`, `1`, `0`.  The curve `Z = x + i y` of the punctured plane is contracted along its parameter
to the point `Z c`, which a complex logarithm joins to `1`.
-/

open scoped ContDiff

open Set

namespace Skein

/-- The squared length of the cross product of two independent vectors of `ℝ³` is positive. -/
private theorem cross_sq_pos {a b : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![a, b]) :
    0 < (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
      (a 0 * b 1 - a 1 * b 0) ^ 2 := by
  by_contra hneg
  have h0 : (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
      (a 0 * b 1 - a 1 * b 0) ^ 2 = 0 := by
    apply le_antisymm (not_lt.1 hneg)
    positivity
  have e0 : a 1 * b 2 - a 2 * b 1 = 0 := by
    nlinarith [sq_nonneg (a 1 * b 2 - a 2 * b 1), sq_nonneg (a 2 * b 0 - a 0 * b 2),
      sq_nonneg (a 0 * b 1 - a 1 * b 0)]
  have e1 : a 2 * b 0 - a 0 * b 2 = 0 := by
    nlinarith [sq_nonneg (a 1 * b 2 - a 2 * b 1), sq_nonneg (a 2 * b 0 - a 0 * b 2),
      sq_nonneg (a 0 * b 1 - a 1 * b 0)]
  have e2 : a 0 * b 1 - a 1 * b 0 = 0 := by
    nlinarith [sq_nonneg (a 1 * b 2 - a 2 * b 1), sq_nonneg (a 2 * b 0 - a 0 * b 2),
      sq_nonneg (a 0 * b 1 - a 1 * b 0)]
  have hpair := LinearIndependent.pair_iff.1 h
  have key : ∀ k : Fin 3, a k = 0 := by
    intro k
    have hk : b k • a + (-a k) • b = 0 := by
      ext j
      fin_cases k <;> fin_cases j <;> simp <;> linarith
    have := (hpair _ _ hk).2
    linarith
  have ha : a = 0 := by
    ext k
    simpa using key k
  exact h.ne_zero 0 (by simpa using ha)

/-- A vector with a nonzero coordinate along `b` or along the cross product of `a` and `b` is
not a multiple of `a`, when `a` and `b` are independent. -/
private theorem linearIndependent_pair_combination {a b : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![a, b]) (α x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    LinearIndependent ℝ ![a, α • a + x • b +
      y • (!₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] :
        EuclideanSpace ℝ (Fin 3))] := by
  have hD := cross_sq_pos h
  have hpair := LinearIndependent.pair_iff.1 h
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hst
  have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hst
  have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2
  have hty : t * y = 0 := by
    have h3 : t * y * ((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2) = 0 := by
      linear_combination (a 1 * b 2 - a 2 * b 1) * c0 + (a 2 * b 0 - a 0 * b 2) * c1 +
        (a 0 * b 1 - a 1 * b 0) * c2
    rcases mul_eq_zero.1 h3 with h' | h'
    · exact h'
    · exact absurd h' hD.ne'
  have hrel : (s + t * α) • a + (t * x) • b = 0 := by
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linear_combination c0 - (a 1 * b 2 - a 2 * b 1) * hty
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linear_combination c1 - (a 2 * b 0 - a 0 * b 2) * hty
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      linear_combination c2 - (a 0 * b 1 - a 1 * b 0) * hty
  obtain ⟨h4, h5⟩ := hpair _ _ hrel
  have ht : t = 0 := by
    rcases hxy with hx | hy
    · exact (mul_eq_zero.1 h5).resolve_right hx
    · exact (mul_eq_zero.1 hty).resolve_right hy
  refine ⟨?_, ht⟩
  rw [ht] at h4
  linarith

/-- A smooth curve `(x, y)` in the punctured plane is joined to the constant curve `(1, 0)` by a
smooth family of curves in the punctured plane, which does not move where the cut-off `lam`
vanishes and reaches `(x, y)` where `lam` is one. -/
private theorem exists_plane_homotopy {x y lam : ℝ → ℝ} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hlam : ContDiff ℝ ∞ lam) (hxy : ∀ τ, x τ ≠ 0 ∨ y τ ≠ 0) (c : ℝ) :
    ∃ X Y : ℝ × ℝ → ℝ, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧
      (∀ τ, X (0, τ) = 1 ∧ Y (0, τ) = 0) ∧
      (∀ u τ, lam τ = 0 → X (u, τ) = 1 ∧ Y (u, τ) = 0) ∧
      (∀ τ, lam τ = 1 → X (1, τ) = x τ ∧ Y (1, τ) = y τ) ∧
      ∀ u τ, X (u, τ) ≠ 0 ∨ Y (u, τ) ≠ 0 := by
  set Z : ℝ → ℂ := fun τ => (x τ : ℂ) + (y τ : ℂ) * Complex.I with hZ
  have hZre : ∀ τ, (Z τ).re = x τ := fun τ => by simp [hZ]
  have hZim : ∀ τ, (Z τ).im = y τ := fun τ => by simp [hZ]
  have hZne : ∀ τ, Z τ ≠ 0 := by
    intro τ h0
    rcases hxy τ with h | h
    · exact h (by rw [← hZre, h0, Complex.zero_re])
    · exact h (by rw [← hZim, h0, Complex.zero_im])
  have hZs : ContDiff ℝ ∞ Z :=
    (Complex.ofRealCLM.contDiff.comp hx).add
      ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)
  set z : ℝ × ℝ → ℂ := fun p => Z (c + p.1 * lam p.2 * (p.2 - c)) * (Z c)⁻¹ *
    Complex.exp (((p.1 * lam p.2 : ℝ) : ℂ) * Complex.log (Z c)) with hz
  have hκ : ContDiff ℝ ∞ fun p : ℝ × ℝ => c + p.1 * lam p.2 * (p.2 - c) :=
    contDiff_const.add ((contDiff_fst.mul (hlam.comp contDiff_snd)).mul
      (contDiff_snd.sub contDiff_const))
  have hzs : ContDiff ℝ ∞ z := by
    refine ((hZs.comp hκ).mul contDiff_const).mul (ContDiff.cexp ?_)
    exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul (hlam.comp contDiff_snd))).mul contDiff_const
  have hzne : ∀ p, z p ≠ 0 := fun p =>
    mul_ne_zero (mul_ne_zero (hZne _) (inv_ne_zero (hZne c))) (Complex.exp_ne_zero _)
  have hz0 : ∀ u τ, u * lam τ = 0 → z (u, τ) = 1 := by
    intro u τ h
    simp only [hz, h, zero_mul, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    exact mul_inv_cancel₀ (hZne c)
  have hz1 : ∀ τ, lam τ = 1 → z (1, τ) = Z τ := by
    intro τ h
    simp only [hz, h, one_mul, Complex.ofReal_one, add_sub_cancel, Complex.exp_log (hZne c)]
    rw [mul_assoc, inv_mul_cancel₀ (hZne c), mul_one]
  refine ⟨fun p => (z p).re, fun p => (z p).im, Complex.reCLM.contDiff.comp hzs,
    Complex.imCLM.contDiff.comp hzs, fun τ => ?_, fun u τ h => ?_, fun τ h => ?_, fun u τ => ?_⟩
  · show (z (0, τ)).re = 1 ∧ (z (0, τ)).im = 0
    rw [hz0 0 τ (zero_mul _)]
    simp
  · show (z (u, τ)).re = 1 ∧ (z (u, τ)).im = 0
    rw [hz0 u τ (by rw [h, mul_zero])]
    simp
  · show (z (1, τ)).re = x τ ∧ (z (1, τ)).im = y τ
    rw [hz1 τ h]
    exact ⟨hZre τ, hZim τ⟩
  · show (z (u, τ)).re ≠ 0 ∨ (z (u, τ)).im ≠ 0
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hzne (u, τ) (Complex.ext hcon.1 hcon.2)

/-- The statement of `exists_field_homotopy` for fields which are transverse along the whole
line, with any smooth cut-off `lam` in place of the windows. -/
private theorem exists_field_homotopy_aux {T ν₀ ν₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : ContDiff ℝ ∞ T) (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁)
    (h₀ : ∀ τ, LinearIndependent ℝ ![T τ, ν₀ τ]) (h₁ : ∀ τ, LinearIndependent ℝ ![T τ, ν₁ τ])
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (c : ℝ) :
    ∃ W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ W ∧ (∀ τ, W (0, τ) = ν₀ τ) ∧
      (∀ u τ, lam τ = 0 → W (u, τ) = ν₀ τ) ∧ (∀ τ, lam τ = 1 → W (1, τ) = ν₁ τ) ∧
      ∀ u τ, LinearIndependent ℝ ![T τ, W (u, τ)] := by
  have ht : ∀ k, ContDiff ℝ ∞ fun τ => T τ k := fun k => contDiff_euclidean.1 hT k
  have hp : ∀ k, ContDiff ℝ ∞ fun τ => ν₀ τ k := fun k => contDiff_euclidean.1 hν₀ k
  have hq : ∀ k, ContDiff ℝ ∞ fun τ => ν₁ τ k := fun k => contDiff_euclidean.1 hν₁ k
  -- the cross product of `T` and `ν₀`, its squared length, and the coordinates of `ν₁`
  set n0 : ℝ → ℝ := fun τ => T τ 1 * ν₀ τ 2 - T τ 2 * ν₀ τ 1 with hn0
  set n1 : ℝ → ℝ := fun τ => T τ 2 * ν₀ τ 0 - T τ 0 * ν₀ τ 2 with hn1
  set n2 : ℝ → ℝ := fun τ => T τ 0 * ν₀ τ 1 - T τ 1 * ν₀ τ 0 with hn2
  have hn0s : ContDiff ℝ ∞ n0 := ((ht 1).mul (hp 2)).sub ((ht 2).mul (hp 1))
  have hn1s : ContDiff ℝ ∞ n1 := ((ht 2).mul (hp 0)).sub ((ht 0).mul (hp 2))
  have hn2s : ContDiff ℝ ∞ n2 := ((ht 0).mul (hp 1)).sub ((ht 1).mul (hp 0))
  set N : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => !₂[n0 τ, n1 τ, n2 τ] with hN
  have hNs : ContDiff ℝ ∞ N := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact hn0s
    · exact hn1s
    · exact hn2s
  set D : ℝ → ℝ := fun τ => n0 τ ^ 2 + n1 τ ^ 2 + n2 τ ^ 2 with hD
  have hDs : ContDiff ℝ ∞ D := ((hn0s.pow 2).add (hn1s.pow 2)).add (hn2s.pow 2)
  have hDpos : ∀ τ, 0 < D τ := fun τ => cross_sq_pos (h₀ τ)
  have hDne : ∀ τ, D τ ≠ 0 := fun τ => (hDpos τ).ne'
  set α : ℝ → ℝ := fun τ => (ν₁ τ 0 * (ν₀ τ 1 * n2 τ - ν₀ τ 2 * n1 τ) +
    ν₁ τ 1 * (ν₀ τ 2 * n0 τ - ν₀ τ 0 * n2 τ) + ν₁ τ 2 * (ν₀ τ 0 * n1 τ - ν₀ τ 1 * n0 τ)) / D τ
    with hα
  set x : ℝ → ℝ := fun τ => (ν₁ τ 0 * (n1 τ * T τ 2 - n2 τ * T τ 1) +
    ν₁ τ 1 * (n2 τ * T τ 0 - n0 τ * T τ 2) + ν₁ τ 2 * (n0 τ * T τ 1 - n1 τ * T τ 0)) / D τ
    with hx
  set y : ℝ → ℝ := fun τ => (ν₁ τ 0 * n0 τ + ν₁ τ 1 * n1 τ + ν₁ τ 2 * n2 τ) / D τ with hy
  have hαs : ContDiff ℝ ∞ α := by
    refine ContDiff.div ?_ hDs hDne
    exact (((hq 0).mul (((hp 1).mul hn2s).sub ((hp 2).mul hn1s))).add
      ((hq 1).mul (((hp 2).mul hn0s).sub ((hp 0).mul hn2s)))).add
      ((hq 2).mul (((hp 0).mul hn1s).sub ((hp 1).mul hn0s)))
  have hxs : ContDiff ℝ ∞ x := by
    refine ContDiff.div ?_ hDs hDne
    exact (((hq 0).mul ((hn1s.mul (ht 2)).sub (hn2s.mul (ht 1)))).add
      ((hq 1).mul ((hn2s.mul (ht 0)).sub (hn0s.mul (ht 2))))).add
      ((hq 2).mul ((hn0s.mul (ht 1)).sub (hn1s.mul (ht 0))))
  have hys : ContDiff ℝ ∞ y := by
    refine ContDiff.div ?_ hDs hDne
    exact (((hq 0).mul hn0s).add ((hq 1).mul hn1s)).add ((hq 2).mul hn2s)
  -- `ν₁` in the frame `T`, `ν₀`, `N`
  have hdec : ∀ τ, ν₁ τ = α τ • T τ + x τ • ν₀ τ + y τ • N τ := by
    intro τ
    have hd := hDne τ
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hN,
        Matrix.cons_val_zero, hα, hx, hy]
      field_simp
      simp only [hD, hn0, hn1, hn2]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hN,
        Matrix.cons_val_one, Matrix.cons_val_zero, hα, hx, hy]
      field_simp
      simp only [hD, hn0, hn1, hn2]
      ring
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hN,
        Matrix.cons_val, hα, hx, hy]
      field_simp
      simp only [hD, hn0, hn1, hn2]
      ring
  have hxy : ∀ τ, x τ ≠ 0 ∨ y τ ≠ 0 := by
    intro τ
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have h2 : (-α τ) • T τ + (1 : ℝ) • ν₁ τ = 0 := by
      rw [hdec τ, hcon.1, hcon.2]
      simp
    exact one_ne_zero (LinearIndependent.pair_iff.1 (h₁ τ) _ _ h2).2
  obtain ⟨X, Y, hXs, hYs, hXY0, hXYlam, hXY1, hXYne⟩ :=
    exists_plane_homotopy hxs hys hlam hxy c
  refine ⟨fun p => (p.1 * lam p.2 * α p.2) • T p.2 + X p • ν₀ p.2 + Y p • N p.2, ?_,
    fun τ => ?_, fun u τ h => ?_, fun τ h => ?_, fun u τ => ?_⟩
  · exact (((contDiff_fst.mul (hlam.comp contDiff_snd)).mul (hαs.comp contDiff_snd)).smul
      (hT.comp contDiff_snd)).add (hXs.smul (hν₀.comp contDiff_snd)) |>.add
      (hYs.smul (hNs.comp contDiff_snd))
  · simp [(hXY0 τ).1, (hXY0 τ).2]
  · simp [(hXYlam u τ h).1, (hXYlam u τ h).2, h]
  · simp only [(hXY1 τ h).1, (hXY1 τ h).2, h, one_mul]
    exact (hdec τ).symm
  · exact linearIndependent_pair_combination (h₀ τ) _ _ _ (hXYne u τ)

/-- A smooth cut-off of the line which is one on `[c₁, d₁]` and zero outside `(c, d)`. -/
private theorem exists_cutoff {c c₁ d₁ d : ℝ} (hc : c < c₁) (hd : d₁ < d) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ τ, 0 ≤ χ τ ∧ χ τ ≤ 1) ∧ (∀ τ ∈ Icc c₁ d₁, χ τ = 1) ∧
      ∀ τ, τ ∉ Ioo c d → χ τ = 0 := by
  have hc' : 0 < c₁ - c := sub_pos.2 hc
  have hd' : 0 < d - d₁ := sub_pos.2 hd
  refine ⟨fun τ => Real.smoothTransition ((τ - c) / (c₁ - c)) *
    Real.smoothTransition ((d - τ) / (d - d₁)), ?_, fun τ => ⟨?_, ?_⟩, fun τ hτ => ?_,
    fun τ hτ => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · have e1 : 1 ≤ (τ - c) / (c₁ - c) := by
      rw [le_div_iff₀ hc']
      linarith [hτ.1]
    have e2 : 1 ≤ (d - τ) / (d - d₁) := by
      rw [le_div_iff₀ hd']
      linarith [hτ.2]
    show Real.smoothTransition ((τ - c) / (c₁ - c)) *
      Real.smoothTransition ((d - τ) / (d - d₁)) = 1
    rw [Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2, mul_one]
  · show Real.smoothTransition ((τ - c) / (c₁ - c)) *
      Real.smoothTransition ((d - τ) / (d - d₁)) = 0
    by_cases h : c < τ
    · have hdτ : d ≤ τ := by
        by_contra h'
        exact hτ ⟨h, not_le.1 h'⟩
      have e2 : (d - τ) / (d - d₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le
      rw [Real.smoothTransition.zero_of_nonpos e2, mul_zero]
    · have e1 : (τ - c) / (c₁ - c) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) hc'.le
      rw [Real.smoothTransition.zero_of_nonpos e1, zero_mul]

/-- **Transverse fields along an arc are homotopic relative to the ends.**  Let `T`, `ν₀`, `ν₁`
be smooth fields of vectors of `ℝ³` along the line such that, over the window `[a, b]`, neither
`ν₀` nor `ν₁` is a multiple of `T`, which is not zero.  Then there is a smooth family of fields
`W u`, nowhere a multiple of `T` over the window for `0 ≤ u ≤ 1`, which starts at `ν₀`, stays
equal to `ν₀` outside the smaller window `(a₁, b₂)`, and ends at `ν₁` on the inner window
`[a', b']`. -/
theorem exists_field_homotopy {T ν₀ ν₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hT : ContDiff ℝ ∞ T)
    (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁) {a a₁ a' b' b₂ b : ℝ} (h1 : a < a₁)
    (h2 : a₁ < a') (h3 : a' ≤ b') (h4 : b' < b₂) (h5 : b₂ < b)
    (h₀ : ∀ τ ∈ Icc a b, LinearIndependent ℝ ![T τ, ν₀ τ])
    (h₁ : ∀ τ ∈ Icc a b, LinearIndependent ℝ ![T τ, ν₁ τ]) :
    ∃ W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ W ∧ (∀ τ, W (0, τ) = ν₀ τ) ∧
      (∀ u τ, τ ∉ Ioo a₁ b₂ → W (u, τ) = ν₀ τ) ∧ (∀ τ ∈ Icc a' b', W (1, τ) = ν₁ τ) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc a b, LinearIndependent ℝ ![T τ, W (u, τ)] := by
  have h12 : a₁ ≤ b₂ := by linarith
  -- a smooth map `ρ` of the line into the window `[a, b]` which fixes `[a₁, b₂]`
  obtain ⟨χ, hχs, hχ01, hχ1, hχ0⟩ := exists_cutoff h1 h5
  set ρ : ℝ → ℝ := fun τ => χ τ * τ + (1 - χ τ) * a₁ with hρ
  have hρs : ContDiff ℝ ∞ ρ :=
    (hχs.mul contDiff_id).add ((contDiff_const.sub hχs).mul contDiff_const)
  have hρid : ∀ τ ∈ Icc a₁ b₂, ρ τ = τ := by
    intro τ hτ
    simp only [hρ, hχ1 τ hτ]
    ring
  have hρmem : ∀ τ, ρ τ ∈ Icc a b := by
    intro τ
    by_cases hτ : τ ∈ Ioo a b
    · obtain ⟨k0, k1⟩ := hχ01 τ
      constructor
      · show a ≤ χ τ * τ + (1 - χ τ) * a₁
        nlinarith [hτ.1, mul_nonneg k0 (sub_nonneg.2 hτ.1.le),
          mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 h1.le)]
      · show χ τ * τ + (1 - χ τ) * a₁ ≤ b
        nlinarith [hτ.2, mul_nonneg k0 (sub_nonneg.2 hτ.2.le),
          mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 (h12.trans h5.le))]
    · have e : ρ τ = a₁ := by
        simp only [hρ, hχ0 τ hτ]
        ring
      rw [e]
      exact ⟨h1.le, h12.trans h5.le⟩
  -- the cut-off of the homotopy
  obtain ⟨lam, hlams, -, hlam1, hlam0⟩ := exists_cutoff h2 h4
  obtain ⟨W', hW's, hW'0, hW'lam, hW'1, hW'ind⟩ :=
    exists_field_homotopy_aux (hT.comp hρs) (hν₀.comp hρs) (hν₁.comp hρs)
      (fun τ => h₀ _ (hρmem τ)) (fun τ => h₁ _ (hρmem τ)) hlams a₁
  refine ⟨fun p => ν₀ p.2 + (W' p - ν₀ (ρ p.2)), ?_, fun τ => ?_, fun u τ hτ => ?_,
    fun τ hτ => ?_, fun u _ τ hτ => ?_⟩
  · exact (hν₀.comp contDiff_snd).add (hW's.sub (hν₀.comp (hρs.comp contDiff_snd)))
  · show ν₀ τ + (W' (0, τ) - ν₀ (ρ τ)) = ν₀ τ
    rw [hW'0 τ]
    simp
  · show ν₀ τ + (W' (u, τ) - ν₀ (ρ τ)) = ν₀ τ
    rw [hW'lam u τ (hlam0 τ hτ)]
    simp
  · have hτ' : τ ∈ Icc a₁ b₂ := ⟨h2.le.trans hτ.1, hτ.2.trans h4.le⟩
    show ν₀ τ + (W' (1, τ) - ν₀ (ρ τ)) = ν₁ τ
    rw [hW'1 τ (hlam1 τ hτ)]
    simp [hρid τ hτ']
  · show LinearIndependent ℝ ![T τ, ν₀ τ + (W' (u, τ) - ν₀ (ρ τ))]
    by_cases hτ' : τ ∈ Ioo a₁ b₂
    · have e := hρid τ ⟨hτ'.1.le, hτ'.2.le⟩
      have hi := hW'ind u τ
      simp only [Function.comp_apply, e] at hi
      simpa [e] using hi
    · rw [hW'lam u τ (hlam0 τ hτ')]
      simpa using h₀ τ hτ

end Skein
