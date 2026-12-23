/-
The reparametrisation of a band along the window of a ball.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossModel
import Canon.Lemmas.Skein.Fibred.HalfTwistFraming

/-!
# The reparametrisation of a band along the window of a ball

A band `c` which passes a ball `φ` along a strip `t ↦ t₀ + c₀ t`, `|t| ≤ 3`, of its parameter
runs through less than one period there, so `6 |c₀| < 1`.  For a smooth reparametrisation `S` of
the line with nowhere vanishing derivative which shifts by `1` or by `-1` when its variable grows
by `1`, the band `(x, u) ↦ c (S x, e u)` is again a band around the same core; and if `S` is the
affine function `x ↦ t₀ + c₀ (8 (x - 1/2))` on the window `|x - 1/2| ≤ 1/3`, its core meets the
image of the inner cube only over the windows `|x - 1/2 - k| ≤ 5/16`.

## Main definitions and results

* `Skein.KCF.reparamBand`: the reparametrised band.
* `Skein.KCF.isBand_reparamBand`: it is smooth, periodic, immersed along its core, and its core
  is injective modulo the integers and interior.
* `Skein.KCF.six_mul_abs_lt_one_of_strip`: the speed of a strip of a periodic band.
* `Skein.KCF.exists_int_abs_le_of_mem_innerCube`: the core off the windows misses the inner cube.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A function on the line which is injective and grows by `m = ±1` when its variable grows by
`1` takes values differing by an integer only at points differing by an integer. -/
theorem exists_int_eq_add_of_shift {S : ℝ → ℝ} (hinj : Function.Injective S) {m : ℤ}
    (hm : |m| = 1) (hS : ∀ x, S (x + 1) = S x + m) {x y : ℝ} {k : ℤ} (h : S y = S x + k) :
    y = x + (m * k : ℤ) := by
  have hmm : (m : ℝ) * m = 1 := by
    have h1 : m * m = 1 := by rw [← abs_mul_abs_self, hm, mul_one]
    exact_mod_cast h1
  refine hinj ?_
  rw [Skein.Fibred.apply_add_intCast_of_apply_add_one hS, h]
  push_cast
  rw [mul_comm (m : ℝ) k, mul_assoc, hmm, mul_one]

/-- The band `c` with its first variable reparametrised by `S` and its second scaled by `e`. -/
def reparamBand (c : ℝ × ℝ → M) (S : ℝ → ℝ) (e : ℝ) (p : ℝ × ℝ) : M :=
  c (S p.1, e * p.2)

omit [IsManifold I ∞ M] in
/-- The reparametrised band satisfies the hypotheses on a band of
`Skein.CoreTube.exists_preservesAt_axis` and `Skein.CoreTube.exists_pos_forall_preservesAt_box`:
it is smooth, of period `1` in the first variable, its differential is injective along the core,
two points of its core coincide only if their parameters differ by an integer, and the core
lies in the interior. -/
theorem isBand_reparamBand {c : ℝ × ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ c)
    (hper : ∀ s t, c (s + 1, t) = c (s, t))
    (hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (s, 0)))
    (hcore : ∀ s s', c (s, 0) = c (s', 0) → ∃ k : ℤ, s' = s + k)
    (hint : ∀ s, I.IsInteriorPoint (c (s, 0))) {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (hS' : ∀ x, deriv S x ≠ 0) (hshift : ∃ m : ℤ, |m| = 1 ∧ ∀ x, S (x + 1) = S x + m) {e : ℝ}
    (he : e ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (reparamBand c S e) ∧
      (∀ s t, reparamBand c S e (s + 1, t) = reparamBand c S e (s, t)) ∧
      (∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (reparamBand c S e) (s, 0))) ∧
      (∀ s s', reparamBand c S e (s, 0) = reparamBand c S e (s', 0) → ∃ k : ℤ, s' = s + k) ∧
      ∀ s, I.IsInteriorPoint (reparamBand c S e (s, 0)) := by
  obtain ⟨m, hm, hSm⟩ := hshift
  have hSinj : Function.Injective S :=
    Skein.Fibred.injective_of_deriv_ne_zero (fun s => hS.differentiable (by simp) s) hS'
  set g : ℝ × ℝ → ℝ × ℝ := fun p => (S p.1, e * p.2) with hg
  have hgs : ContDiff ℝ ∞ g := (hS.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hcg : reparamBand c S e = c ∘ g := rfl
  refine ⟨hcg ▸ hc.comp hgs.contMDiff, fun s t => ?_, fun s => ?_, fun s s' h => ?_, fun s => ?_⟩
  · show c (S (s + 1), e * t) = c (S s, e * t)
    rw [hSm]
    exact apply_add_int_of_periodic hper m (S s) (e * t)
  · have hgd : HasFDerivAt g ((deriv S s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
      (((hS.differentiable (by simp) s).hasDerivAt.comp_hasFDerivAt (s, (0 : ℝ))
        hasFDerivAt_fst).prodMk (hasFDerivAt_snd.const_mul e))
    have hgm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g (s, 0) :=
      hgd.differentiableAt.mdifferentiableAt
    have hcm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I c (g (s, 0)) := hc.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (s, (0 : ℝ)) hcm hgm
    rw [mfderiv_eq_fderiv, hgd.fderiv] at hcomp
    rw [hcg, hcomp]
    have hg0 : g (s, 0) = (S s, 0) := by simp [hg]
    rw [hg0]
    refine (hinj (S s)).comp fun v w hvw => ?_
    have h1 : deriv S s * v.1 = deriv S s * w.1 := congrArg Prod.fst hvw
    have h2 : e * v.2 = e * w.2 := congrArg Prod.snd hvw
    exact Prod.ext (mul_left_cancel₀ (hS' s) h1) (mul_left_cancel₀ he h2)
  · have h' : c (S s, 0) = c (S s', 0) := by
      have := h
      simp only [reparamBand, mul_zero] at this
      exact this
    obtain ⟨k, hk⟩ := hcore _ _ h'
    exact ⟨m * k, exists_int_eq_add_of_shift hSinj hm hSm hk⟩
  · show I.IsInteriorPoint (c (S s, e * 0))
    rw [mul_zero]
    exact hint (S s)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A map of period `1` in its first variable which carries a strip `t ↦ t₀ + c₀ t`, `|t| ≤ 3`, of
its core injectively into a ball has `6 |c₀| < 1`: two parameters of the strip one period apart
would be sent to one point. -/
theorem six_mul_abs_lt_one_of_strip {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : InjOn φ standardBall) {c : ℝ × ℝ → M} (hper : ∀ s t, c (s + 1, t) = c (s, t))
    {t₀ c₀ e : ℝ} {h : ℝ → ℝ} (hh1 : ∀ t, |h t| ≤ 1)
    (hstrip : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c (t₀ + c₀ * t, e * s) = φ !₂[t, s / 4, h t]) :
    6 * |c₀| < 1 := by
  by_contra hlt
  rw [not_lt] at hlt
  have hc₀ : c₀ ≠ 0 := by
    rintro rfl
    norm_num at hlt
  have habs : 0 < |c₀| := abs_pos.2 hc₀
  have hinv : |c₀|⁻¹ ≤ 6 := by
    rw [inv_le_comm₀ habs (by norm_num)]
    linarith
  have hmem : ∀ t : ℝ, |t| ≤ 3 → (!₂[t, (0 : ℝ) / 4, h t] : EuclideanSpace ℝ (Fin 3)) ∈
      standardBall := by
    intro t ht k
    fin_cases k
    · simpa using ht
    · simp
    · simpa using (hh1 t).trans (by norm_num)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have h1 := hstrip (-3) (by constructor <;> norm_num) 0 h0
  have h2 := hstrip (-3 + |c₀|⁻¹)
    ⟨by linarith [inv_pos.2 habs], by linarith⟩ 0 h0
  have hsame : c (t₀ + c₀ * (-3 + |c₀|⁻¹), e * 0) = c (t₀ + c₀ * -3, e * 0) := by
    rcases abs_cases c₀ with ⟨hc, -⟩ | ⟨hc, -⟩
    · have : t₀ + c₀ * (-3 + |c₀|⁻¹) = t₀ + c₀ * -3 + 1 := by
        rw [hc]
        field_simp
        ring
      rw [this, hper]
    · have : t₀ + c₀ * -3 = t₀ + c₀ * (-3 + |c₀|⁻¹) + 1 := by
        rw [hc]
        field_simp
        ring
      rw [this, hper]
  have hpt := hφ (hmem _ (abs_le.2 ⟨by linarith [inv_pos.2 habs], by linarith⟩))
    (hmem (-3) (by norm_num)) (h2.symm.trans (hsame.trans h1))
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hpt
  simp only [Matrix.cons_val_zero] at hcoord
  linarith [inv_pos.2 habs]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **The core off the windows misses the inner cube.**  Let the band `c` pass the ball `φ`
along the strip `(t, s) ↦ (t, s / 4, h t)` and let its core meet the ball only there.  If the
reparametrisation `S` is the affine function `x ↦ t₀ + c₀ (8 (x - 1/2))` on the window
`|x - 1/2| ≤ 1/3`, then a point `c (S x, 0)` of the core in the image of the inner cube has
`|x - 1/2 - k| ≤ 5/16` for an integer `k`. -/
theorem exists_int_abs_le_of_mem_innerCube {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : InjOn φ standardBall) {c : ℝ × ℝ → M} (hper : ∀ s t, c (s + 1, t) = c (s, t))
    {t₀ c₀ e : ℝ} (hc₀ : c₀ ≠ 0) {h : ℝ → ℝ} (hh1 : ∀ t, |h t| ≤ 1)
    (hstrip : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c (t₀ + c₀ * t, e * s) = φ !₂[t, s / 4, h t])
    (hout : ∀ s, c (s, 0) ∈ φ '' standardBall → ∃ k : ℤ, |s - t₀ - k| ≤ 3 * |c₀|)
    {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hS' : ∀ x, deriv S x ≠ 0)
    (hshift : ∃ m : ℤ, |m| = 1 ∧ ∀ x, S (x + 1) = S x + m)
    (haff : ∀ x, |x - 1 / 2| ≤ 1 / 3 → S x = t₀ + c₀ * (8 * (x - 1 / 2))) {x : ℝ}
    (hx : c (S x, 0) ∈ φ '' innerCube) : ∃ k : ℤ, |x - 1 / 2 - k| ≤ 5 / 16 := by
  obtain ⟨m, hm, hSm⟩ := hshift
  have hSinj : Function.Injective S :=
    Skein.Fibred.injective_of_deriv_ne_zero (fun s => hS.differentiable (by simp) s) hS'
  have hsub : innerCube ⊆ standardBall := fun p hp k => (hp k).trans (by norm_num)
  obtain ⟨P, hP, hPx⟩ := hx
  -- the parameter of the point on the strip
  obtain ⟨k, hk⟩ := hout (S x) ⟨P, hsub hP, hPx⟩
  have habs : 0 < |c₀| := abs_pos.2 hc₀
  set t : ℝ := (S x - t₀ - k) / c₀ with ht
  have hct : c₀ * t = S x - t₀ - k := by
    rw [ht]
    field_simp
  have ht3 : |t| ≤ 3 := by
    rw [ht, abs_div, div_le_iff₀ habs]
    exact hk
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht3
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hval : c (S x, 0) = φ !₂[t, (0 : ℝ) / 4, h t] := by
    rw [← hstrip t ⟨ht1, ht2⟩ 0 h0, mul_zero, ← apply_add_int_of_periodic hper k (t₀ + c₀ * t) 0,
      hct]
    congr 2
    ring
  have hmem : (!₂[t, (0 : ℝ) / 4, h t] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro i
    fin_cases i
    · simpa using ht3
    · simp
    · simpa using (hh1 t).trans (by norm_num)
  have hPt : P = !₂[t, (0 : ℝ) / 4, h t] := hφ (hsub hP) hmem (hPx.trans hval)
  have ht52 : |t| ≤ 5 / 2 := by
    have h1 := hP 0
    rw [hPt] at h1
    simpa using h1
  obtain ⟨ht3', ht4'⟩ := abs_le.1 ht52
  -- the point of the window with the same value of `S` up to an integer
  have hx₁ : |1 / 2 + t / 8 - 1 / 2| ≤ 1 / 3 := by
    rw [abs_le]
    constructor <;> linarith
  have hS₁ : S x = S (1 / 2 + t / 8) + k := by
    rw [haff _ hx₁]
    have : c₀ * (8 * (1 / 2 + t / 8 - 1 / 2)) = c₀ * t := by ring
    rw [this, hct]
    ring
  have hxk := exists_int_eq_add_of_shift hSinj hm hSm hS₁
  refine ⟨m * k, ?_⟩
  rw [hxk, abs_le]
  constructor <;> linarith

end Skein.KCF
