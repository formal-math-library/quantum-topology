/-
Bands of a system reflected in their middle lines.
-/
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.Relative.Narrow
import Canon.Skein.BoundaryTangle

/-!
# Reflecting the bands of a system

Reflecting some annuli and some rectangles of a system of bands in their middle lines gives a
system of bands again.

## Main results

* `Skein.IsBandSystem.comp_sign`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- Reflecting some bands of a system in their middle lines gives a system of bands. -/
theorem IsBandSystem.comp_sign (h : IsBandSystem I b a) {f : Fin n → ℝ} {g : Fin m → ℝ}
    (hf : ∀ i, |f i| = 1) (hg : ∀ j, |g j| = 1) :
    IsBandSystem I (fun i q => b i (q.1, f i * q.2)) (fun j q => a j (q.1, g j * q.2)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hg0 : ∀ j, g j ≠ 0 := fun j h0 => by
    have := hg j
    rw [h0, abs_zero] at this
    exact zero_ne_one this
  have hmaps : ∀ j, MapsTo (fun q : ℝ × ℝ => ((q.1, g j * q.2) : ℝ × ℝ)) bandRect bandRect :=
    fun j q hq => ⟨hq.1, by
      rw [mem_Icc, ← abs_le, abs_mul, hg j, one_mul]
      exact abs_le.2 hq.2⟩
  have hd : ∀ j (q : ℝ × ℝ), HasFDerivAt (fun q : ℝ × ℝ => ((q.1, g j * q.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (g j • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    fun j q => hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (g j))
  have hrect : UniqueDiffOn ℝ bandRect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  refine ⟨h1.comp_sign fun i => eq_or_eq_neg_of_abs_eq (hf i), fun j => ?_, fun j p hp => ?_,
    fun j j' p hp p' hp' heq => ?_, fun j p hp => h5 j _ (hmaps j hp), ?_⟩
  · exact (h2 j).comp (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn (hmaps j)
  · refine injective_mfderivWithin_comp (h2 j) hrect (hmaps j) hp (hd j p).differentiableAt ?_
      (h3 j _ (hmaps j hp))
    rw [(hd j p).fderiv]
    intro v v' hv
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hv
    have e2' : g j * v.2 = g j * v'.2 := e2
    exact Prod.ext e1 (mul_left_cancel₀ (hg0 j) e2')
  · obtain ⟨rfl, hpp⟩ := h4 j j' _ (hmaps j hp) _ (hmaps j' hp') heq
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hpp
    have e2' : g j * p.2 = g j * p'.2 := e2
    exact ⟨rfl, Prod.ext e1 (mul_left_cancel₀ (hg0 j) e2')⟩
  · refine h6.mono ?_ ?_
    · rintro _ ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, f i * t, by rwa [abs_mul, hf i, one_mul], rfl⟩
    · intro x hx
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨j, _, hmaps j hp, rfl⟩

end Skein
