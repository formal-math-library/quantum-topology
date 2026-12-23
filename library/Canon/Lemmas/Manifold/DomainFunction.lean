/-
Smooth functions that cut out the same domain.
-/
import Canon.Lemmas.Manifold.CommonDirection
import Canon.Lemmas.Manifold.CompactCutoff

/-!
# Functions that cut out the same domain

A domain with smooth boundary is given by the inequality `f ≤ 0` for a smooth function `f` with
regular zeros.  The function may be prescribed near a compact set: two such functions of the domain,
one of them on an open set only, are put together with a cut-off function.

## Main results

* `Manifold.rate_mfderiv`: the rate of a function along the velocity of a map.
* `Manifold.exists_contMDiff_eq_nhdsSet`: a function that is prescribed near a compact set.
* `Manifold.exists_domainFunction_eq_nhdsSet`: a function of a domain that is prescribed near a
  compact set.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ}

/-- The rate of a function along the velocity of a map is the derivative of the composite. -/
theorem rate_mfderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : F → M} {p : F}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (n p)) (hn : MDifferentiableAt 𝓘(ℝ, F) I n p) (e : F) :
    rate I f (n p) (mfderiv 𝓘(ℝ, F) I n p e) = fderiv ℝ (f ∘ n) p e := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp p hf hn]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {U K : Set M}

/-- **A function may be prescribed near a compact set**: between the two functions it is a mean. -/
theorem exists_contMDiff_eq_nhdsSet (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hU : IsOpen U)
    (hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ u χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0) ∧
      (∀ x, u x = f x + χ x * (g x - f x)) ∧ ∀ᶠ x in 𝓝ˢ K, u x = g x := by
  obtain ⟨χ, hχ, -, hχU, hχ1, hχI⟩ := exists_contMDiff_eq_one_nhdsSet I hK hU hKU
  have h0 : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hχU h)
  refine ⟨fun x => f x + χ x * (g x - f x), χ, fun x => ?_, hχ, hχI, h0, fun x => rfl,
    hχ1.mono fun x hx => by simp [hx]⟩
  by_cases hx : x ∈ U
  · exact (hf x).add ((hχ x).mul ((hg.contMDiffAt (hU.mem_nhds hx)).sub (hf x)))
  · exact (hf x).congr_of_eventuallyEq ((h0 x hx).mono fun y hy => by simp [hy])

/-- A mean of two positive numbers is positive. -/
private theorem mean_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ∈ Icc (0 : ℝ) 1) :
    0 < a + c * (b - a) := by
  rcases le_total a b with h | h
  · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hc.1 (sub_nonneg.2 h))
  · nlinarith [mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 h)]

variable [I.Boundaryless]

/-- **A function of a domain may be prescribed near a compact set.** -/
theorem exists_domainFunction_eq_nhdsSet (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, f x = 0 → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (hU : IsOpen U)
    (hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g U) (hg0 : ∀ x ∈ U, g x = 0 → mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0)
    (h : ∀ x ∈ U, f x ≤ 0 ↔ g x ≤ 0) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x, u x = 0 → mfderiv I 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      (∀ x, u x ≤ 0 ↔ f x ≤ 0) ∧ ∀ᶠ x in 𝓝ˢ K, u x = g x := by
  obtain ⟨u, χ, hu, hχ, hχI, hχ0, huχ, huK⟩ := exists_contMDiff_eq_nhdsSet hf hU hg hK hKU
  refine ⟨u, hu, fun x hx => ?_, fun x => ?_, huK⟩
  · by_cases hxU : x ∈ U
    · have hfx : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
      have hgx : MDifferentiableAt I 𝓘(ℝ, ℝ) g x :=
        (hg.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
      have hs : ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ g y ≤ 0 := (hU.eventually_mem hxU).mono h
      have h0 : f x * g x ≤ 0 := by
        by_contra! hlt
        rw [huχ] at hx
        rcases mul_pos_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (mean_pos h1 h2 (hχI x)).ne' hx
        · exact (mean_pos (neg_pos.2 h1) (neg_pos.2 h2) (hχI x)).ne' (by linarith)
      obtain ⟨h1, h2⟩ := eq_zero_and_eq_zero_of_sign_eq hfx hgx h0 (hf0 x) (hg0 x hxU) hs
      obtain ⟨v, hv⟩ := increaseTogether_of_sign_eq hfx hgx h0 (hf0 x) (hg0 x hxU) hs
      let A : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
      let B : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) g x
      have hd : HasMFDerivAt I 𝓘(ℝ, ℝ) u x (A + χ x • (B - A) : E →L[ℝ] ℝ) := by
        have h3 := hfx.hasMFDerivAt.add ((hχ.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.mul
          (hgx.hasMFDerivAt.sub hfx.hasMFDerivAt))
        refine (h3.congr_mfderiv ?_).congr_of_eventuallyEq (.of_forall huχ)
        refine ContinuousLinearMap.ext fun w => ?_
        change A w + (χ x * (B w - A w) + (g x - f x) * _) = A w + χ x * (B w - A w)
        rw [h1, h2, sub_zero, zero_mul, add_zero]
      have h3 : 0 < A v := hv f (by simp)
      have h4 : 0 < B v := hv g (by simp)
      rw [hd.mfderiv]
      exact fun h5 => (mean_pos h3 h4 (hχI x)).ne' (DFunLike.congr_fun h5 v)
    · have h1 : u =ᶠ[𝓝 x] f := (hχ0 x hxU).mono fun y hy => by simp [huχ, hy]
      rw [h1.mfderiv_eq]
      exact hf0 x (h1.eq_of_nhds ▸ hx)
  · by_cases hxU : x ∈ U
    · rw [huχ]
      constructor
      · intro h1
        by_contra! h2
        exact h1.not_gt (mean_pos h2 (not_le.1 fun h3 => h2.not_ge ((h x hxU).2 h3)) (hχI x))
      · intro h1
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (hχI x).1 ((h x hxU).1 h1),
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hχI x).2) h1]
    · rw [huχ, (hχ0 x hxU).self_of_nhds, zero_mul, add_zero]

end Manifold
