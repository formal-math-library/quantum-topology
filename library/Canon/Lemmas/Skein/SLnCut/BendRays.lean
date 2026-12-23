import Canon.Lemmas.Skein.SLnCut.VertexRays
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Curves which leave a point along different rays

Curves which start at a point with velocities on different rays meet only there for small times,
and a curve with nonzero velocity is injective for small times.

## Main results

* `Skein.SLnCut.eventually_rays_disjoint`: two curves.
* `Skein.SLnCut.eventually_injective`: one curve.
-/

open scoped Topology ContDiff
open Set Filter

noncomputable section

namespace Skein.SLnCut

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two curves on one side of the time `b` with velocities on different rays at `b` meet near
`(b, b)` only at this pair of times. -/
theorem eventually_rays_disjoint {f g : ℝ → X} {v w : X} {b : ℝ} {s : Set ℝ}
    (hs : s ⊆ Ici b ∨ s ⊆ Iic b) (hf : HasDerivWithinAt f v s b) (hg : HasDerivWithinAt g w s b)
    (hfg : f b = g b) (hw : w ≠ 0) (hrays : ∀ a : ℝ, 0 ≤ a → v ≠ a • w) :
    ∀ᶠ z in (𝓝[s] b) ×ˢ (𝓝[s] b), f z.1 = g z.2 → z.1 = b ∧ z.2 = b := by
  have h := eventually_displaced_rays_disjoint (D := 0) hs hf hg hfg le_rfl fun θ hθ r _ h0 => by
    rw [smul_zero, add_zero, sub_eq_zero] at h0
    rcases eq_or_lt_of_le hθ.1 with h | h
    · rw [← h] at h0
      exact hw (by simpa using h0.symm)
    · refine hrays ((1 - θ) / θ) (div_nonneg (sub_nonneg.2 hθ.2) h.le) ?_
      rw [div_eq_inv_mul, mul_smul, ← h0, inv_smul_smul₀ h.ne']
  filter_upwards [h] with z hz hfz
  exact hz 0 (by simp) (by rwa [smul_zero, add_zero])

/-- A curve on an interval with nonzero velocity at `b` is injective near `b`. -/
theorem eventually_injective {f : ℝ → X} {a c b : ℝ} (hac : a < c)
    (hb : b ∈ Icc a c) (hf : ContDiffOn ℝ ∞ f (Icc a c))
    (hd : derivWithin f (Icc a c) b ≠ 0) :
    ∀ᶠ z in (𝓝[Icc a c] b) ×ˢ (𝓝[Icc a c] b), f z.1 = f z.2 → z.1 = z.2 := by
  obtain ⟨ℓ, hℓ1⟩ := SeparatingDual.exists_eq_one (R := ℝ) hd
  have hℓ : ℓ (derivWithin f (Icc a c) b) ≠ 0 := by rw [hℓ1]; exact one_ne_zero
  have hcont : ContinuousWithinAt (fun t => ℓ (derivWithin f (Icc a c) t)) (Icc a c) b :=
    ℓ.continuous.continuousAt.comp_continuousWithinAt
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hac) (by simp) b hb)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hcont.eventually_ne hℓ))
  have hnear : ∀ᶠ t in 𝓝[Icc a c] b, t ∈ Icc a c ∧ dist t b < δ := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds b hδ)] with t ht htd using ⟨ht, htd⟩
  filter_upwards [hnear.prod_mk hnear] with z hz hfz
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hz
  suffices key : ∀ r r', r < r' → r ∈ Icc a c → r' ∈ Icc a c → dist r b < δ → dist r' b < δ →
      ℓ (f r) = ℓ (f r') → False by
    rcases lt_trichotomy z.1 z.2 with h | h | h
    · exact (key _ _ h h1 h2 h1' h2' (congrArg ℓ hfz)).elim
    · exact h
    · exact (key _ _ h h2 h1 h2' h1' (congrArg ℓ hfz).symm).elim
  intro r r' hlt hr hr' hrd hrd' heq
  have hsub : Icc r r' ⊆ Icc a c := Icc_subset_Icc hr.1 hr'.2
  obtain ⟨t, ht, ht0⟩ := exists_deriv_eq_zero hlt (f := fun t => ℓ (f t))
    ((ℓ.continuous.comp_continuousOn hf.continuousOn).mono hsub) heq
  have htI : t ∈ Ioo a c := ⟨lt_of_le_of_lt hr.1 ht.1, lt_of_lt_of_le ht.2 hr'.2⟩
  have htd : dist t b < δ := by
    rw [Real.dist_eq, abs_lt] at hrd hrd' ⊢
    exact ⟨by linarith [hrd.1, ht.1], by linarith [hrd'.2, ht.2]⟩
  have hdt : HasDerivAt (fun t => ℓ (f t)) (ℓ (derivWithin f (Icc a c) t)) t :=
    HasFDerivAt.comp_hasDerivAt t ℓ.hasFDerivAt (((hf.differentiableOn (by simp)) t
      (Ioo_subset_Icc_self htI)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds htI.1 htI.2))
  exact hball htd (Ioo_subset_Icc_self htI) (hdt.deriv.symm.trans ht0)

end Skein.SLnCut
