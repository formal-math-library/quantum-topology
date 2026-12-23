/-
Connected oriented one-manifolds that are not compact are lines.
-/
import Canon.Lemmas.Manifold.OneManifold.Line
import Canon.Lemmas.Manifold.ProperFunction

/-!
# One-manifolds that are not compact are lines

A connected oriented manifold of dimension one without boundary that is not compact is the image of
a line, an integral curve of a positive field.  The field is made complete by keeping down the speed
of a proper function along it, and its integral curves are not closed because they are onto.

## Main results

* `Manifold.exists_line_of_noncompact`
-/

open Set Function Module
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [ConnectedSpace M] [SigmaCompactSpace M] [NoncompactSpace M]

/-- **A connected oriented manifold of dimension one that is not compact is a line.** -/
theorem exists_line_of_noncompact (hE : finrank ℝ E = 1) (o : Orientation 𝓘(ℝ, E) M) :
    ∃ σ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ σ ∧ Bijective σ ∧
      ∀ t, Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ t) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨v, hv, hv0⟩ := o.exists_contMDiff_positive_vectorField hE
  replace hv0 : ∀ x, v x ≠ 0 := fun x => by
    obtain ⟨b, hb, -⟩ := hv0 x
    exact hb ▸ b.ne_zero 0
  obtain ⟨s, hs, hK⟩ := exists_contMDiff_isCompact_preimage_Iic 𝓘(ℝ, E) M
  -- the field is slowed down
  let g : M → ℝ := fun x => mvfderiv 𝓘(ℝ, E) s x (v x)
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g := fun x => contMDiffAt_mfderiv_apply (hs x) (hv x)
  have hq0 : ∀ x, 0 < 1 + g x ^ 2 := fun x => by positivity
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun x => (1 + g x ^ 2)⁻¹ := fun x =>
    ContMDiffAt.comp (g := fun y : ℝ => (1 + y ^ 2)⁻¹) x
      ((contDiffAt_const.add (contDiffAt_id.pow 2)).inv (hq0 x).ne').contMDiffAt (hg x)
  let w : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x => (1 + g x ^ 2)⁻¹ • v x
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) M)) := hq.smul_section hv
  have hw0 : ∀ x, w x ≠ 0 := fun x => smul_ne_zero (inv_pos.2 (hq0 x)).ne' (hv0 x)
  have hc := exists_isMIntegralCurve_of_abs_mfderiv_le hw hs (fun r => (hK r).of_isClosed_subset
    (isClosed_le hs.continuous.abs continuous_const) fun x hx => (le_abs_self (s x)).trans hx)
    fun x => by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (hq0 x)), inv_mul_le_one₀ (hq0 x)]
      show |g x| ≤ _
      nlinarith [sq_abs (g x), sq_nonneg (|g x| - 1)]
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨γ, -, hγ⟩ := hc x
  have hw1 := hw.of_le (m := 1) (by simp)
  have hsurj := surjective_of_forall_exists_isMIntegralCurve hE hγ hw1 hw0 hc
  refine ⟨γ, contMDiff_of_isMIntegralCurve (n := ⊤) hγ hw, ⟨?_, hsurj⟩, fun t =>
    bijective_of_apply_one_ne_zero hE (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) fun h0 =>
      hw0 (γ t) ((mfderiv_apply_one_of_isMIntegralCurve hγ t).symm.trans h0)⟩
  by_contra hni
  obtain ⟨T, hT, hper⟩ := exists_pos_forall_eq_iff_of_isMIntegralCurve hγ hw1 (hw0 _) hni
  have hp : Periodic γ T := fun t => (hper _ _).2 ⟨1, by simp⟩
  refine NoncompactSpace.noncompact_univ (X := M) (hsurj.range_eq ▸ ?_)
  rw [← hp.image_Icc hT 0]
  exact isCompact_Icc.image hγ.continuous

end Manifold
