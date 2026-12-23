/-
The isotopy that pushes the axis of a finger box to the graph of the profile.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Sutured.NotTaut.FingerProfile

/-!
# The push in a rectangle

A family of diffeomorphisms of the plane with compact support in the rectangle of a finger ends
with one that carries each point `(0, y)` of the axis to the point `(g y, y)` of the graph of the
profile.

## Main results

* `Sutured.exists_fingerShear`: the family.
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Sutured

/-- **The push.** -/
theorem exists_fingerShear :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily fingerBox Θ ∧
      ∀ z : ℂ, z.re = 0 → Θ 1 z = ⟨fingerProfile z.im, z.im⟩ := by
  set f : ℝ → ℂ → ℂ := fun s z => z + ((s * fingerProfile z.im : ℝ) : ℂ) with hf
  have hfre : ∀ s z, (f s z).re = z.re + s * fingerProfile z.im := fun s z => by simp [hf]
  have hfim : ∀ s z, (f s z).im = z.im := fun s z => by simp [hf]
  have hcont : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
    (contDiff_fst.mul (contDiff_fingerProfile.comp (Complex.imCLM.contDiff.comp contDiff_snd))))
  set K : Set ℂ := ({0} : Set ℝ) ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2) with hK
  have hbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, f s z ∈ fingerBox := fun s hs z hz => by
    refine ⟨show (f s z).re ∈ Ioo (-8 : ℝ) 8 from ?_, show (f s z).im ∈ Ioo (-1 : ℝ) 1 from ?_⟩
    · have h0 : z.re = 0 := hz.1
      rw [hfre, h0, zero_add]
      have h1 := mul_nonneg hs.1 (fingerProfile_nonneg z.im)
      have h2 : s * fingerProfile z.im ≤ 1 * (3 / 2) :=
        mul_le_mul hs.2 (fingerProfile_le _) (fingerProfile_nonneg _) zero_le_one
      constructor <;> linarith
    · rw [hfim]
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨Θ, τ, hΘ, -, -, hfix, -, -, hτ1, -, hev⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := K) (W := univ) (V := ∅)
      (O := fingerBox) (A₀ := {z : ℂ | 1 / 2 ≤ |z.im|}) (f := f)
      (isCompact_singleton.reProdIm isCompact_Icc) isOpen_univ (subset_univ _) hcont.contDiffOn
      (fun z _ => by simp [hf]) isOpen_fingerBox isOpen_empty (fun s z hz => hz.1.elim)
      (fun s _ z _ w _ h => by
        have hi : z.im = w.im := by simpa [hfim] using congrArg Complex.im h
        have hr := congrArg Complex.re h
        rw [hfre, hfre, hi] at hr
        exact Complex.ext (by linarith) hi)
      (fun s _ z _ => by
        have hd : HasFDerivAt (f s) (ContinuousLinearMap.id ℝ ℂ + Complex.ofRealCLM.comp
            (s • (fderiv ℝ fingerProfile z.im).comp Complex.imCLM)) z :=
          (hasFDerivAt_id z).add (Complex.ofRealCLM.hasFDerivAt.comp z
            ((((contDiff_fingerProfile.differentiable (by simp)) z.im).hasFDerivAt.comp z
              Complex.imCLM.hasFDerivAt).const_mul s))
        rw [hd.fderiv]
        set L := ContinuousLinearMap.id ℝ ℂ + Complex.ofRealCLM.comp
          (s • (fderiv ℝ fingerProfile z.im).comp Complex.imCLM)
        have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
          have him : v.im = 0 := by simpa [L] using congrArg Complex.im hv
          have hre := congrArg Complex.re hv
          simp [L, him] at hre
          exact Complex.ext hre him
        exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩)
      (fun s hs z hz => Or.inl (hbox s hs z hz)) (isClosed_le continuous_const Complex.continuous_im.abs)
      (fun s _ z hz => by simp [hf, fingerProfile_of_le hz.1])
      (fun s _ z _ h => by simpa [mem_ofPred_eq, hfim] using h)
  refine ⟨Θ, hΘ, fun z hz => ?_⟩
  by_cases h : 1 / 2 ≤ |z.im|
  · rw [hfix 1 z h, fingerProfile_of_le h]
    exact Complex.ext hz rfl
  · have hzK : z ∈ K := ⟨hz, abs_le.1 (not_le.1 h).le⟩
    rw [(eventually_nhdsSet_iff_forall.1 hev z hzK).self_of_nhds 1, hτ1]
    exact Complex.ext (by rw [hfre, hz]; ring) (hfim 1 z)

end Sutured

end
