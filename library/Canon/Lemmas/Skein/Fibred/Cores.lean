/-
The cores of a family of bands form a core system.
-/
import Canon.Lemmas.Skein.Fibred.Basic

/-!
# The cores of a family of bands

The centre lines `s ↦ b i (s, 0)` of a family of bands are a system of disjoint embedded closed
curves in the interior of the manifold, a core system (`Skein.Fibred.IsCoreSystem`).

## Main statements

* `Skein.Fibred.isCoreSystem_of_isBandFamily`: the cores of a family of bands form a core system.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The cores of a family of bands form a core system. -/
theorem isCoreSystem_of_isBandFamily {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsCoreSystem I fun i s => b i (s, 0) := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hb
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine ⟨fun i => (hsm i).comp hline, fun i s => hper i s 0, fun i s => ?_,
    fun i j s s' h => ?_, fun i s => hint i s 0 (by simp)⟩
  · have hcomp : mfderiv 𝓘(ℝ, ℝ) I (b i ∘ fun s : ℝ => ((s, 0) : ℝ × ℝ)) s =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s) :=
      mfderiv_comp s ((hsm i).mdifferentiable (by simp) _) (hline.mdifferentiable (by simp) s)
    have hd : HasFDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)
    intro x y hxy
    have hxy' : mfderiv 𝓘(ℝ, ℝ) I (b i ∘ fun s : ℝ => ((s, 0) : ℝ × ℝ)) s x =
        mfderiv 𝓘(ℝ, ℝ) I (b i ∘ fun s : ℝ => ((s, 0) : ℝ × ℝ)) s y := hxy
    rw [hcomp, mfderiv_eq_fderiv, hd.fderiv] at hxy'
    have h0 := himm i s 0 (by simp) hxy'
    exact congrArg Prod.fst h0
  · obtain ⟨hij, -, hk⟩ := hinj i j s 0 s' 0 (by simp) (by simp) h
    exact ⟨hij, hk⟩

end Skein.Fibred
