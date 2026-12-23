/-
Floer's equation over the plane.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Lagrangian
import Canon.Lemmas.Symplectic.CrossingModel

/-!
# The plane and its real axis

The plane is a Kähler submanifold of itself with the volume form `dz`, and its real axis is a graded
exact Lagrangian submanifold.  It is not compact, so it has no data for Floer cohomology.

## Main results

* `EmbeddedKahler.Models.isKahlerEmbedding_planeEmb`
* `EmbeddedKahler.Models.isVolumeFormOn_dz`
* `EmbeddedKahler.Models.isGradedLagrangian_axis₀`
-/

noncomputable section

namespace EmbeddedKahler.Models

open Set HeegaardFloer Manifold
open scoped ContDiff InnerProductSpace

/-- The plane is a Kähler submanifold of `ℂ`. -/
theorem isKahlerEmbedding_planeEmb : IsKahlerEmbedding (d := 1) ⇑planeEmb := by
  have hd : ∀ p, mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) planeEmb p = planeEmb := fun p =>
    mfderiv_eq_fderiv.trans planeEmb.fderiv
  refine ⟨⟨Manifold.isImmersion_of_injective_mfderiv (by simp) planeEmb.contMDiff fun p => ?_,
    (Homeomorph.funUnique (Fin 1) ℂ).isEmbedding⟩, ?_, fun p v => ?_⟩
  · rw [hd]
    exact (Homeomorph.funUnique (Fin 1) ℂ).injective
  · exact (Homeomorph.funUnique (Fin 1) ℂ).surjective.range_eq ▸ isClosed_univ
  · simp only [differentialAt, hd]
    rfl

/-- The volume form `dz`. -/
def dz : ℂ → ℂ [⋀^Fin 1]→ₗ[ℂ] ℂ := fun _ =>
  AlternatingMap.ofSubsingleton ℂ ℂ ℂ (0 : Fin 1) LinearMap.id

theorem isVolumeFormOn_dz {Y : Set ℂ} (hY : IsOpen Y) : IsVolumeFormOn Y dz :=
  ⟨((continuous_apply (0 : Fin 1)).comp continuous_snd).continuousOn, fun y hy =>
    ⟨fun _ => 1, fun _ => by simp [tangent, tangentConeAt_of_mem_nhds (hY.mem_nhds hy)],
      one_ne_zero⟩⟩

theorem tangent_axis₀ {y : ℂ} (hy : y ∈ axis₀) : tangent axis₀ y = Submodule.span ℝ {1} := by
  refine le_antisymm (Submodule.span_le.2 fun v hv => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ?_))
  · have h : v.im = 0 := SeidelSmith.apply_eq_zero_of_mem_tangentConeAt
      (Complex.imCLM.hasFDerivAt (x := y)) (fun z hz => (hz.trans (Eq.symm hy) : z.im = y.im)) hv
    exact Submodule.mem_span_singleton.2 ⟨v.re, Complex.ext (by simp) (by simp [h])⟩
  · rw [← add_sub_cancel_left y 1]
    refine mem_tangentConeAt_of_segment_subset ?_
    rintro z ⟨r, s, -, -, -, rfl⟩
    simp [axis₀, show y.im = 0 from hy]

/-- **The real axis**, graded by zero, is a graded exact Lagrangian submanifold. -/
theorem isGradedLagrangian_axis₀ : IsGradedLagrangian univ dz axis₀ fun _ => 0 := by
  refine ⟨subset_univ _, fun x _ => ⟨1, ContinuousLinearMap.pi fun _ => Complex.imCLM,
    by simp [Complex.finrank_real_complex], ContinuousLinearMap.contDiff _, fun w => ?_, univ,
    isOpen_univ, mem_univ x, by ext z; simp [axis₀, funext_iff]⟩, fun y hy v hv w hw => ?_,
    ⟨univ, fun _ => 0, isOpen_univ, subset_univ _, contDiffOn_const, fun y hy v hv => ?_⟩,
    continuousOn_const, fun y hy => ?_⟩
  · rw [ContinuousLinearMap.fderiv]
    exact ⟨w 0 * Complex.I, funext fun i => by simp [Subsingleton.elim i 0]⟩
  · rw [tangent_axis₀ hy, Submodule.mem_span_singleton] at hv hw
    obtain ⟨a, rfl⟩ := hv
    obtain ⟨b, rfl⟩ := hw
    simp [symplecticForm]
  · rw [tangent_axis₀ hy, Submodule.mem_span_singleton] at hv
    obtain ⟨a, rfl⟩ := hv
    simp [liouvilleForm, symplecticForm, show y.im = 0 from hy]
  · rw [tangent_axis₀ hy]
    exact FurtherNotions.KahlerFloer.Lens.hasSquaredPhase_span (η := dz y) (v := 1)
      (z := Circle.exp (2 * Real.pi * 0)) (by simp [dz]) (by simp [dz])

end EmbeddedKahler.Models

end
