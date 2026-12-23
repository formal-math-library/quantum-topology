/-
A Morse function with four values on the product of two spheres.
-/
import Canon.Lemmas.Manifold.PseudoGradientClosed
import Canon.Lemmas.Published5.SphereSquare

/-!
# The product of two spheres with distinct critical values

The dilations of both factors of `S² × S²` have a zero of index zero, two of index two and one of
index four.  They are the flow of a pseudo-gradient of a function that takes the values zero,
thirty, sixty and ninety there, so the two zeros of index two lie on different levels.

## Main results

* `Published5.SphereSquare.steps_pseudoGradient`: the function and the indices.
-/

open Filter Set Manifold Manifold.HandleModels Export.Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.SphereSquare

variable (v₁ v₂ : Sn 2)

/-- A smooth function of the second coordinate is smooth. -/
theorem contMDiff_comp_snd {F : Sn 2 → ℝ} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x : SphereSquare => F x.snd := by
  intro x
  have h1 : ContDiff ℝ ∞ (F ∘ (stereo (-x.snd)).symm) :=
    contMDiff_iff_contDiff.1 (hF.comp (contMDiffOn_univ.1
      ((contMDiffOn_symm_of_mem_maximalAtlas (stereo_mem _)).mono fun y _ => by simp [stereo])))
  have h2 : ContDiff ℝ ∞ fun y : E4 => (F ∘ (stereo (-x.snd)).symm) (coord.symm y).2 :=
    h1.comp (contDiff_snd.comp coord.symm.contDiff)
  refine (h2.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas (chart_mem false _ _)
    (ChartedSpace.mem_chart_source x))).congr_of_eventuallyEq ?_
  filter_upwards [(chart false (-x.fst) (-x.snd)).open_source.mem_nhds
    (ChartedSpace.mem_chart_source x)] with y hy
  simp only [Function.comp_apply, chart_apply, coordOf, cond_false,
    ContinuousLinearEquiv.symm_apply_apply, stereo_left_inv (mem_chart_source.1 hy).2]

/-- Raising the value at the upper pole raises the function more and more along the orbits. -/
theorem monotone_sphereFun_sub {n : ℕ} (v : Sn n) {K K' : ℝ} (hK : K ≤ K') (y : Sn n) :
    Monotone fun t => sphereFun v K' (sphereFlow v t y) - sphereFun v K (sphereFlow v t y) := by
  by_cases hy : y = v
  · subst hy
    simp only [sphereFlow_self]
    exact monotone_const
  have h : ∀ t, sphereFun v K' (sphereFlow v t y) - sphereFun v K (sphereFlow v t y) =
      Real.smoothTransition (Real.exp (2 * t) ^ 2 * ‖stereo v y‖ ^ 2 - 1) * (K' - K) := fun t => by
    obtain ⟨h1, h2⟩ := stereo_sphereFlow v hy t
    rw [sphereFun, sphereFun, if_neg h1, if_neg h1, h2, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, profile, profile]
    ring
  simp only [h]
  intro s t hst
  refine mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone ?_) (sub_nonneg.2 hK)
  gcongr

/-- The function with the values zero, thirty, sixty and ninety at the pairs of poles. -/
def steps (x : SphereSquare) : ℝ := sphereFun v₁ 30 x.fst + sphereFun v₂ 60 x.snd

/-- The dilations are the flow of a pseudo-gradient of this function too, with the same indices. -/
private theorem steps_pseudoGradient_aux :
    IsPseudoGradient 4 (steps v₁ v₂) (field v₁ v₂) ∧ ∀ p, field v₁ v₂ p = 0 →
      morseIndexB (𝓡 4) (steps v₁ v₂) p = morseIndexB (𝓡 4) (height v₁ v₂) p := by
  obtain ⟨hpg, hz, -⟩ := pseudoGradient v₁ v₂
  set g : SphereSquare → ℝ := fun x => sphereFun v₂ 60 x.snd - sphereFun v₂ 30 x.snd
  have hs : steps v₁ v₂ = fun x => height v₁ v₂ x + g x := funext fun x => by
    simp only [steps, height, g]
    ring
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g :=
    (contMDiff_comp_snd (contMDiff_sphereFun v₂ 60)).sub
      (contMDiff_comp_snd (contMDiff_sphereFun v₂ 30))
  rw [hs]
  refine hpg.add hg (fun p hp => ?_) fun x => ?_
  · have hp2 : p.snd = v₂ ∨ p.snd = -v₂ := ((Set.ext_iff.1 hz p).1 hp).2
    filter_upwards [(continuous_snd.tendsto p).eventually (sphereFun_eventuallyEq v₂ 60 hp2),
      (continuous_snd.tendsto p).eventually (sphereFun_eventuallyEq v₂ 30 hp2)] with x h1 h2
    simp only [g, h1, h2]
    ring
  · have h1 := hasDerivAt_comp_integralCurve (isMIntegralCurve_flow v₁ v₂ x) 0 (f := g)
      (hg.mdifferentiableAt (by simp))
    rw [flow_zero] at h1
    exact le_of_le_of_eq (monotone_sphereFun_sub v₂ (by norm_num) x.snd).deriv_nonneg h1.deriv

/-- The pairs of poles in the order of the values of the function. -/
def corner : Fin 4 → SphereSquare := ![mk (-v₁) (-v₂), mk v₁ (-v₂), mk (-v₁) v₂, mk v₁ v₂]

/-- The dilations are the flow of a pseudo-gradient of the function.  Its zeros are the pairs of
poles, with the indices zero, two, two and four and the values zero, thirty, sixty and ninety. -/
theorem steps_pseudoGradient :
    IsPseudoGradient 4 (steps v₁ v₂) (field v₁ v₂) ∧
      (∀ p, field v₁ v₂ p = 0 ↔ ∃ i, corner v₁ v₂ i = p) ∧
      ∀ i, morseIndexB (𝓡 4) (steps v₁ v₂) (corner v₁ v₂ i) = ![0, 2, 2, 4] i ∧
        steps v₁ v₂ (corner v₁ v₂ i) = 30 * i := by
  obtain ⟨-, hz, h0, h2, h2', h4⟩ := pseudoGradient v₁ v₂
  obtain ⟨hpg, hi⟩ := steps_pseudoGradient_aux v₁ v₂
  have hc : ∀ i, corner v₁ v₂ i ∈ poles v₁ v₂ := fun i => by
    fin_cases i
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
  refine ⟨hpg, fun p => ⟨fun hp => ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨hp1, hp2⟩ := (Set.ext_iff.1 hz p).1 hp
    rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2
    all_goals obtain rfl := SphereSquare.ext (y := mk _ _) hp1 hp2
    exacts [⟨3, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]
  · rintro ⟨i, rfl⟩
    exact (Set.ext_iff.1 hz _).2 (hc i)
  · rw [hi _ ((Set.ext_iff.1 hz _).2 (hc i))]
    fin_cases i
    exacts [h0, h2, h2', h4]
  · fin_cases i <;> simp [corner, steps] <;> norm_num

end Published5.SphereSquare
