/-
The family of feet which flattens a curve near a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FootFamily
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnPair

/-!
# Flattening

Coordinates of a position and a height near a level give, as the height is scaled to zero, a family
of foot curves on any level of a slab with a flow that keeps the knot.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.flattenFoot`

## Main results

* `Manifold3.SeifertIsotopy.Thin.isFootFamily_flatten`
* `Manifold3.SeifertIsotopy.Thin.flattenFoot_zero`, `Manifold3.SeifertIsotopy.Thin.flattenFoot_one`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The foot on the level `T` of the point of position `z` in the layer `φ`, with the height above
`t` scaled by `1 - r`. -/
def flattenFoot {M : Type} (h : M → ℝ) (Θ : ℝ → M → M) (T t : ℝ) (G : ℝ × ℝ → M) (r z φ : ℝ) :
    M :=
  levelProj h Θ T (G (z, (1 - Real.smoothTransition r) * (φ + T - t)))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {T t c d ε z₀ : ℝ} {G : ℝ × ℝ → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- At the end the foot is that of the curve in the level. -/
theorem flattenFoot_one (z φ : ℝ) :
    flattenFoot h Θ T t G 1 z φ = levelProj h Θ T (G (z, 0)) := by
  simp [flattenFoot, Real.smoothTransition.one_of_one_le le_rfl]

/-- At the beginning the point is carried back to itself. -/
theorem flattenFoot_zero (hΘ : IsKnotFlow h γ Θ c d) {z σ : ℝ} (hσ : h (G (z, σ)) = t + σ) :
    Θ (t + σ - T) (flattenFoot h Θ T t G 0 z (t + σ - T)) = G (z, σ) := by
  simp only [flattenFoot, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, one_mul,
    sub_add_cancel, add_sub_cancel_left, levelProj, hσ]
  rw [← hΘ.map_add, sub_add_sub_cancel, sub_self, hΘ.map_zero]

/-- **Scaled coordinates near a level give a family of feet.** -/
theorem isFootFamily_flatten (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hΘ : IsKnotFlow h γ Θ c d)
    (hT : T ∈ Icc c d) (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G (univ ×ˢ Ioo (-ε) ε))
    (hlev : ∀ z ∈ Icc (-1 : ℝ) 1, ∀ σ ∈ Ioo (-ε) ε, h (G (z, σ)) = t + σ)
    (hends : ∀ σ ∈ Ioo (-ε) ε, t + σ ∈ Icc c d → G (-1, σ) ∈ range γ ∧ G (1, σ) ∈ range γ)
    (hoff : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ σ ∈ Ioo (-ε) ε, t + σ ∈ Icc c d → G (z, σ) ∉ range γ)
    (hsides : ∀ z ∈ Icc (-1 : ℝ) z₀, ∀ z' ∈ Icc z₀ 1, ∀ σ ∈ Ioo (-ε) ε,
      G (z, σ) = G (z', σ) → z = z')
    (hz₀ : z₀ ∈ Ioo (-1 : ℝ) 1)
    (hmid : ∀ σ ∈ Ioo (-ε) ε, curveVelocity (fun z => G (z, σ)) z₀ ≠ 0) {S : Set ℝ} (hS : IsOpen S)
    (hSε : ∀ σ ∈ S, ∀ r ∈ Icc (0 : ℝ) 1, r * σ ∈ Ioo (-ε) ε ∧ t + r * σ ∈ Icc c d) :
    IsFootFamily h γ T {φ | φ + T - t ∈ S} (flattenFoot h Θ T t G) z₀ := by
  have hr : ∀ r : ℝ, 1 - Real.smoothTransition r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by linarith [Real.smoothTransition.le_one r], by linarith [Real.smoothTransition.nonneg r]⟩
  have hJ : IsOpen {φ : ℝ | φ + T - t ∈ S} :=
    hS.preimage ((continuous_id.add continuous_const).sub continuous_const)
  refine ⟨hJ, ?_, fun r _ z hz φ hφ => ?_, fun r _ φ hφ => ?_, fun r _ z hz φ hφ => ?_,
    fun r _ z hz z' hz' φ hφ he => ?_, fun r _ φ hφ => ?_⟩
  · exact (hΘ.smooth.comp ((contMDiff_const.sub hh).prodMk contMDiff_id)).comp_contMDiffOn
      (hG.comp (f := fun x : ℝ × ℝ × ℝ =>
        (x.2.1, (1 - Real.smoothTransition x.1) * (x.2.2 + T - t)))
        ((contDiff_fst.comp contDiff_snd).prodMk
          ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
            (((contDiff_snd.comp contDiff_snd).add contDiff_const).sub
              contDiff_const))).contMDiff.contMDiffOn
        fun x hx => ⟨mem_univ _, (hSε _ hx.2.2 _ (hr x.1)).1⟩)
  · obtain ⟨h1, h2⟩ := hSε _ hφ _ (hr r)
    exact hΘ.height_levelProj hT (by rwa [hlev z hz _ h1])
  · obtain ⟨h1, h2⟩ := hSε _ hφ _ (hr r)
    exact ⟨(hΘ.levelProj_mem_range_iff hT (by rwa [hlev _ (left_mem_Icc.2 (by norm_num)) _ h1])).2
        (hends _ h1 h2).1,
      (hΘ.levelProj_mem_range_iff hT (by rwa [hlev _ (right_mem_Icc.2 (by norm_num)) _ h1])).2
        (hends _ h1 h2).2⟩
  · obtain ⟨h1, h2⟩ := hSε _ hφ _ (hr r)
    exact fun hm => hoff z hz _ h1 h2 ((hΘ.levelProj_mem_range_iff hT
      (by rwa [hlev z (Ioo_subset_Icc_self hz) _ h1])).1 hm)
  · obtain ⟨h1, -⟩ := hSε _ hφ _ (hr r)
    refine hsides z hz z' hz' _ h1 ?_
    simp only [flattenFoot, levelProj, hlev z ⟨hz.1, hz.2.trans hz₀.2.le⟩ _ h1,
      hlev z' ⟨hz₀.1.le.trans hz'.1, hz'.2⟩ _ h1] at he
    simpa [← hΘ.map_add, hΘ.map_zero] using
      congrArg (Θ (-(T - (t + (1 - Real.smoothTransition r) * (φ + T - t))))) he
  · obtain ⟨h1, -⟩ := hSε _ hφ _ (hr r)
    set σ := (1 - Real.smoothTransition r) * (φ + T - t)
    have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun z => G (z, σ) := fun z =>
      (hG.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, h1⟩)).comp z
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    have hev : (h ∘ fun z => G (z, σ)) =ᶠ[𝓝 z₀] fun _ => t + σ :=
      eventually_of_mem (Icc_mem_nhds hz₀.1 hz₀.2) fun z hz => hlev z hz _ h1
    exact hΘ.curveVelocity_levelProj_ne_zero hh hg (hmid _ h1)
      (by rw [hev.deriv_eq, deriv_const])

end Manifold3.SeifertIsotopy.Thin
