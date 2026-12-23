/-
A low and a high stretch with a path of feet homotopic to a simple path.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgeDescent
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SmoothPath

/-!
# Bridges with a simple path of feet

A low and a high turn follow one another, and the path of their two foot curves deforms in the
level, off the knot save the middle crossing, to a simple path. The simple path is smoothed with
the germs of the arcs, so the stretches are cancelled and the knot is thinner.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_pairWidth_lt_of_simple_foot`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {t₀ t₁ T c d : ℝ}

/-- **Two bridges with a simple path of feet.** The knot falls through the slab on `[A₀, A₁]` and
`[B₂, B₃]`, rises on `[B₁, A₂]`, and makes a turn pair along `W` and `W'`. The path of these two
curves deforms with fixed ends in the level, off the knot save the middle crossing, to a simple
path off the knot. -/
theorem exists_pairWidth_lt_of_simple_foot
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘ : IsKnotFlow h γ Θ c d) (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hext : HasFiniteExtrema (h ∘ γ)) (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0)
    {A₀ A₁ B₁ A₂ B₂ B₃ : ℝ} {W W' : ℝ → M}
    (hP : IsTurnPair h γ Θ t₀ t₁ T A₁ B₁ A₂ B₂ W W')
    (hc : c ≤ t₀) (ht : t₀ < t₁) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hA : A₀ < A₁) (hBA : B₁ < A₂) (hB : B₂ < B₃) (hwin : B₃ ≤ A₀ + 1)
    (hfall : ∀ u ∈ Icc A₀ A₁, deriv (h ∘ γ) u < 0) (hA₀ : h (γ A₀) = t₁)
    (hrise : ∀ u ∈ Icc B₁ A₂, 0 < deriv (h ∘ γ) u)
    (hfall' : ∀ u ∈ Icc B₂ B₃, deriv (h ∘ γ) u < 0) (hB₃ : h (γ B₃) = t₀)
    {G : ℝ × ℝ → M} (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc (-1) 3))
    (hGt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3, h (G p) = T)
    (hGl : ∀ r ∈ Icc (-1 : ℝ) 1, G (0, r) = W r)
    (hGr : ∀ r ∈ Icc (-1 : ℝ) 1, G (0, 2 + r) = W' r)
    (hGend : ∀ s ∈ Icc (0 : ℝ) 1, G (s, -1) = G (0, -1) ∧ G (s, 3) = G (0, 3))
    (hGoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 3,
      G (s, r) ∈ range γ → G (s, r) = levelProj h Θ T (γ B₁))
    (hGinj : InjOn (fun r => G (1, r)) (Icc (-1) 3))
    (hGoff1 : ∀ r ∈ Ioo (-1 : ℝ) 3, G (1, r) ∉ range γ) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      HasFiniteExtrema (h ∘ f ∘ γ) ∧ pairWidth (h ∘ f ∘ γ) < pairWidth (h ∘ γ) ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ s)) ≠ 0 := by
  obtain ⟨-, hAB₁, hAB₂, ⟨hA₁t, hB₁t⟩, ⟨hA₂t, hB₂t⟩, -, -, hWs, hW's, hWt, hW't, hwl, -, -, hwr,
    hWv, hW'v⟩ := id hP
  have hTI : T ∈ Icc c d := ⟨by linarith, by linarith⟩
  have ht₀I : t₀ ∈ Icc c d := ⟨hc, by linarith⟩
  have ht₁I : t₁ ∈ Icc c d := ⟨by linarith, hd⟩
  have hgh : Continuous (h ∘ γ) := hh.continuous.comp hγ.continuous
  have hmid : levelProj h Θ T (γ B₁) = levelProj h Θ T (γ A₂) := by
    refine hΘ.levelProj_eq_of_mem hh.continuous hγ.continuous (hfin T hTI) hTI
      (fun u hu => ?_) (left_mem_Icc.2 hBA.le) (right_mem_Icc.2 hBA.le)
    have hm := (strictMonoOn_of_deriv_pos (convex_Icc B₁ A₂) hgh.continuousOn
      fun r hr => hrise r (interior_subset hr)).monotoneOn
    have h1 := hm (left_mem_Icc.2 hBA.le) hu hu.1
    have h2 := hm hu (right_mem_Icc.2 hBA.le) hu.2
    simp only [comp_apply, hB₁t, hA₂t] at h1 h2
    exact ⟨hc.trans h1, h2.trans hd⟩
  have hne : ∀ {u v : ℝ}, h (γ u) = h (γ v) → u < v → v < u + 1 →
      levelProj h Θ T (γ u) ≠ levelProj h Θ T (γ v) := fun {u v} hhe huv hv hf => by
    obtain ⟨k, hk⟩ := hγi v u (hΘ.eq_of_levelProj_eq hhe.symm hf.symm)
    exact huv.ne' (eq_of_eq_add_int hk (by linarith) (by linarith))
  have hδ := hΘ.isBandFlow (t := T) (δ := (t₁ - t₀) / 2) (by linarith) (by linarith) (by linarith)
  have hlev : ∀ y, h y = T → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0 := fun y hy =>
    hδ.mfderiv_ne_zero hh hΘ.smooth (by rw [hy, sub_self, abs_zero]; linarith)
  have hK : IsClosed (range γ) := by
    have : range γ = γ '' Icc 0 (0 + 1) := (hper.image_Icc one_pos 0).symm
    rw [this]
    exact (isCompact_Icc.image hγ.continuous).isClosed
  have hl1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have hr1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  obtain ⟨D, ζ, H, hζ, hD, hDt, hDv, hDinj, hDoff, hDl, hDr, hH, hHt, hHl, hHr, hH1, hHend,
    hHoff⟩ := exists_smooth_path_of_homotopy hh hlev hΘ.smooth hδ hK (hfin T hTI) hWs hW's hWt
      hW't hWv hW'v (p₁ := levelProj h Θ T (γ B₁))
      (hwl ▸ (hΘ.levelProj_mem_range_iff hTI (by rwa [hA₁t])).2 (mem_range_self A₁))
      (hwl ▸ hne (hA₁t.trans hB₁t.symm) hAB₁ (by linarith))
      (hwr ▸ (hΘ.levelProj_mem_range_iff hTI (by rwa [hB₂t])).2 (mem_range_self B₂))
      (hwr ▸ hmid ▸ (hne (hA₂t.trans hB₂t.symm) hAB₂ (by linarith)).symm)
      hG hGt hGl hGr (fun s hs => by
        obtain ⟨h1, h2⟩ := hGend s hs
        have := hGr 1 hr1
        norm_num at this
        exact ⟨h1.trans (hGl _ hl1), h2.trans this⟩) hGoff hGinj hGoff1
  exact exists_pairWidth_lt_of_bridge_homotopy hγ hper hγi hγ' hh hΘ hfin hext hreg hP hc ht hd hT hA hBA
    hB hwin hfall hA₀ hrise hfall' hB₃ hζ hD hDt hDv hDinj hDoff hDl hDr
    hH hHt hHl hHr hH1 hHend hHoff

end Manifold3.SeifertIsotopy.Thin
