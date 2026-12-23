/-
The contact forms of two ellipsoids in a common tube.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Stretch
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubeGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Twist

/-!
# The fold in the tube

Near the long orbit the ellipsoids of `n (1 - a)` and `n (1 + b)` are the product of a disc and a
circle of length `n`, with two contact forms. We identify them by a twist of the disc that moves its
centre. So the places where the first and the second form differ most from the product are not the
same, and on the way from one form to the other no energy grows by the factor of the lengths.

## Main results

* `SeibergWitten.HeegaardPlug.exists_flatFold`
-/

open Complex Manifold Metric Set
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The map `(q, t) ↦ (f q, t + τ q)`. -/
def shear (f : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {τ : ℂ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun p := (f p.1, p.2 + τ p.1)
  invFun p := (f.symm p.1, p.2 - τ (f.symm p.1))
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
    exact ((hf.comp contDiff_fst).prodMk (contDiff_snd.add (hτ.comp contDiff_fst))).contMDiff
  contMDiff_invFun := by
    have hf : ContDiff ℝ ∞ f.symm := f.symm.contMDiff.contDiff
    exact ((hf.comp contDiff_fst).prodMk
      (contDiff_snd.sub (hτ.comp (hf.comp contDiff_fst)))).contMDiff

/-- **The fold in the tube**. -/
theorem exists_flatFold : ∃ κ < 1, ∃ θ₀ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₀, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ a ∈ Icc (θ / 2) θ, ∀ b ∈ Icc (θ / 2) θ,
      ∃ g : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ),
        IsTorusMap (n * (1 - a)) (n * (1 + b)) g ∧ (∀ p ∈ stillBox, g p = p) ∧
        ∀ p : ℂ × ℝ, ‖p.1‖ < 1 → IsGrowthAt 𝓘(ℝ, ℂ × ℝ) flatForm
          (pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) g flatForm) (κ * (a + b)) p := by
  obtain ⟨f, τ, hτ, hf0, hfτ, hdτ⟩ := exists_twist
  obtain ⟨K, θ₁, hθ₁, hstretch⟩ := exists_stretch
  obtain ⟨κ, hκ, θ₂, hθ₂, δ, hδ, hgrowth⟩ := exists_forall_isGrowthAt hτ hf0 hfτ K
  refine ⟨κ, hκ, min (min θ₁ θ₂) 1, by positivity, fun θ hθ => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hstretch δ hδ
  have hθ1 : θ < θ₁ := hθ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hθ2 : θ < θ₂ := hθ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hθ3 : θ < 1 := hθ.2.trans_le (min_le_right _ _)
  refine ⟨max n₀ 1, fun n hn a ha b hb => ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by
    have h : 1 ≤ n := (le_max_right _ _).trans hn
    positivity
  obtain ⟨σ, hσ, hσ1, hσK, h⟩ := hn₀ n ((le_max_left _ _).trans hn)
  obtain ⟨g, hg, hgb, hgf⟩ := h (-a) ⟨by linarith [ha.2], by linarith [ha.1, hθ.1]⟩
  obtain ⟨g', hg', hgb', hgf'⟩ := h b ⟨by linarith [hb.1, hθ.1], by linarith [hb.2]⟩
  rw [← sub_eq_add_neg] at hg
  have hTa : (n * (1 - a) : ℝ) ≠ 0 := mul_ne_zero hn0 (by linarith [ha.2])
  let F := shear f hτ
  have hFapp (p : ℂ × ℝ) : F p = (f p.1, p.2 + τ p.1) := rfl
  have hfar {q : ℂ} (hq : 9 / 10 ≤ ‖q‖) : f q = q ∧ τ q = 0 := hfτ q <| by
    have h := norm_sub_norm_le q (-(1 / 5))
    rw [sub_neg_eq_add] at h
    norm_num at h
    linarith
  have hF : IsTorusMap n n F := by
    refine ⟨fun p => ?_, fun p hp => ?_⟩
    · have h1 : exp (-(2 * π * n * I)) = 1 := by
        rw [Complex.exp_neg, inv_eq_one]
        exact Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩
      push_cast
      rw [h1, one_mul, one_mul, hFapp, hFapp]
      exact Prod.ext rfl (by simp only; ring)
    · have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      rw [hFapp, (hfar hp).1, (hfar hp).2]
      push_cast
      rw [div_self h2, div_self hn0]
      simp
  refine ⟨(g.symm.trans F).trans g', ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact IsTorusMap.comp (g := F ∘ g.symm) hTa hn0 ((hg.symm hn0 hTa).comp hTa hn0 hF) hg'
  · have h1 : f p.1 = p.1 ∧ τ p.1 = 0 := hfτ p.1 <| by
      have h := norm_sub_norm_le (1 / 2 + 1 / 5 : ℂ) (1 / 2 - p.1)
      have h2 := mem_ball_iff_norm'.1 hp.1
      have h3 : (1 / 2 + 1 / 5 : ℂ) - (1 / 2 - p.1) = p.1 + 1 / 5 := by ring
      rw [h3] at h
      norm_num at h h2 ⊢
      linarith
    have h2 : g.symm p = p := by
      conv_lhs => rw [← hgb p hp, g.symm_apply_apply]
    change g' (F (g.symm p)) = p
    rw [h2, hFapp, h1.1, h1.2, add_zero]
    exact hgb' p hp
  · obtain ⟨p, rfl⟩ : ∃ p', g p' = p := ⟨g.symm p, g.apply_symm_apply p⟩
    have hp1 : ‖p.1‖ < 1 := by
      have h := (hg.symm hn0 hTa).norm_lt_one hTa hn0 hp
      rwa [g.symm_apply_apply] at h
    refine (isGrowthAt_pullback_iff (g.isLocalDiffeomorph p) isSmoothForm_flatForm
      (isSmoothForm_flatForm.pullback (Diffeomorph.contMDiff _))).1 ?_
    refine hgrowth θ ⟨hθ.1, hθ2⟩ a ha b hb σ hσ hσ1 hσK _ _ (fun p v => ⟨?_, ?_⟩) p hp1
    · rw [pullback_flatForm_apply, hgf]
      ring
    · let G := (g.symm.trans F).trans g'
      have hG : G ∘ g = g' ∘ F :=
        funext fun p => congrArg (fun p => g' (F p)) (g.symm_apply_apply p)
      have hd (h : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ)) : Differentiable ℝ h :=
        h.contMDiff.contDiff.differentiable (by simp)
      have hfd : Differentiable ℝ f := f.contMDiff.contDiff.differentiable (by simp)
      have hτd : Differentiable ℝ τ := hτ.differentiable (by simp)
      have h1 : HasFDerivAt F ((fderiv ℝ f p.1 ∘L .fst ℝ ℂ ℝ).prod
          (.snd ℝ ℂ ℝ + fderiv ℝ τ p.1 ∘L .fst ℝ ℂ ℝ)) p :=
        ((hfd p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
          (hasFDerivAt_snd.add ((hτd p.1).hasFDerivAt.comp p hasFDerivAt_fst))
      have h2 : fderiv ℝ G (g p) (fderiv ℝ g p v) = fderiv ℝ g' (F p) (fderiv ℝ F p v) := by
        have h := congrArg (fun A => fderiv ℝ A p v) hG
        rwa [fderiv_comp p (hd G _) (hd g _), fderiv_comp p (hd g' _) (hd F _)] at h
      have h3 : pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) g
          (pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) G flatForm) p ![v] =
            pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) G flatForm (g p) ![fderiv ℝ g p v] := by
        rw [pullback_apply, mfderiv_eq_fderiv]
        congr 1
        funext i
        fin_cases i
        rfl
      refine h3.trans ?_
      rw [pullback_flatForm_apply, h2, show G (g p) = g' (F p) from congrFun hG p, hgf', h1.fderiv,
        flatForm_apply, flatForm_apply]
      change v.2 + fderiv ℝ τ p.1 v.1 + (conj (f p.1) * fderiv ℝ f p.1 v.1).im / (8 * π) +
        b * σ (F p) * (1 - ‖(F p).1‖ ^ 2 / 4) * (v.2 + fderiv ℝ τ p.1 v.1) = _
      rw [hFapp, hdτ]
      ring

end SeibergWitten.HeegaardPlug
