/-
Local analysis of a nondegenerate triple point of moving plane curves.
-/
import Canon.Lemmas.Reidemeister.Smooth.EventCross

/-!
# Triple points of moving plane curves

At a nondegenerate triple point of three moving plane curves the three double points persist, and
on each branch the two double points exchange their order when the time passes the time of the
triple point.

## Main results

* `Reidemeister.Smooth.fderiv_tripleMap_apply`: the derivative of the triple point map.
* `Reidemeister.Smooth.exists_triple_flip`: the local description.  It is stated for the first
  branch; the other branches are obtained by relabelling the curves.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ}
  {γ₁ γ₂ γ₃ : ℝ → ℝ → E}

/-- The triple point map of three moving curves is smooth. -/
theorem contDiff_tripleMap (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2)
    (hγ₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₃ p.1 p.2) : ContDiff ℝ ∞ (tripleMap γ₁ γ₂ γ₃) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => γ₁ x.1 x.2.1 :=
    hγ₁.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => γ₂ x.1 x.2.2.1 :=
    hγ₂.comp (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => γ₃ x.1 x.2.2.2 :=
    hγ₃.comp (contDiff_fst.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact (h1.sub h2).prodMk (h1.sub h3)

/-- The derivative of the triple point map in terms of the derivatives of the two difference
maps. -/
theorem fderiv_tripleMap_apply (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2)
    (hγ₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₃ p.1 p.2) (s t t' t'' σ τ τ' τ'' : ℝ) :
    fderiv ℝ (tripleMap γ₁ γ₂ γ₃) (s, t, t', t'') (σ, τ, τ', τ'') =
      (fderiv ℝ (diffMap γ₁ γ₂) (s, t, t') (σ, τ, τ'),
        fderiv ℝ (diffMap γ₁ γ₃) (s, t, t'') (σ, τ, τ'')) := by
  let Q₂ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
  let Q₃ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
  have d2 : HasFDerivAt (diffMap γ₁ γ₂) (fderiv ℝ (diffMap γ₁ γ₂) (s, t, t')) (s, t, t') :=
    (((contDiff_diffMap hγ₁ hγ₂).differentiable (by simp)) _).hasFDerivAt
  have d3 : HasFDerivAt (diffMap γ₁ γ₃) (fderiv ℝ (diffMap γ₁ γ₃) (s, t, t'')) (s, t, t'') :=
    (((contDiff_diffMap hγ₁ hγ₃).differentiable (by simp)) _).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => diffMap γ₁ γ₂ (Q₂ x))
      ((fderiv ℝ (diffMap γ₁ γ₂) (s, t, t')).comp Q₂) (s, t, t', t'') :=
    HasFDerivAt.comp (s, t, t', t'') (f := Q₂) (g := diffMap γ₁ γ₂) d2 Q₂.hasFDerivAt
  have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => diffMap γ₁ γ₃ (Q₃ x))
      ((fderiv ℝ (diffMap γ₁ γ₃) (s, t, t'')).comp Q₃) (s, t, t', t'') :=
    HasFDerivAt.comp (s, t, t', t'') (f := Q₃) (g := diffMap γ₁ γ₃) d3 Q₃.hasFDerivAt
  have h4 : HasFDerivAt (tripleMap γ₁ γ₂ γ₃)
      (((fderiv ℝ (diffMap γ₁ γ₂) (s, t, t')).comp Q₂).prod
        ((fderiv ℝ (diffMap γ₁ γ₃) (s, t, t'')).comp Q₃)) (s, t, t', t'') := h2.prodMk h3
  rw [h4.fderiv]
  rfl

/-- A nondegenerate triple point of three moving plane curves.  Let `γ₁ s₀`, `γ₂ s₀`, `γ₃ s₀` pass
through one point at the parameters `t₁`, `t₂`, `t₃`, the velocity of the first curve being
independent of the two others, and let the derivative of the triple point map be injective there.
Then the double point of the first and the second curve and that of the first and the third curve
persist for times near `s₀`, each being the only double point of its two curves with parameters
near the given ones, and their parameters `a₂ s`, `a₃ s` on the first curve exchange their order
at `s₀`: the sign of `a₂ s - a₃ s` is that of `κ * (s - s₀)` for a nonzero constant `κ`. -/
theorem exists_triple_flip (hA : IsAreaForm A)
    (hγ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2)
    (hγ₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₃ p.1 p.2) {s₀ t₁ t₂ t₃ : ℝ}
    (h12 : γ₁ s₀ t₁ = γ₂ s₀ t₂) (h13 : γ₁ s₀ t₁ = γ₃ s₀ t₃)
    (hA12 : A (deriv (γ₁ s₀) t₁) (deriv (γ₂ s₀) t₂) ≠ 0)
    (hA13 : A (deriv (γ₁ s₀) t₁) (deriv (γ₃ s₀) t₃) ≠ 0)
    (hnd : Function.Injective (fderiv ℝ (tripleMap γ₁ γ₂ γ₃) (s₀, t₁, t₂, t₃))) :
    ∃ a₂ b₂ a₃ b₃ : ℝ → ℝ, ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ ε > 0, ∀ s, |s - s₀| < ε →
        (|a₂ s - t₁| < δ ∧ |b₂ s - t₂| < δ ∧ γ₁ s (a₂ s) = γ₂ s (b₂ s) ∧
          ∀ t t', |t - t₁| < δ → |t' - t₂| < δ → γ₁ s t = γ₂ s t' → t = a₂ s ∧ t' = b₂ s) ∧
        (|a₃ s - t₁| < δ ∧ |b₃ s - t₃| < δ ∧ γ₁ s (a₃ s) = γ₃ s (b₃ s) ∧
          ∀ t t', |t - t₁| < δ → |t' - t₃| < δ → γ₁ s t = γ₃ s t' → t = a₃ s ∧ t' = b₃ s) ∧
        (s ≠ s₀ → 0 < (a₂ s - a₃ s) * (κ * (s - s₀))) := by
  obtain ⟨a₂, b₂, ha₂, hb₂, ⟨a₂', b₂', hda₂, hdb₂, heq₂⟩, hloc₂⟩ :=
    exists_crossing hA hγ₁ hγ₂ h12 hA12
  obtain ⟨a₃, b₃, ha₃, hb₃, ⟨a₃', b₃', hda₃, hdb₃, heq₃⟩, hloc₃⟩ :=
    exists_crossing hA hγ₁ hγ₃ h13 hA13
  have hκ : a₂' - a₃' ≠ 0 := by
    intro h
    have h' : a₃' = a₂' := by linarith
    have hker : fderiv ℝ (tripleMap γ₁ γ₂ γ₃) (s₀, t₁, t₂, t₃) (1, a₂', b₂', b₃') = 0 := by
      rw [fderiv_tripleMap_apply hγ₁ hγ₂ hγ₃, fderiv_diffMap_apply hγ₁ hγ₂,
        fderiv_diffMap_apply hγ₁ hγ₃, Prod.mk_eq_zero]
      rw [h'] at heq₃
      constructor
      · rw [← heq₂]
        module
      · rw [← heq₃]
        module
    have h0 := hnd (hker.trans (map_zero _).symm)
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h0
    exact one_ne_zero h1
  have hf : HasDerivAt (fun s => a₂ s - a₃ s) (a₂' - a₃') s₀ := hda₂.sub hda₃
  obtain ⟨ε₀, hε₀, hsign⟩ := eventually_sign_of_hasDerivAt hf (by simp [ha₂, ha₃]) hκ
  refine ⟨a₂, b₂, a₃, b₃, a₂' - a₃', hκ, fun δ₀ hδ₀ => ?_⟩
  obtain ⟨δ₁, hδ₁, hδ₁₀, ε₁, hε₁, hall₁⟩ := hloc₂ δ₀ hδ₀
  obtain ⟨δ₂, hδ₂, hδ₂₁, ε₂, hε₂, hall₂⟩ := hloc₃ δ₁ hδ₁
  -- the first double point stays within `δ₂` for times close to `s₀`
  have hca : ∀ᶠ s in 𝓝 s₀, |a₂ s - t₁| < δ₂ := by
    have h := hda₂.continuousAt
    have h2 : Tendsto (fun s => |a₂ s - t₁|) (𝓝 s₀) (𝓝 0) := by
      have h3 : Tendsto (fun s => a₂ s - t₁) (𝓝 s₀) (𝓝 (a₂ s₀ - t₁)) := h.tendsto.sub_const t₁
      rw [ha₂, sub_self] at h3
      simpa using h3.abs
    exact h2.eventually (gt_mem_nhds hδ₂)
  have hcb : ∀ᶠ s in 𝓝 s₀, |b₂ s - t₂| < δ₂ := by
    have h := hdb₂.continuousAt
    have h2 : Tendsto (fun s => |b₂ s - t₂|) (𝓝 s₀) (𝓝 0) := by
      have h3 : Tendsto (fun s => b₂ s - t₂) (𝓝 s₀) (𝓝 (b₂ s₀ - t₂)) := h.tendsto.sub_const t₂
      rw [hb₂, sub_self] at h3
      simpa using h3.abs
    exact h2.eventually (gt_mem_nhds hδ₂)
  obtain ⟨ε₃, hε₃, hball⟩ := Metric.eventually_nhds_iff.1 (hca.and hcb)
  refine ⟨δ₂, hδ₂, hδ₂₁.trans hδ₁₀, min (min ε₀ ε₁) (min ε₂ ε₃),
    lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃), fun s hs => ?_⟩
  have hs0 : |s - s₀| < ε₀ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
  have hs1 : |s - s₀| < ε₁ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
  have hs2 : |s - s₀| < ε₂ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : |s - s₀| < ε₃ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, -, h1c, h1d⟩ := hall₁ s hs1
  obtain ⟨h2a, h2b, h2c, h2d⟩ := hall₂ s hs2
  obtain ⟨h3a, h3b⟩ := hball (by rwa [Real.dist_eq])
  exact ⟨⟨h3a, h3b, h1c, fun t t' ht ht' =>
    h1d t t' (lt_of_lt_of_le ht hδ₂₁) (lt_of_lt_of_le ht' hδ₂₁)⟩, ⟨h2a, h2b, h2c, h2d⟩,
    fun hne => hsign s hs0 hne⟩

end Reidemeister.Smooth
