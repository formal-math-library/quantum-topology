/-
General position again, without gain of width.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.HeightShift
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.WidthStable

/-!
# Settling a knot and band

A knot with finitely many extrema on which the height is regular becomes Morse without new rising
pairs when the height along it is shifted; the small motions into general position then keep it
Morse and add no rising pair.

## Main results

* `Manifold3.SeifertIsotopy.Thin.isotopicThrough_one_of_family`
* `Manifold3.SeifertIsotopy.Thin.exists_settled`
-/

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A smooth family of diffeomorphisms starting at the identity ends isotopic to it. -/
theorem isotopicThrough_one_of_family {T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => T q.1 q.2))
    (h0 : T 0 = Diffeomorph.refl (𝓡 3) M ∞) :
    Homeomorph.IsotopicThrough ⊤ (T 1).toHomeomorph 1 := by
  refine Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => T q.1 q.2, hT.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd)⟩, fun x => ?_, fun x => rfl,
      fun t => ⟨(T t).toHomeomorph, trivial, fun x => rfl⟩⟩)
  show T 0 x = x
  rw [h0]
  rfl

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {α : ℕ}
  {a : ℝ × ℝ → M}

/-- **A knot and band settle in general position without gain of width.** -/
theorem exists_settled (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
    (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0) (hfin : HasFiniteExtrema (h ∘ γ))
    {ι : Type*} [Finite ι] {c : ι → ℝ → M} (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i))
    {S : Finset M}
    (hcrit : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 → x ∈ S ∨ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, c i t = x)
    (hval : (h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0}).Finite)
    (hnd : ∀ i t, ∀ ψ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ → ∀ z, ψ z = c i t →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c i t) = 0 → IsTransverseMeeting (c i) ψ z t →
        ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ (h ∘ ψ)) z u v ≠ 0) :
    ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 ∧
      IsBandMap (T ∘ γ) α (T ∘ a) ∧ AvoidsCritical h c S (T ∘ γ) (T ∘ a) ∧
      IsGeneralPosition h (T ∘ γ) (T ∘ a) ∧ pairWidth (h ∘ T ∘ γ) ≤ pairWidth (h ∘ γ) := by
  have hg : ContDiff ℝ ∞ (h ∘ γ) := (hh.comp B.knot_smooth).contDiff
  obtain ⟨q, hq, hqp, hev⟩ := exists_morse_shift hg (B.knot_period.comp h) hfin
  obtain ⟨σ, ⟨hm, hw⟩, f, hf, hfh, -⟩ := (hev.and (exists_height_shift hh B.knot_smooth
    B.knot_period B.knot_injective B.knot_immersed hreg hq hqp)).exists
  have hf₁ : h ∘ f ∘ γ = fun r => h (γ r) + σ * q r := funext hfh
  set W := pairWidth (h ∘ γ)
  let P : (ℝ → M) → Prop := fun δ => (∀ r, deriv (h ∘ δ) r = 0 → deriv (deriv (h ∘ δ)) r ≠ 0) ∧
    pairWidth (h ∘ δ) ≤ W
  have B₁ := B.comp_diffeomorph f
  have hP₁ : P (f ∘ γ) := by
    simp only [P, hf₁]
    exact ⟨hm, hw⟩
  -- the property persists in families
  have hkeep : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (δ : ℝ → M) (α' : ℕ)
      (b : ℝ × ℝ → M), IsBandMap δ α' b → P δ → ∀ Ψ : V → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) (𝓡 3) ∞ (fun p : V × M => Ψ p.1 p.2) →
      Ψ 0 = Diffeomorph.refl (𝓡 3) M ∞ → ∀ᶠ v in 𝓝 (0 : V), P (Ψ v ∘ δ) := by
    intro V _ _ δ α' b hb hPδ Ψ hΨ hΨ0
    have hG : ContDiff ℝ ∞ fun p : V × ℝ => h (Ψ p.1 (δ p.2)) := ((hh.comp hΨ).comp
      (contDiff_fst.contMDiff.prodMk (hb.knot_smooth.comp contDiff_snd.contMDiff))).contDiff
    have h0 : (fun r => h (Ψ 0 (δ r))) = h ∘ δ := by rw [hΨ0]; rfl
    have hw := eventually_morse_pairWidth_le hG
      (fun v r => congrArg (fun y => h (Ψ v y)) (hb.knot_period r)) (by
        simp only [h0]
        exact hPδ.1)
    simp only [h0] at hw
    filter_upwards [hw] with v hv
    exact ⟨hv.1, hv.2.trans hPδ.2⟩
  obtain ⟨n, Φ, hΦ⟩ := exists_isGenericFamily hh
  set μ : Measure (Fin n → ℝ) := volume
  have := neBot_ae_inf_nhds μ (0 : Fin n → ℝ)
  -- off the critical set
  obtain ⟨v₁, hv₁, hP₂⟩ := ((hΦ.eventually_avoidsCritical μ B₁ hc hcrit).and
    ((hkeep _ _ _ B₁ hP₁ Φ hΦ.smooth hΦ.map_zero).filter_mono inf_le_right)).exists
  have B₂ := B₁.comp_diffeomorph (Φ v₁)
  -- Morse
  obtain ⟨v₂, ⟨hA₃, hP₃⟩, hγm, ham⟩ := (((hΦ.eventually_avoidsCritical μ B₂ hc hcrit).and
    ((hkeep _ _ _ B₂ hP₂ Φ hΦ.smooth hΦ.map_zero).filter_mono inf_le_right)).and
    (hΦ.eventually_morse μ hh B₂ hv₁ hnd)).exists
  have B₃ := B₂.comp_diffeomorph (Φ v₂)
  -- separated values
  obtain ⟨Θ, hΘ, hΘ0, hA₄, hG, hP₄⟩ := exists_separated hh B₃ hA₃ hval hγm ham
    (P := fun T => P (T ∘ Φ v₂ ∘ Φ v₁ ∘ f ∘ γ)) fun T hT hT0 => hkeep _ _ _ B₃ hP₃ T hT hT0
  have hΦ1 : ∀ v, Homeomorph.IsotopicThrough ⊤ (Φ v).toHomeomorph 1 := fun v => by
    have hsmul : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin n → ℝ) ∞ fun q : ℝ × M => q.1 • v :=
      (contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst
    simpa only [one_smul] using isotopicThrough_one_of_family (T := fun s : ℝ => Φ (s • v))
      (hΦ.smooth.comp (hsmul.prodMk contMDiff_snd)) (by simp only [zero_smul, hΦ.map_zero])
  refine ⟨((f.trans (Φ v₁)).trans (Φ v₂)).trans (Θ 1), ?_, B₃.comp_diffeomorph (Θ 1), hA₄, hG,
    hP₄.2⟩
  have h := (isotopicThrough_one_of_family hΘ hΘ0).mul_one ((hΦ1 v₂).mul_one ((hΦ1 v₁).mul_one hf))
  exact h

end Manifold3.SeifertIsotopy.Thin
