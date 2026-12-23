/-
Derivatives of the moving field along the surface of lines that slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpeedDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.DirectionDeriv

/-!
# Derivatives of the field along lines that slide

If one of the lines of a still field slides slowly in a neck, the covariant derivatives of the
moving field along the lines are bounded as those of the still field, and it changes slowly.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.eq_neck_or`: the points of the lines.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_norm_fieldDeriv_le`: the derivatives.
-/

open Manifold Metric Set SeibergWitten.VortexSurface
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **The points of the sliding lines** are in the neck of the slide, or near them nothing moves. -/
theorem AlignedField.IsSlide.eq_neck_or {E : Slide} {j : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {K : ℝ → ExactField o} (hK : N.IsSlide j E Θ K) (hμ : 0 < μ) (hδ : 0 < δ)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius d + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {s₁ : ℝ} {y : SymmetricProductSpace S g}
    {x : Fin g ⊕ Fin g → ℝ} {G : ExactField o} (hG : N.IsStillAt j E K y x G s₁) {n : ℂ × ℝ → M}
    (hn : n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
    (hζ : ζ ∈ Ioc 0 (1 / 4)) (hnN : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z n E.first E.last ζ) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ) {z : M} (hz : z ∈ N.stillLines y x) :
    (∃ t ∈ Ioo 0 d, ∀ s, Θ s ((Θ s₁).symm z) = N.neck j (E.curve (s, t), t)) ∨
      (∀ s, Θ s ((Θ s₁).symm z) = z) ∧ ∀ᶠ q in 𝓝 z,
        (∀ i, (K 0).frame i q = N.frame i q) ∧ ∀ s r, (Γ s r).field q = G.field q := by
  have hd : 0 < d := by linarith [hK.isFlat.one_le, hK.isFlat.lt, hK.isFlat.le_sub]
  by_cases hz' : z ∈ N.handle j '' {p | √(p 0 ^ 2 + p 1 ^ 2) ∈
      Icc (H.radius (3 / 4)) (H.radius (d - 3 / 4)) ∧ |p 2| ≤ 1}
  · obtain ⟨p, ⟨hp, hp2⟩, rfl⟩ := hz'
    obtain ⟨t, ht, h1⟩ := intermediate_value_Icc (by linarith [hK.isFlat.one_le, hK.isFlat.lt,
      hK.isFlat.le_sub]) H.contDiff_radius.continuous.continuousOn hp
    have ht0 : t ∈ Ioo 0 d := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpB : p ∈ ball 0 B := by
      have h2 := H.radius_pos hd.le
      have h3 := (Real.sqrt_lt' h2).1 (h1 ▸ H.strictMono_radius ht0.2)
      have h4 := (sq_le_one_iff_abs_le_one _).2 hp2
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      nlinarith
    have h2 := eq_neck_of_mem_stillLines hμ hδ (by linarith [H.strictMono_radius hd]) hε hF hline
      hpB ht0 h1.symm hz
    refine .inl ⟨t, ht0, fun s => ?_⟩
    rw [h2, ← hG.neck_eq t ht0, ← hK.apply_neck s₁ ht0, Diffeomorph.symm_apply_apply,
      hK.apply_neck s ht0]
  · have h1 := hK.eventually_field_eq hδ hε hB hF hline hG hn hζ hnN hZ hΓ hz hz'
    refine .inr ⟨fun s => ?_, h1.mono fun q hq => ⟨hq.1, fun s r => (hq.2 s).2 r⟩⟩
    have h2 := h1.self_of_nhds.2
    conv_lhs => rw [← (h2 s₁).1]
    exact (congrArg (Θ s) ((Θ s₁).symm_apply_apply z)).trans (h2 s).1

/-- **The moving field of a slow slide**, along the lines in the set `X`: its covariant derivatives
are at most those of the still field and of the fields of the slide, up to `ε₀`. -/
theorem AlignedField.IsSlide.exists_norm_fieldDeriv_le [CompactSpace M] {E : Slide}
    {j : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} (hK : N.IsSlide j E Θ K)
    (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius d + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {s₁ : ℝ} {y : SymmetricProductSpace S g}
    {x : Fin g ⊕ Fin g → ℝ} {G : ExactField o} (hG : N.IsStillAt j E K y x G s₁) {n : ℂ × ℝ → M}
    (hn : n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
    (hζ : ζ ∈ Ioc 0 (1 / 4)) (hnN : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z n E.first E.last ζ) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ) {C ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 d, ∀ i,
      ‖imQ (fieldDeriv (K 0).isFrame (K s).field (N.neck j (E.curve (s, t), t)) i)‖ ≤ C)
    {X : Set M} (hX : ∀ z ∈ N.stillLines y x ∩ X, ∀ i,
      ‖imQ (fieldDeriv N.isFrame G.field z i)‖ ≤ C) : ∃ κ > 0, ∀ {c : ℝ → ℝ} {t : ℝ},
      ContDiff ℝ ∞ c → c t ∈ Icc 0 1 → |deriv c t| ≤ κ → |deriv (deriv c) t| ≤ κ →
      ∀ z ∈ N.stillLines y x ∩ X, let q := Θ (c t) ((Θ s₁).symm z)
        (∀ i, ‖imQ (fieldDeriv (K 0).isFrame (Γ (c t) (deriv c t)).field q i)‖ ≤ C + ε₀) ∧
        ‖imQ (deriv (fun t => (Γ (c t) (deriv c t)).field q) t)‖ ≤ ε₀ := by
  obtain ⟨κ, hκ, h1⟩ := hΓ.exists_norm_fieldDeriv_le hε₀
  refine ⟨κ, hκ, fun {c t} hc ht h2 h3 z hz => ?_⟩
  obtain ⟨h4, h5⟩ := h1 hc ht h2 h3 (Θ (c t) ((Θ s₁).symm z))
  refine ⟨fun i => (h4 i).trans (add_le_add_left ?_ ε₀), h5⟩
  obtain ⟨t', ht', h6⟩ | ⟨h6, h7⟩ :=
    hK.eq_neck_or hμ hδ hε hB hF hline hG hn hζ hnN hZ hΓ hz.1
  · rw [h6]
    exact hC _ ht _ ht' i
  · obtain ⟨V, hV, hVo, hzV⟩ := _root_.eventually_nhds_iff.1 h7
    rw [h6, fieldDeriv_congr (he := N.isFrame) (v := G.field) hVo
      (fun q hq => ⟨?_, (hV q hq).1⟩) hzV]
    · exact hX z hz i
    · rw [← (hV q hq).2 (c t) 0, hΓ.eq_static]

end SeibergWitten.HeegaardPlug
