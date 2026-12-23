/-
The strips of lines that slide slowly.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideDensity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripChange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripNeck
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnique

/-!
# Strips of lines that slide

A slide moves one of the lines that lead points to the handles, in the neck of one handle. The strip
of this line moves with it. If the line moves slowly, then it is a walled strip again. The wall in
the neck comes from the density of the lines, which is the same at both ends of the neck.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_isWalledStrip`: **the strip of a line that
  moves slowly**.
-/

open Complex Filter Metric Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

namespace AlignedField

section

variable {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {k : Fin g ⊕ Fin g}

/-- The wall in a neck, for a slow clock. -/
private theorem contDiff_rate (N : AlignedField F A H P ν ε δ μ B) (k : Fin g ⊕ Fin g)
    (hμ : 0 < μ) (hε : ε ∈ Icc 0 (1 / 4)) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) {C C' η : ℝ} (hcη : ∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ η)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, |f (s, t)| ≤ C ∧ ‖fderiv ℝ f (s, t)‖ ≤ C') :
    let m (z : ℂ) : ℝ := (1 - 2 * ε) / μ * f (c ((1 - 2 * ε) * z.im), N.neckTime k z)
    ContDiff ℝ ∞ m ∧ ∀ z, N.neckTime k z ∈ Icc 0 d →
      |m z| ≤ C / μ ∧ |fderiv ℝ m z I| ≤ C' * η / μ := by
  intro m
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h1 (z : ℂ) : HasFDerivAt (fun z : ℂ => (c ((1 - 2 * ε) * z.im), N.neckTime k z)) _ z :=
    (((hc.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp z
      ((imCLM.hasFDerivAt (x := z)).const_mul (1 - 2 * ε))).prodMk (N.hasFDerivAt_neckTime k z))
  have h2 : ContDiff ℝ ∞ (N.neckTime k) := by
    have h2 : ContDiff ℝ ∞ fun z : ℂ => (edgeCoord (zeroSign k) z).re :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.sub reCLM.contDiff))
    exact (contDiff_const.add (contDiff_const.mul h2)).div_const μ
  refine ⟨contDiff_const.mul (hf.comp ((hc.comp (contDiff_const.mul imCLM.contDiff)).prodMk h2)),
    fun z hz => ?_⟩
  obtain ⟨h3, h4⟩ := hC _ (hcη ((1 - 2 * ε) * z.im)).1 _ hz
  have h5 : (1 - 2 * ε) / μ ≤ 1 / μ := div_le_div_of_nonneg_right (by linarith [hε.1]) hμ.le
  have h6 : 0 < (1 - 2 * ε) / μ := div_pos hc₁ hμ
  constructor
  · simp only [m]
    rw [abs_mul, abs_of_pos h6, div_eq_mul_one_div C, mul_comm C]
    exact mul_le_mul h5 h3 (abs_nonneg _) (by positivity)
  · have h7 := ((hf.differentiable (by simp) _).hasFDerivAt.comp z (h1 z)).const_mul
      ((1 - 2 * ε) / μ)
    have h8 : fderiv ℝ m z I = (1 - 2 * ε) / μ * fderiv ℝ f (c ((1 - 2 * ε) * z.im),
        N.neckTime k z) ((1 - 2 * ε) * deriv c ((1 - 2 * ε) * z.im), 0) := by
      refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h7.fderiv).trans ?_
      simp
    have h9 : ‖((1 - 2 * ε) * deriv c ((1 - 2 * ε) * z.im), (0 : ℝ))‖ ≤ η := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_mul,
        Real.norm_of_nonneg hc₁.le]
      have h9 := (hcη ((1 - 2 * ε) * z.im)).2
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (deriv c ((1 - 2 * ε) * z.im)), hε.1]
    rw [h8, abs_mul, abs_of_pos h6, div_eq_mul_one_div (C' * η), mul_comm (C' * η)]
    exact mul_le_mul h5 (((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul h4 h9 (norm_nonneg _)
      ((norm_nonneg _).trans h4))) (abs_nonneg _) (by positivity)

end

/-- **The strip of a line that moves slowly** is a walled strip. In the neck where the line moves it
has a wall, and elsewhere it is the strip of the lines that do not move. Where the clock stands
still, it follows a line of the slide. -/
theorem IsSlide.exists_isWalledStrip [T2Space M] {E : Slide} (hE : E.IsFlat w d) {K : ℝ}
    (hK : 1 ≤ K) : ∃ K' : ℝ, K ≤ K' ∧
    ∀ {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {k : Fin g ⊕ Fin g} {G : ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
      {Kf : ℝ → ExactField o} {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
      {Γ : ℝ → ℝ → ExactField o} {v : M → Fin 3 → ℝ} {y : SymmetricProductSpace S g}
      {x : Fin g ⊕ Fin g → ℝ} {s₁ a₀ b₁ : ℝ} {i j : Fin g} {κ α : ℝ} {u : ℂ} {F₁ : ℂ → ℝ × M}
      {E₁ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Set ℝ} {m c' : ℂ → ℝ} {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ}
      {y₀ y₁ y₂ y₃ : ℝ}, 0 < μ → ε ∈ Ioc 0 (1 / 4) → 0 < κ → 0 < δ → H.radius (d + 1) + 1 ≤ B →
      (∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      (∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay k),
        N.line k (r, t) = N.handle k p → p 2 = 0) →
      N.IsSlide k E Θ Kf → N.IsStillAt k E Kf y x G s₁ → ζ ∈ Ioc 0 (1 / 4) →
      (n = fun p => N.neck k (p.1 + E.curve (0, p.2), p.2)) →
      IsSlidingLine Kf Θ Z n E.first E.last ζ → IsSpeedFamily Kf Θ Z n E.first E.last ζ Γ →
      (k = .inl i ∨ k = .inr j) →
      N.IsStillStrip v y x a₀ b₁ i j K κ α u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ y₂ y₃ →
      (∀ y, v y ⬝ᵥ v y = 1) → (∀ p ∈ N.stillLines y x, (∀ i, p ∉ N.handle i '' closedBall 0 a₀) →
        ∀ᶠ q in 𝓝 p, ∃ l : ℝ, 0 < l ∧ G.field q = l • v q) →
      ∃ η > 0, ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c →
        (∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ η ∧ |deriv (deriv c) t| ≤ η) →
        let F₂ (z : ℂ) : ℝ × M := ((F₁ z).1, Θ (c (F₁ z).1) ((Θ s₁).symm (F₁ z).2))
        ∀ {v' : ℝ → M → Fin 3 → ℝ}, (∀ t y, v' t y ⬝ᵥ v' t y = 1) →
        (∀ z : ℂ, z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ) → ∀ᶠ p in 𝓝 (F₂ z), ∃ l : ℝ, 0 < l ∧
          (Γ (c p.1) (deriv c p.1)).field p.2 = l • v' p.1 p.2) →
        ∃ (E₂ : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (R₂ : Set ℝ) (m₂ c₂ : ℂ → ℝ) (A₂ A₂' Q₂ : ℂ → ℂ →L[ℝ] ℂ),
          IsWalledStrip (Kf 0).isFrame v' K' κ α (4 * μ) (conj u / u) F₂ E₂ R₂ m₂ c₂ A₂ A₂' Q₂
            y₀ y₁ y₂ y₃ ∧
          ∀ z, if N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4) then
              |m₂ z| ≤ K' / (4 * μ) ∧ c₂ z = 0 ∧ let s := (F₁ z).1
                (deriv c s = 0 → deriv (deriv c) s = 0 → N.FollowsNeck (Kf 0).frame k
                  (k.elim (fun _ => u) fun _ => 1) (fun t => E.curve (c s, t))
                  (fun t => E.density (c s) (E.curve (c s, t)) t)
                  (fun t => √(((E.slope (c s) t + E.shear (E.curve (c s, t), t)) /
                    E.width (E.curve (c s, t), t)) ^ 2 + 1)) F₂ E₂ m₂ c₂ A₂ A₂' Q₂ z)
            else m₂ z = m z ∧ c₂ z = c' z ∧ E₂ z = E₁ z ∧ A₂ z = A₁ z ∧ A₂' z = A₁' z ∧
              Q₂ z = Q z := by
  have hE1 := hE.one_le
  have hE2 := hE.lt
  have hE3 := hE.le_sub
  obtain ⟨f, hf, hfE⟩ := hE.exists_rate
  have hI := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := d))
  obtain ⟨C, hC⟩ := hI.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C', hC'⟩ := hI.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  have hd : 0 < d := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, hd.le⟩)
  refine ⟨8 * K + d + 4 * C, by linarith, ?_⟩
  intro F A H P ν ε δ μ B N k G Θ Kf n Z ζ Γ v y x s₁ a₀ b₁ i j κ α u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ y₂
    y₃ hμ hε hκ hδ hB hB' hF hline h hs hζ hn hZ hΓ hk hst hv hvG
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hBd : H.radius d + 1 ≤ B := by linarith [H.strictMono_radius (by linarith : d < d + 1)]
  have hBd' : H.radius d ≤ B := by linarith
  have hnB : MapsTo n (lineBox E.first E.last ζ) (N.handle k).target := fun p hp => by
    have h1 := (abs_im_le_norm p.1).trans (mem_ball_zero_iff.1 hp.1).le
    rw [hn]
    refine (N.handle k).map_source ((N.isScaled k).source_eq ▸ mem_ball_zero_iff.2 (hB' _ ?_ ?_))
    · simpa using h1.trans (by linarith [hζ.2])
    · exact ⟨by linarith [hp.2.1, hζ.2], by linarith [hp.2.2, hζ.2]⟩
  -- the direction of the edge
  have hu0 : u ≠ 0 := fun h0 => by
    obtain ⟨_, _, _, -, -, -, hw, -⟩ := hst.isWallOperator.exists_factors
    simpa [h0] using hw.norm_right
  let u' : ℂ := k.elim (fun _ => u) fun _ => 1
  have hu' : u' ≠ 0 ∧ ‖u'‖ ≤ K ∧ ‖u'‖⁻¹ ≤ K := by
    cases k
    · exact ⟨hu0, hst.norm_le⟩
    · simpa [u'] using hK
  obtain ⟨η₁, hη₁, hN⟩ := h.exists_neckChart hμ hε hζ.1 (by linarith [hζ.2])
    ⟨by linarith [hζ.2], by linarith [hζ.2]⟩ hn hZ hΓ hB' hB hu'.1 hu'.2 (η := 1 / 16)
      (by norm_num)
  refine ⟨min η₁ (κ / (4 * (|C'| + 1))), lt_min hη₁ (by positivity), fun c hc hcη => ?_⟩
  intro F₂ v' hv1 hv2
  let O : Set ℂ := {z | N.neckTime k z ∈ Ioo (1 / 2) (d - 1 / 2)}
  let D : Set ℂ := {z | N.neckTime k z ∈ Icc (3 / 4) (d - 3 / 4)}
  let U : Set ℂ := {z | z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)}
  have hT : Continuous (N.neckTime k) :=
    continuous_iff_continuousAt.2 fun z => (N.hasFDerivAt_neckTime k z).continuousAt
  have hO : IsOpen O := isOpen_Ioo.preimage hT
  have hD : IsClosed D := isClosed_Icc.preimage hT
  have hUo : IsOpen (U \ D) := (isOpen_Ioo.preimage continuous_re).sdiff hD
  have hOd {z : ℂ} (hz : z ∈ O) : N.neckTime k z ∈ Ioo 0 d :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hOU {z : ℂ} (hz : z ∈ O) : z ∈ U := hst.re_mem_Ioo hμ hε.2 hk (Ioo_subset_Icc_self (hOd hz))
  have h8 : U = {z | z.re ∈ Ioo (y₁ - 2 * (4 * μ)) (1 - y₂ + 2 * (4 * μ))} := by
    rw [← mul_assoc, show (2 * 4 : ℝ) = 8 by norm_num]
  -- the line in the neck
  have hFO (z : ℂ) (hz : N.neckTime k z ∈ Ioo 0 d) : F₂ z = ((1 - 2 * ε) * z.im,
      N.neck k (E.curve (c ((1 - 2 * ε) * z.im), N.neckTime k z), N.neckTime k z)) := by
    simp only [F₂]
    rw [hst.eq_neck hμ hε.2 hBd' hk hz, h.apply_symm_neck hs hz]
  obtain ⟨E₃, M₃, N₃, S₃, hM₃, hN₃, hS₃, hchart, h3⟩ := hN c hc
    (fun t => ⟨(hcη t).1, (hcη t).2.1.trans (min_le_left _ _),
      (hcη t).2.2.trans (min_le_left _ _)⟩) hv1 fun z hz => by
        have h1 := hv2 z (hOU hz)
        rwa [hFO z (hOd hz)] at h1
  -- off the inner part of the neck nothing moves
  have hUD (z : ℂ) (hz : z ∈ U \ D) : F₂ z = F₁ z ∧ ∀ᶠ p in 𝓝 (F₁ z),
      v' p.1 p.2 = v p.2 ∧ ∀ i, (Kf 0).frame i p.2 = N.frame i p.2 := by
    obtain ⟨-, h4, -, h5⟩ := hst.mem_stillLines z hz.1
    have h6 := h.eventually_field_eq hδ ⟨hε.1, by linarith [hε.2]⟩ hBd hF hline hs hn hζ hnB hZ hΓ
      h4 fun h6 => hz.2 (hst.neckTime_mem_Icc hμ hδ hε hBd hF hline hk hz.1 (by norm_num)
        (by linarith) h6)
    have h7 : F₂ z = F₁ z := by
      refine Prod.ext rfl ?_
      have h7 := (h6.self_of_nhds.2 s₁).1
      have h8 : (Θ s₁).symm (F₁ z).2 = (F₁ z).2 := by
        conv_lhs => rw [← h7, Diffeomorph.symm_apply_apply]
      simp only [F₂]
      rw [h8, (h6.self_of_nhds.2 _).1]
    refine ⟨h7, ?_⟩
    filter_upwards [h7 ▸ hv2 z hz.1, continuousAt_snd.eventually h6,
      continuousAt_snd.eventually (hvG _ h4 h5)] with p h8 h9 h10
    obtain ⟨l, hl, h8⟩ := h8
    obtain ⟨l', hl', h10⟩ := h10
    refine ⟨?_, h9.1⟩
    rw [(h9.2 _).2, h10] at h8
    have h11 : l' = l := by
      have h11 := congrArg (fun x => x ⬝ᵥ x) h8
      simp only [smul_dotProduct, dotProduct_smul, hv, hv1, smul_eq_mul, mul_one] at h11
      exact (mul_self_inj_of_nonneg hl'.le hl.le).1 h11
    rw [h11] at h8
    exact (smul_right_injective _ hl.ne' h8).symm
  have hold : IsSurfaceChart (Kf 0).isFrame v' K (U \ D) F₁ E₁ A₁ A₁' Q :=
    (hst.isSurfaceChart.mono hUo (fun z hz => h8 ▸ hz.1) le_rfl).congr_field
      fun z hz => (hUD z hz).2
  -- the two charts agree where both hold
  have hOD (z : ℂ) (hz : z ∈ O \ D) : N.neckTime k z ∈ Ioo 0 1 ∪ Ioo (d - 1) d := by
    rcases lt_or_ge (N.neckTime k z) (3 / 4) with h4 | h4
    · exact .inl ⟨by linarith [hz.1.1], by linarith⟩
    · have h5 := lt_of_not_ge fun h5 => hz.2 ⟨h4, h5⟩
      exact .inr ⟨by linarith, by linarith [hz.1.2]⟩
  have hEE (z : ℂ) (hz : z ∈ O \ D) : E₃ z = E₁ z := by
    have h4 := hUD z ⟨hOU hz.1, hz.2⟩
    have h5 := hOD z hz
    refine ContinuousLinearMap.ext fun b => ?_
    refine injective_tangentVector (Kf 0).isFrame (p := F₁ z) ?_
    have h7 := (((h3 z hz.1).2.2.2.2 (.inl hz.2)).2.2 b).2
    simp only at h7
    obtain ⟨n, hn⟩ := (hs.slope_eq_zero h.isFlat hBd' h5 (c ((1 - 2 * ε) * z.im))).2
    rw [← hFO z (hOd hz.1), h4.1, hs.density_eq_one h.isFlat hBd' h5, ofReal_one, mul_one,
      hn] at h7
    have h8 : tangentVector (Kf 0).frame (F₁ z) (E₁ z b) =
        tangentVector N.frame (F₁ z) (E₁ z b) := by
      simp only [tangentVector, h4.2.self_of_nhds.2]
      rfl
    rw [h7, h8, (hst.neck k hk z h5 b).2.2]
    exact congrArg (Prod.mk (0 : ℝ)) (N.mfderiv_neck_add_period k hBd' (hOd hz.1)
      (if N.neckTime k z < 1 then 0 else x k) n _)
  have hAA (z : ℂ) (hz : z ∈ O \ D) : .mul ℝ ℂ (M₃ z * I) = A₁ z ∧
      .mul ℝ ℂ (M₃ z * N₃ z) = A₁' z ∧ M₃ z • S₃ z = Q z := by
    have h4 : z ∈ U \ D := ⟨hOU hz.1, hz.2⟩
    have h6 : ∀ᶠ z' in 𝓝 z, z' ∈ O \ D := (hO.sdiff hD).mem_nhds hz
    refine hold.eq_of_eventuallyEq hchart h4 hz.1 (h6.mono fun z hz => ?_)
      (h6.mono fun z hz => hEE z hz) ?_
    · exact (hFO z (hOd hz.1)).symm.trans (hUD z ⟨hOU hz.1, hz.2⟩).1
    · obtain ⟨-, h8, -, h9⟩ := hst.mem_stillLines z h4.1
      obtain ⟨l, -, h10⟩ := (hvG _ h8 h9).self_of_nhds
      refine h.exists_leftMul_eq hs hμ hBd' (hOD z hz) (h6.mono fun z hz => ?_) (hv1 _ _) (l := l)
        ?_
      · rw [hst.eq_neck hμ hε.2 hBd' hk (hOd hz.1), ← hs.neck_eq _ (hOd hz.1)]
      · rw [(hUD z h4).2.self_of_nhds.1, ← h10]
        exact (hs.eventually_eq.filter_mono (nhds_le_nhdsSet (.inl (.inl h8)))).self_of_nhds.1
  have hf0 (s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1 ∪ Ioo (d - 1) d) : f (s, t) = 0 := by
    have h4 : (fun t => E.density s (E.curve (s, t)) t) =ᶠ[𝓝 t] fun _ => 1 :=
      eventually_of_mem ((isOpen_Ioo.union isOpen_Ioo).mem_nhds ht) fun t ht =>
        hs.density_eq_one h.isFlat hBd' ht s _
    rw [(hfE s t).2.2, h4.deriv_eq, deriv_const, zero_div]
  obtain ⟨hm₀, hm₁⟩ := N.contDiff_rate k hμ ⟨hε.1.le, hε.2⟩ hf hc (C := C) (C' := C')
    (fun t => ⟨(hcη t).1, (hcη t).2.1⟩) fun s hs t ht => ⟨hC (s, t) ⟨hs, ht⟩, hC' (s, t) ⟨hs, ht⟩⟩
  have hm₂ (z : ℂ) (hz : z ∈ O) : |(1 - 2 * ε) / μ * f (c ((1 - 2 * ε) * z.im), N.neckTime k z)| ≤
      (8 * K + d + 4 * C) / (4 * μ) := by
    refine (hm₁ z (Ioo_subset_Icc_self (hOd hz))).1.trans ?_
    rw [div_le_div_iff₀ hμ (by positivity)]
    nlinarith
  refine (hst.exists_isWalledStrip hμ ⟨hε.1.le, hε.2⟩ (by linarith) hk hκ.le (by linarith)
    (K' := 8 * K + d + 4 * C) (by linarith) (fun z hz z' hz' hzz => ?_)
    ((hold.congr fun z hz => ⟨(hUD z hz).1, rfl, rfl, rfl, rfl⟩).mono hUo subset_rfl (by linarith))
    ((hchart.congr fun z hz => ⟨hFO z (hOd hz), rfl, rfl, rfl, rfl⟩).mono hO subset_rfl
      (by linarith)) (fun z hz => ⟨hEE z hz, hAA z hz⟩)
    (fun z hz => mul_eq_zero_of_right _ (hf0 _ hz)) (fun s => ?_) hm₀ hM₃ hN₃ hS₃
      fun z hz => ?_).imp fun E₂ => .imp fun R₂ => .imp fun m₂ => .imp fun c₂ => .imp fun A₂ =>
        .imp fun A₂' => .imp fun Q₂ => .imp_right fun h4 z => ?_
  · have h7 : (F₂ z).1 = (F₂ z').1 := by rw [hzz]
    have h9 : (F₂ z).2 = (F₂ z').2 := by rw [hzz]
    simp only [F₂] at h7 h9
    rw [h7] at h9
    exact hst.isSurfaceChart.injOn (h8 ▸ hz) (h8 ▸ hz')
      (Prod.ext h7 ((Θ s₁).symm.injective ((Θ _).injective h9)))
  · have h4 : ∫ t in 0..d, (1 - 2 * ε) / μ * f (c ((1 - 2 * ε) * s), t) = 0 := by
      rw [intervalIntegral.integral_const_mul, hs.integral_eq_zero h.isFlat hBd' hf hfE, mul_zero]
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans h4
    have hr : ((μ * t - N.delay k) / (1 - 2 * ε) : ℂ) =
      ((μ * t - N.delay k) / (1 - 2 * ε) : ℝ) := by push_cast; rfl
    have h5 : N.neckTime k (edgeCoord (zeroSign k)
        ((μ * t - N.delay k) / (1 - 2 * ε) + s * I)) = t := by
      rw [neckTime_eq_iff hμ hε.2, edgeCoord_edgeCoord (by cases k <;> simp [zeroSign]), hr,
        add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    have h6 : (edgeCoord (zeroSign k) ((μ * t - N.delay k) / (1 - 2 * ε) + s * I)).im = s := by
      rw [hr, edgeCoord, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    simp only [h5, h6]
  · obtain ⟨h5, h6, h7, h9, -⟩ := h3 z hz
    refine ⟨hm₂ z hz, (hm₁ z (Ioo_subset_Icc_self (hOd hz))).2.trans ?_, h5.trans (by norm_num), ?_,
      h6.trans (by linarith), fun b => ?_⟩
    · have h12 : C' * min η₁ (κ / (4 * (|C'| + 1))) ≤ κ / 4 := by
        refine (mul_le_mul ((le_abs_self _).trans (lt_add_one _).le) (min_le_right _ _)
          (le_min hη₁.le (by positivity)) (by positivity)).trans_eq ?_
        field_simp
      rw [← mul_div_assoc, div_le_div_iff₀ hμ (by positivity)]
      have h13 : κ ≤ κ * (8 * K + d + 4 * C) := le_mul_of_one_le_right hκ.le (by linarith)
      nlinarith
    · have h10 := norm_sub_le_of_le h7 ((norm_real _).trans_le (h.isFlat.abs_sqrt_sub_one_le
        (c ((1 - 2 * ε) * z.im)) (E.curve (c ((1 - 2 * ε) * z.im), N.neckTime k z))
        (N.neckTime k z)))
      refine (le_of_eq (congrArg norm ?_)).trans (h10.trans (by norm_num))
      push_cast
      ring
    · refine (le_of_eq ?_).trans ((h9 b).trans (by gcongr; linarith))
      rw [(hfE _ _).2.2, ofReal_mul, ofReal_div, ofReal_div]
  · have h5 := h4 z
    split_ifs at h5 ⊢ with hz
    · obtain ⟨h6, h7, h8, h9, h14, h10⟩ := h5
      have hzO : z ∈ O := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h11 : (F₁ z).1 = (1 - 2 * ε) * z.im := congrArg Prod.fst (hFO z (hOd hzO))
      refine ⟨h6 ▸ hm₂ z hzO, h7, ?_⟩
      simp only [h11]
      intro hc1 hc2
      obtain ⟨h12, h15, h13⟩ := (h3 z hzO).2.2.2.2 (.inr ⟨hc1, hc2⟩)
      refine ⟨hFO z (hOd hzO), h6.trans (by rw [(hfE _ _).2.2, logDeriv_apply]), h7, fun b => ?_,
        fun b => ?_, fun b => ?_, fun b => ?_⟩
      · rw [h8, hFO z (hOd hzO)]
        exact (h13 b).2
      · simp [h9, h12]
      · simp [h14, h12, h15]
      · rw [h10, h6, (hfE _ _).2.2, h12, one_smul]
        refine (h13 b).1.trans ?_
        push_cast
        rfl
    · exact h5

end AlignedField

end SeibergWitten.HeegaardPlug
