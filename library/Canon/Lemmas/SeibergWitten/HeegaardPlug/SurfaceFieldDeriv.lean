/-
The derivatives of guided fields along the surfaces of discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFieldDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckFieldDeriv

/-!
# The derivatives of guided fields along the surface of a disc

Let fields `G s` with a parameter follow a holomorphic disc, over an aligned field `N` with handles
of the scale `μ`. The surface of the disc consists of the disc in the pages, the curves in the necks
behind the pages and the axes of the handles. Along it the covariant derivatives of `G s` are at
most `K' / μ`, and the derivative with respect to the parameter is bounded. The bound `K'` serves
for all such fields over the same pages. An interval of the axes, over which the handles are raised,
is left out.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.exists_norm_deriv_line_le`: the speed in the necks.
* `SeibergWitten.HeegaardPlug.PlugField.exists_norm_fieldDeriv_surface_le`: the derivatives along
  the surface.
-/

open Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {w d δ K : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- **The speed of guided fields** along the surface of a disc, in the necks behind the pages. -/
theorem Handle.exists_norm_deriv_line_le (H : Handle w d) (hw : 0 < w) (hd : 2 < d)
    (hδ : 0 < δ)
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z))
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) : ∃ R μ₀ : ℝ, 0 < μ₀ ∧
      ∀ {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
        {H' : Handle w d} {ε μ B K κ ℓ η : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
        {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
        {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ},
        H'.stretch = H.stretch → 0 < μ → μ ≤ μ₀ → N.IsGuided K κ ℓ η q G ξ V →
        ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ t ∈ Ico 0 (N.delay j),
          ‖imQ (deriv (fun r => (G r).field (N.line j (ξ j (s, t), t))) s)‖ ≤ R * K := by
  choose R hR h1 using fun j => (hν j).exists_turnSq_stripTurn_le (hP j) hw hδ hd H
  obtain ⟨R₀, hR₀⟩ := Finite.exists_le R
  obtain ⟨μ₀, hμ₀, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_all.2 h1)
  refine ⟨R₀, μ₀, hμ₀, ?_⟩
  intro thin T L F A H' ε μ B K κ ℓ η N q G ξ V hS hμ hμμ h j s t ht
  have hh : N.height j = neckHeight H.stretch μ (N.delay j) := by rw [AlignedField.height, hS]
  have hh0 : 0 < N.height j t := hh ▸ neckHeight_pos H.stretch_pos hμ.ne' _
  have h3 : |(ξ j (s, t)).im| ≤ K * μ * N.height j t := le_of_add_le_of_nonneg_left
    ((h.isGuide j).norm_curve_le s t ht).1 (abs_nonneg _)
  have hK : 0 ≤ K :=
    nonneg_of_mul_nonneg_left (mul_assoc K μ _ ▸ (abs_nonneg _).trans h3) (mul_pos hμ hh0)
  obtain rfl | h0 := eq_or_lt_of_le ht.1
  · have h4 := (h.eventually_field_eq_line hμ (h.curve_mem j hμ s ht).2 fun h4 =>
      absurd h4.1 (not_le.2 (by positivity))).self_of_nhds
    simp only [h4, deriv_const]
    rw [← imQCLM_apply, map_zero, norm_zero]
    exact mul_nonneg ((hR j).trans (hR₀ j)) hK
  · set p : ℂ × ℝ := (ξ j (s, t), t)
    have hp : p ∈ guideStrip (η / 2) (N.delay j) (N.height j) :=
      ⟨⟨h0, ht.2⟩, h3.trans_lt (mul_lt_mul_of_pos_right (by linarith [h.mul_lt]) hh0)⟩
    obtain ⟨v, hv, hv'⟩ := h.hasDerivAt_field ⟨hp.1, (h.curve_mem j hμ s ht).1⟩ s
    have h4 := (h.isGuide j).stripNorm_fderiv_le s p hp 1 0
    have h5 : |p.1.im| ≤ δ / 2 := by
      have h6 : |(2 * p.1).im| = 2 * |p.1.im| := by simp [abs_mul]
      have h5 := (h.mem_lineDomain j (2 * p.1, t) hp.1 (by
        rw [h6]
        linarith [hp.2.le])).2.trans_le (mul_exp_max_le hδ.le hμ _)
      linarith
    have h6 := h2 ⟨hμ, hμμ⟩ j (N.delay j)
      ⟨(N.isNeck hδ j).le, hS ▸ (N.isNeck hδ j).turn_eq⟩ p hp.1 h5 (fderiv ℝ (V j) (s, p) (1, 0))
    have h0 : 0 ≤ stripNorm (N.height j t) (fderiv ℝ (V j) (s, p) (1, 0)) := by
      unfold stripNorm
      positivity
    have h7 : ‖imQ v‖ ≤ R j * stripNorm (N.height j t) (fderiv ℝ (V j) (s, p) (1, 0)) := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (hR j) h0) |>.2
      rw [LargeField.norm_imQ_sq, hv', hh]
      exact hh ▸ h6
    have h8 : stripNorm (N.height j t) 0 = 0 := by simp [stripNorm]
    rw [abs_one, mul_one, show p.2 = t from rfl, h8, mul_zero, add_zero] at h4
    rw [hv.deriv]
    exact h7.trans (mul_le_mul (hR₀ j) h4 h0 ((hR j).trans (hR₀ j)))

variable {thin : Set (S × ℝ)} {T L ε : ℝ} {A : Set M}

/-- **The derivatives of guided fields** along the surface of a disc, off the barriers. -/
theorem PlugField.exists_norm_fieldDeriv_surface_le [CompactSpace M]
    (F : PlugField o ι a b c thin T L) (H : Handle w d) (hw : 0 < w) (hd : 2 < d) (hδ : 0 < δ)
    (hK : 0 ≤ K)
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z))
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (hA : IsClosed A) (hε : 0 < ε)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) :
    ∃ K' μ₀ : ℝ, 0 < μ₀ ∧ ∀ {H' : Handle w d} {μ B κ ℓ η a₁ b₁ : ℝ}
      {N : AlignedField F A H' P ν ε δ μ B} {q : ℂ → SymmetricProductSpace S g}
      {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
      {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ},
      H.IsRaised H' a₁ b₁ → 0 < μ → μ ≤ μ₀ → H.radius 0 < B → 0 < ℓ → N.IsGuided K κ ℓ η q G ξ V →
        ∀ p ∈ N.surface q ξ,
          (∀ j, ∀ r ∈ Icc a₁ b₁, N.handle j (spacePoint (r, 0)) ≠ p.2) →
            (∀ i, ‖imQ (fieldDeriv N.isFrame (G p.1).field p.2 i)‖ ≤ K' / μ) ∧
              ‖imQ (deriv (fun t => (G t).field p.2) p.1)‖ ≤ K' := by
  obtain ⟨K₁, μ₁, hμ₁, h1⟩ := H.exists_norm_fieldDeriv_line_le (o := o) (ι := ι) (a := a) (b := b)
    (c := c) hw (by linarith) hδ hK hP hν
  obtain ⟨K₂, μ₂, hμ₂, h2⟩ := H.exists_norm_deriv_line_le (o := o) (ι := ι) (a := a) (b := b)
    (c := c) hw hd hδ hP hν
  obtain ⟨K₃, h3⟩ := H.exists_norm_fieldDeriv_le (o := o) (ι := ι) (a := a) (b := b) (c := c)
    (H.radius 0)
  choose K₄ h4 using fun i => isCompact_univ.exists_bound_of_continuousOn
    (imQCLM.continuous.comp (continuous_fieldDeriv (he := F.isFrame) F.contMDiff i)).continuousOn
  refine ⟨|K₁| + |K₂ * K| + |K₃| + ∑ i, |K₄ i|, min (min μ₁ μ₂) 1, by positivity, ?_⟩
  intro H' μ B κ ℓ η a₁ b₁ N q G ξ V hH hμ hμμ hB hℓ hG p hp hpb
  have h0 : 0 ≤ ∑ i, |K₄ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hline (j : Fin g ⊕ Fin g) (t : ℝ) (ht : t ∈ Ico 0 (N.delay j))
      (hpt : N.line j (ξ j (p.1, t), t) = p.2) :
      (∀ i, ‖imQ (fieldDeriv N.isFrame (G p.1).field p.2 i)‖ ≤
        (|K₁| + |K₂ * K| + |K₃| + ∑ i, |K₄ i|) / μ) ∧
        ‖imQ (deriv (fun t => (G t).field p.2) p.1)‖ ≤
          |K₁| + |K₂ * K| + |K₃| + ∑ i, |K₄ i| := by
    rw [← hpt]
    refine ⟨fun i => (h1 hH.stretch_eq hμ (hμμ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      hℓ hG j p.1 t ht i).trans ?_, (h2 hH.stretch_eq hμ (hμμ.trans ((min_le_left _ _).trans
        (min_le_right _ _))) hG j p.1 t ht).trans ?_⟩
    · gcongr
      linarith [le_abs_self K₁, abs_nonneg (K₂ * K), abs_nonneg K₃]
    · linarith [le_abs_self (K₂ * K), abs_nonneg K₁, abs_nonneg K₃]
  have hB' : H'.radius 0 < B := hH.radius_eq ▸ hB
  have hstill (h5 : ∀ᶠ y in 𝓝 p.2, ∀ s, (G s).field y = N.field y)
      (h6 : ∀ i, ‖imQ (fieldDeriv N.isFrame N.field p.2 i)‖ ≤ (|K₃| + ∑ i, |K₄ i|) / μ) :
      (∀ i, ‖imQ (fieldDeriv N.isFrame (G p.1).field p.2 i)‖ ≤
        (|K₁| + |K₂ * K| + |K₃| + ∑ i, |K₄ i|) / μ) ∧
        ‖imQ (deriv (fun t => (G t).field p.2) p.1)‖ ≤
          |K₁| + |K₂ * K| + |K₃| + ∑ i, |K₄ i| := by
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 h5
    refine ⟨fun i => ?_, ?_⟩
    · rw [fieldDeriv_congr (he := N.isFrame) hUo (fun x hx => ⟨hU x hx p.1, fun _ => rfl⟩) hpU i]
      refine (h6 i).trans ?_
      gcongr
      linarith [abs_nonneg K₁, abs_nonneg (K₂ * K)]
    · simp only [hU p.2 hpU, deriv_const]
      rw [← imQCLM_apply, map_zero, norm_zero]
      positivity
  obtain (⟨ζ, hζ, p', hp', hpc, rfl⟩ | ⟨j, t, ht, hpt⟩) | ⟨j, r, hr, hpr⟩ := hp
  · by_cases h5 : ζ.re = ε ∨ ζ.re = 1 - ε
    · obtain ⟨i, h6⟩ := hG.exists_line_eq_edge hμ hℓ (by linarith) hp' h5
      exact hline i 0 ⟨le_rfl, N.delay_pos hμ (by linarith) i⟩ (by rw [h6])
    · rw [not_or] at h5
      have h6 : F.page (p', 2 - ζ.re) ∉ A := hF _ (PlugField.mem_page_source_of_mem_Ioo hpc
        ⟨by linarith [hζ.2], by linarith [hζ.1]⟩)
          ⟨by linarith [lt_of_le_of_ne hζ.2 h5.2], by linarith [lt_of_le_of_ne hζ.1 (Ne.symm h5.1)]⟩
      refine hstill (hG.eventually_field_eq_of_notMem hμ h6) fun i => ?_
      have h7 := fieldDeriv_congr (he := F.isFrame) (he' := N.isFrame) hA.isOpen_compl (fun x hx =>
        ⟨(N.field_eq_of_notMem hA hB' hx).1, N.frame_eq x hx⟩) h6 i
      change ‖imQ (fieldDeriv N.isFrame N.field (F.page (p', 2 - ζ.re)) i)‖ ≤ _
      rw [h7, le_div_iff₀ hμ]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hμμ.trans (min_le_right _ _))).trans
        ((h4 i _ trivial).trans ((le_abs_self _).trans ?_))
      exact (Finset.single_le_sum (f := fun i => |K₄ i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))
  · exact hline j t ht hpt
  · refine hstill (hpr ▸ hG.eventually_field_eq_axis hμ hB' j hr) fun i => ?_
    have h5 := AlignedField.axis_mem_closedBall hr
    have h6 : spacePoint ((r : ℂ), 0) 0 ∉ Icc a₁ b₁ := fun h6 =>
      hpb j r (by simpa [spacePoint] using h6) hpr
    rw [← hpr]
    refine (h3 N hH hμ j _ ⟨closedBall_subset_ball hB' h5, hH.radius_eq ▸ h5⟩ h6 i).trans ?_
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_right h0)

end SeibergWitten.HeegaardPlug
