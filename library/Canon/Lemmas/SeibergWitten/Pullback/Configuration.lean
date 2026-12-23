/-
Configurations, gauge transformations and perturbations pulled back by a diffeomorphism.
-/
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Pointwise
import Canon.SeibergWitten.Count
import Canon.Lemmas.SeibergWitten.Pullback.Configuration.Core

/-!
# The frame model pulled back by a diffeomorphism

Let the differential of a diffeomorphism `F : N → M` carry the frame `e'` and the field `u'` to
the frame `e` and the field `u`, and let `η'` have in `e'` the components of `η` in `e`.  Then
composition with `F` carries the monopoles, gauge orbits and perturbations of `(e, u, η)` to those
of `(e', u', η')`.  Nothing is asked of the ends of the manifolds.

## Main results

* `SeibergWitten.restrictedPerturbations_iff_of_diffeomorph`: the perturbations.
* `SeibergWitten.isMonopole_iff_of_diffeomorph`: monopoles.
* `SeibergWitten.gaugeEquivalent_iff_of_diffeomorph`: gauge equivalence.
* `SeibergWitten.isIrreducible_iff_of_diffeomorph`: irreducibility.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I' N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {F : N ≃ₘ^∞⟮I', I⟯ M}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] in
/-- The inverse carries the second form to the first. -/
theorem form_symm_of_diffeomorph
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) (y : M)
    (i j : Fin 3) :
    η y ![e i y, e j y] =
      η' (F.symm y) ![e' i (F.symm y), e' j (F.symm y)] := by
  rw [hη, F.apply_symm_apply]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
/-- The equations correspond. -/
theorem seibergWittenAt_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) (x : N)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he' u' η' x J = seibergWittenAt he u η (F x) J :=
  Cylinder.seibergWittenAt_of_identification (isFrameIdentification_of_diffeomorph hF) hu₀
    (fun y _ => direction_eq_of_diffeomorph hF hu y) (mem_univ x) (fun k => hη x (k + 1) (k + 2)) J

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
/-- The curvatures correspond. -/
theorem curvature_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (x : N) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    curvature he' u' x a da (k + 1) (k + 2) = curvature he u (F x) a da (k + 1) (k + 2) := by
  have h := congrFun (congrArg Prod.snd (seibergWittenAt_of_diffeomorph (he := he) (he' := he')
    (η := 0) (η' := 0) hF hu hu₀ (fun _ _ _ => rfl) x ((0, a), fun i => (0, da i)))) k
  have h0 : ∀ n v, quadratic n 0 v = 0 := fun n v => by
    simp [quadratic, spinorInner, clifford, Complex.ext_iff]
  simp only [seibergWittenAt, h0] at h
  simpa using h

omit [SigmaCompactSpace M] in
/-- Closed forms are carried to closed forms. -/
theorem mem_closedTwoForms_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) {k : ℕ}
    (h : η ∈ closedTwoForms he k) : η' ∈ closedTwoForms he' k := by
  obtain ⟨hk, hcl⟩ := h
  refine ⟨fun i j => ?_, fun w hw hc => ?_⟩
  · rw [show (fun x => η' x ![e' i x, e' j x]) = (fun y => η y ![e i y, e j y]) ∘ F from
      funext fun x => hη x i j]
    exact memFrameL2Sobolev_comp_diffeomorph hF k (hk i j)
  have hus : ContMDiff I 𝓘(ℝ) ∞ (w ∘ F.symm) := hw.comp F.symm.contMDiff
  obtain ⟨h1, h2⟩ := hcl _ hus (hc.comp_homeomorph F.symm.toHomeomorph)
  have hj := isFrameIdentification_of_diffeomorph hF
  have e1 : (fun y => ∑ i : Fin 3, frameDeriv e i (w ∘ F.symm) y *
      η y ![e (i + 1) y, e (i + 2) y]) ∘ F =
      fun x => ∑ i : Fin 3, frameDeriv e' i w x * η' x ![e' (i + 1) x, e' (i + 2) x] := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hj.frameDeriv_comp (mem_univ x) i (hus.mdifferentiableAt (by simp) (x := F x))
    have hw' : (w ∘ F.symm) ∘ F = w := funext fun y => congrArg w (F.symm_apply_apply y)
    rw [show (w ∘ F.symm) ∘ (F.toHomeomorph.toOpenPartialHomeomorph : N → M) = w from hw'] at h
    rw [hη, h]
    rfl
  have hmp := measurePreserving_of_diffeomorph hF
  have hemb : MeasurableEmbedding F := F.toHomeomorph.measurableEmbedding
  refine ⟨e1 ▸ (hmp.integrable_comp_emb hemb).2 h1, ?_⟩
  rw [← hmp.integral_comp hemb] at h2
  rw [← e1]
  exact h2

/-- **Closed forms correspond.** -/
theorem closedTwoForms_iff_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) {k : ℕ} :
    η' ∈ closedTwoForms he' k ↔ η ∈ closedTwoForms he k :=
  ⟨mem_closedTwoForms_of_diffeomorph (he := he') (he' := he) (F := F.symm)
      (mfderiv_symm_of_diffeomorph hF) (form_symm_of_diffeomorph hη),
    mem_closedTwoForms_of_diffeomorph hF hη⟩

/-- A flat gauge field is carried to a flat gauge field. -/
theorem exists_flat_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)])
    (h : ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) :
    ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he'), ∀ᵐ x ∂frameVolume e', ∀ i : Fin 3,
      curvature he' u' x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η' x ![e' (i + 1) x, e' (i + 2) x] = 0 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨R, hR⟩ := exists_sobolevJetsEquiv_of_diffeomorph (he := he) (he' := he')
    (V := Fin 3 → ℝ) hF
  refine ⟨R a, ?_⟩
  filter_upwards [hR a, ae_comp_diffeomorph hF ha] with x hx hx' i
  rw [hx, curvature_of_diffeomorph hF hu hu₀, hη]
  exact hx' i

/-- **Restricted perturbations correspond.** -/
theorem restrictedPerturbations_iff_of_diffeomorph
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) {k : ℕ} :
    η' ∈ restrictedPerturbations he' u' k ↔ η ∈ restrictedPerturbations he u k := by
  refine and_congr (closedTwoForms_iff_of_diffeomorph hF hη)
    (not_congr ⟨fun h => ?_, exists_flat_of_diffeomorph hF hu hu₀ hη⟩)
  exact exists_flat_of_diffeomorph (he := he') (he' := he) (F := F.symm)
    (mfderiv_symm_of_diffeomorph hF) (field_symm_of_diffeomorph hF hu)
    ((contMDiff_ne_zero_iff_of_diffeomorph hF hu).2 hu₀) (form_symm_of_diffeomorph hη) h

section Configuration

variable {c c₁ : Configuration he} {c' c₁' : Configuration he'}

omit [SigmaCompactSpace M] in
/-- **Monopoles correspond.** -/
theorem isMonopole_iff_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)])
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = c.1 (F x)) :
    IsMonopole he' u' η' c' ↔ IsMonopole he u η c :=
  (eventually_congr (hc.mono fun x hx => by
    rw [hx, seibergWittenAt_of_diffeomorph hF hu hu₀ hη])).trans
    (ae_comp_diffeomorph_iff hF (p := fun y => seibergWittenAt he u η y (c.1 y) = 0))

/-- Gauge transformations correspond. -/
theorem isGaugeTransformation_comp_diffeomorph_iff
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) {γ : M → ℂ} :
    IsGaugeTransformation he' (γ ∘ F) ↔ IsGaugeTransformation he γ :=
  and_congr (memFrameL2Sobolev_comp_diffeomorph_iff hF)
    (ae_comp_diffeomorph_iff hF (p := fun y => ‖γ y‖ = 1))

omit [SigmaCompactSpace M] in
/-- A gauge image is carried to a gauge image. -/
theorem isGaugeImage_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = c.1 (F x))
    (hc₁ : ∀ᵐ x ∂frameVolume e', c₁'.1 x = c₁.1 (F x)) {γ : M → ℂ}
    (h : IsGaugeImage he u γ c c₁) : IsGaugeImage he' u' (γ ∘ F) c' c₁' := by
  obtain ⟨dγ, hd, hae⟩ := h
  refine ⟨fun i => dγ i ∘ F, fun i => isWeakFrameDeriv_comp_diffeomorph hF (hd i), ?_⟩
  filter_upwards [hc, hc₁, ae_comp_diffeomorph hF hae] with x hx hx₁ hae'
  simpa [hx, hx₁, direction_eq_of_diffeomorph (he := he) (he' := he') hF hu x] using hae'

/-- The gauge action corresponds. -/
theorem gaugeCarries_comp_diffeomorph_iff (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = c.1 (F x))
    (hc₁ : ∀ᵐ x ∂frameVolume e', c₁'.1 x = c₁.1 (F x)) {γ : M → ℂ} :
    GaugeCarries he' u' (γ ∘ F) c' c₁' ↔ GaugeCarries he u γ c c₁ := by
  have hF' := mfderiv_symm_of_diffeomorph hF
  have hback : ∀ {d : Configuration he} {d' : Configuration he'},
      (∀ᵐ x ∂frameVolume e', d'.1 x = d.1 (F x)) →
        ∀ᵐ y ∂frameVolume e, d.1 y = d'.1 (F.symm y) := fun h =>
    (ae_comp_diffeomorph hF' h).mono fun y hy => by rw [hy, F.apply_symm_apply]
  refine and_congr (isGaugeTransformation_comp_diffeomorph_iff hF)
    (and_congr (contMDiff_ne_zero_iff_of_diffeomorph hF hu)
      ⟨fun h => ?_, isGaugeImage_of_diffeomorph hF hu hc hc₁⟩)
  have h' := isGaugeImage_of_diffeomorph hF' (field_symm_of_diffeomorph hF hu) (hback hc)
    (hback hc₁) h
  simpa [Function.comp_def] using h'

/-- **Gauge equivalence corresponds.** -/
theorem gaugeEquivalent_iff_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = c.1 (F x))
    (hc₁ : ∀ᵐ x ∂frameVolume e', c₁'.1 x = c₁.1 (F x)) :
    GaugeEquivalent he' u' c' c₁' ↔ GaugeEquivalent he u c c₁ := by
  refine ⟨fun ⟨γ, hγ⟩ => ⟨γ ∘ F.symm, (gaugeCarries_comp_diffeomorph_iff hF hu hc hc₁).1 ?_⟩,
    fun ⟨γ, hγ⟩ => ⟨γ ∘ F, (gaugeCarries_comp_diffeomorph_iff hF hu hc hc₁).2 hγ⟩⟩
  simpa [Function.comp_def] using hγ

/-- **Irreducibility corresponds.** -/
theorem isIrreducible_iff_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = c.1 (F x)) :
    IsIrreducible he' u' c' ↔ IsIrreducible he u c := by
  refine and_congr ⟨fun _ => F.toHomeomorph.compactSpace, fun _ => F.symm.toHomeomorph.compactSpace⟩
    (and_congr (contMDiff_ne_zero_iff_of_diffeomorph hF hu)
      ⟨fun h γ hγ => ?_, fun h γ hγ => ?_⟩)
  · exact (ae_comp_diffeomorph_iff hF (p := fun y => γ y = 1)).1
      (h _ ((gaugeCarries_comp_diffeomorph_iff hF hu hc hc).2 hγ))
  · have hγ' : GaugeCarries he' u' ((γ ∘ F.symm) ∘ F) c' c' := by
      simpa [Function.comp_def] using hγ
    have h' := ae_comp_diffeomorph hF (h _ ((gaugeCarries_comp_diffeomorph_iff hF hu hc hc).1 hγ'))
    simpa [Function.comp_def] using h'

end Configuration

end SeibergWitten
