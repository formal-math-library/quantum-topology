/-
Charge conjugation of configurations, gauge transformations and perturbations.
-/
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.SeibergWitten.Conjugate.Pointwise
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.SeibergWitten.Count

/-!
# Charge conjugation of configurations

The map `(ψ, a) ↦ (ψ, -a)` is an involution of the configurations of class `L²_1`.  It carries
the monopoles of the field `u` for `η` to those of `-u` for `-η`, and, with `γ ↦ conj γ` on gauge
transformations, gauge equivalent configurations to gauge equivalent ones.  The restricted
perturbations of `-u` are the negatives of those of `u`.

## Main results

* `SeibergWitten.exists_frameSobolevJets_conjugateJet`: conjugation on `L²_1`.
* `SeibergWitten.exists_equiv_configuration_conjugateJet`: the involution of configurations.
* `SeibergWitten.isMonopole_neg_field_iff`, `SeibergWitten.GaugeCarries.conjugate`,
  `SeibergWitten.gaugeEquivalent_neg_field_iff`, `SeibergWitten.isIrreducible_neg_field_iff`.
* `SeibergWitten.neg_mem_restrictedPerturbations_neg_field_iff`: the restricted perturbations.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- A continuous linear map acts on `L²_1`. -/
theorem exists_frameSobolevJets_clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : V →L[ℝ] W) (J : ↥(frameSobolevJets V he)) :
    ∃ J' : ↥(frameSobolevJets W he),
      ∀ᵐ x ∂frameVolume e, J'.1 x = (L (J.1 x).1, fun i => L ((J.1 x).2 i)) := by
  have hJ : MemLp (fun x => J.1 x) 2 (frameVolume e) := Lp.memLp J.1
  have hF : MemLp (fun x => (L (J.1 x).1, fun i => L ((J.1 x).2 i))) 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨L.comp_memLp' hJ.fst,
      memLp_pi_iff.mpr fun i => L.comp_memLp' (memLp_pi_iff.mp hJ.snd i)⟩
  exact ⟨sobolevJetOf he _ hF fun i => (J.2 i).clm_comp L, sobolevJetOf_ae he _ hF _⟩

/-- **Charge conjugation on `L²_1`.** -/
theorem exists_frameSobolevJets_conjugateJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (J : ↥(frameSobolevJets (ℍ[ℝ] × V) he)) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × V) he),
      ∀ᵐ x ∂frameVolume e, J'.1 x = conjugateJet (J.1 x) :=
  exists_frameSobolevJets_clm_comp (conjugateMap V) J

/-- **The involution of configurations.** -/
theorem exists_equiv_configuration_conjugateJet (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ R : Configuration he ≃ Configuration he,
      ∀ c, ∀ᵐ x ∂frameVolume e, (R c).1 x = conjugateJet (c.1 x) := by
  choose f hf using fun c : Configuration he => exists_frameSobolevJets_conjugateJet c
  have hff : ∀ c, f (f c) = c := fun c => by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hf (f c), hf c] with x h1 h2
    rw [h1, h2, conjugateJet_conjugateJet]
  exact ⟨Function.Involutive.toPerm f hff, hf⟩

/-- If `d` is the conjugate of `c` then `c` is that of `d`. -/
theorem ae_conjugateJet_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {c d : ↥(frameSobolevJets (ℍ[ℝ] × V) he)}
    (hd : ∀ᵐ x ∂frameVolume e, d.1 x = conjugateJet (c.1 x)) :
    ∀ᵐ x ∂frameVolume e, c.1 x = conjugateJet (d.1 x) := by
  filter_upwards [hd] with x hx
  rw [hx, conjugateJet_conjugateJet]

variable {c c' d d' : Configuration he}

/-- **Monopoles of the opposite field.** -/
theorem isMonopole_neg_field_iff (hd : ∀ᵐ x ∂frameVolume e, d.1 x = conjugateJet (c.1 x))
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsMonopole he (-u) (-η) d ↔ IsMonopole he u η c := by
  refine eventually_congr ?_
  filter_upwards [hd] with x hx
  rw [hx, seibergWittenAt_neg_field, conjugateMap_eq_zero_iff]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- A field and its opposite are smooth and without zeros together. -/
theorem contMDiff_ne_zero_neg_iff :
    (ContMDiff I I.tangent ∞ (fun x => (⟨x, (-u) x⟩ : TangentBundle I M)) ∧ ∀ x, (-u) x ≠ 0) ↔
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) := by
  have key : ∀ v : (x : M) → TangentSpace I x,
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ ∀ x, v x ≠ 0) →
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, (-v) x⟩ : TangentBundle I M)) ∧
        ∀ x, (-v) x ≠ 0) :=
    fun v hv => ⟨hv.1.neg_section, fun x => neg_ne_zero.2 (hv.2 x)⟩
  refine ⟨fun h => ?_, key u⟩
  simpa only [neg_neg] using key (-u) h

/-- The conjugate gauge transformation carries the conjugates. -/
theorem GaugeCarries.conjugate {γ : M → ℂ} (h : GaugeCarries he u γ c c')
    (hd : ∀ᵐ x ∂frameVolume e, d.1 x = conjugateJet (c.1 x))
    (hd' : ∀ᵐ x ∂frameVolume e, d'.1 x = conjugateJet (c'.1 x)) :
    GaugeCarries he (-u) (fun x => starRingEnd ℂ (γ x)) d d' := by
  obtain ⟨⟨hm, h1⟩, hu, dγ, hdγ, hx⟩ := h
  refine ⟨⟨hm.clm_comp Complex.conjCLE.toContinuousLinearMap,
      h1.mono fun x hx => by rwa [Complex.norm_conj]⟩, contMDiff_ne_zero_neg_iff.2 hu,
    fun i x => starRingEnd ℂ (dγ i x),
    fun i => (hdγ i).clm_comp Complex.conjCLE.toContinuousLinearMap, ?_⟩
  filter_upwards [hd, hd', hx] with x e1 e2 hx
  rw [e1, e2]
  refine ⟨?_, fun i => ?_⟩
  · simp only [conjugateJet, conjugateMap_apply, direction_opposite, Pi.neg_apply,
      spinorSMul_neg_vec, map_inv₀, Complex.conj_conj]
    exact hx.1
  · simp only [conjugateJet, conjugateMap_apply, Pi.neg_apply, hx.2 i, ← map_inv₀, ← map_mul,
      Complex.conj_im]
    ring

/-- Gauge equivalent configurations have gauge equivalent conjugates, and conversely. -/
theorem gaugeEquivalent_neg_field_iff (hd : ∀ᵐ x ∂frameVolume e, d.1 x = conjugateJet (c.1 x))
    (hd' : ∀ᵐ x ∂frameVolume e, d'.1 x = conjugateJet (c'.1 x)) :
    GaugeEquivalent he (-u) d d' ↔ GaugeEquivalent he u c c' := by
  refine ⟨fun ⟨γ, h⟩ => ?_, fun ⟨γ, h⟩ => ⟨_, h.conjugate hd hd'⟩⟩
  have h' := h.conjugate (ae_conjugateJet_symm hd) (ae_conjugateJet_symm hd')
  rw [neg_neg] at h'
  exact ⟨_, h'⟩

/-- The conjugate of an irreducible configuration is irreducible. -/
theorem IsIrreducible.conjugate (h : IsIrreducible he u c)
    (hd : ∀ᵐ x ∂frameVolume e, d.1 x = conjugateJet (c.1 x)) : IsIrreducible he (-u) d := by
  obtain ⟨hM, hu, h⟩ := h
  refine ⟨hM, contMDiff_ne_zero_neg_iff.2 hu, fun γ hγ => ?_⟩
  have h' := hγ.conjugate (ae_conjugateJet_symm hd) (ae_conjugateJet_symm hd)
  rw [neg_neg] at h'
  filter_upwards [h _ h'] with x hx
  simpa using congrArg (starRingEnd ℂ) hx

/-- **Irreducible configurations of the opposite field.** -/
theorem isIrreducible_neg_field_iff (hd : ∀ᵐ x ∂frameVolume e, d.1 x = conjugateJet (c.1 x)) :
    IsIrreducible he (-u) d ↔ IsIrreducible he u c := by
  refine ⟨fun h => ?_, fun h => h.conjugate hd⟩
  simpa only [neg_neg] using h.conjugate (ae_conjugateJet_symm hd)

/-- The negative of a closed two-form is closed. -/
theorem neg_mem_closedTwoForms {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : η ∈ closedTwoForms he k) : -η ∈ closedTwoForms he k := by
  refine ⟨fun i j => (h.1 i j).clm_comp (-ContinuousLinearMap.id ℝ ℝ), fun w hw hc => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 w hw hc
  simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, mul_neg, Finset.sum_neg_distrib]
  exact ⟨h1.neg, by rw [integral_neg, h2, neg_zero]⟩

/-- The negative of a restricted perturbation is one for the opposite field. -/
theorem neg_mem_restrictedPerturbations_neg_field {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : η ∈ restrictedPerturbations he u k) : -η ∈ restrictedPerturbations he (-u) k := by
  refine ⟨neg_mem_closedTwoForms h.1, fun ⟨a, ha⟩ => h.2 ?_⟩
  obtain ⟨b, hb⟩ := exists_frameSobolevJets_clm_comp (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) a
  refine ⟨b, ?_⟩
  filter_upwards [hb, ha] with x hx hx' i
  have hda : (fun j => (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) ((a.1 x).2 j)) = -(a.1 x).2 := rfl
  have h1 := curvature_neg_field he (-u) x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
  rw [neg_neg] at h1
  have h2 := hx' i
  simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply] at h2
  rw [hx, hda]
  simp only [neg_apply, ContinuousLinearMap.id_apply, h1]
  linarith

/-- **The restricted perturbations of the opposite field.** -/
theorem neg_mem_restrictedPerturbations_neg_field_iff {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    -η ∈ restrictedPerturbations he (-u) k ↔ η ∈ restrictedPerturbations he u k := by
  refine ⟨fun h => ?_, neg_mem_restrictedPerturbations_neg_field⟩
  simpa only [neg_neg] using neg_mem_restrictedPerturbations_neg_field h

end SeibergWitten
