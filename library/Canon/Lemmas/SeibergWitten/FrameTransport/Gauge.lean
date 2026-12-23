/-
Gauge transformations and irreducibility in the variables of another frame.
-/
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets
import Canon.SeibergWitten.Gauge

/-!
# Gauge transformations in two frames

Let `e'` be a second frame and `u'` a field whose direction in `e'` is that of `u` in `e`.  The
gauge group does not depend on the frame and commutes with the transport of configurations, which
keeps the spinor and reads the one-form in `e'`.  So gauge equivalence and irreducibility are
transported.

## Main results

* `SeibergWitten.gaugeCarries_iff_of_transportJet`: gauge transformations.
* `SeibergWitten.gaugeEquivalent_iff_of_transportJet`: gauge equivalence.
* `SeibergWitten.isIrreducible_iff_of_transportJet`: irreducibility.
-/

open MeasureTheory Set Quaternion Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {u u' : (x : M) → TangentSpace I x}

/-- The gauge group is the same for all frames. -/
theorem isGaugeTransformation_iff_frames (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (γ : M → ℂ) :
    IsGaugeTransformation he γ ↔ IsGaugeTransformation he' γ :=
  and_congr ⟨fun h => h.of_frames he he', fun h => h.of_frames he' he⟩
    ⟨fun h => (frameVolume_absolutelyContinuous_of_frames he he').ae_le h,
      fun h => (frameVolume_absolutelyContinuous_of_frames he' he).ae_le h⟩

omit [T2Space M] in
/-- The values of a transported configuration transport back. -/
theorem ae_transportJet_fst_swap (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {c : Configuration he} {c' : Configuration he'}
    (h : ∀ᵐ x ∂frameVolume e', c'.1 x = transportJet he e' x (c.1 x)) :
    ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (transportJet he' e x (c'.1 x)).1 := by
  filter_upwards [(frameVolume_absolutelyContinuous_of_frames he' he).ae_le h] with x hx
  rw [hx]
  refine Prod.ext rfl (funext fun m => ?_)
  simp only [transportJet, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, frameMatrix_mul_frameMatrix he he']
  simp

/-- A gauge image is carried to a gauge image. -/
theorem IsGaugeImage.transport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdir : direction he' u' = direction he u) {γ : M → ℂ}
    {c d : Configuration he} {c' d' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', (c'.1 x).1 = (transportJet he e' x (c.1 x)).1)
    (hd : ∀ᵐ x ∂frameVolume e', (d'.1 x).1 = (transportJet he e' x (d.1 x)).1)
    (h : IsGaugeImage he u γ c d) : IsGaugeImage he' u' γ c' d' := by
  obtain ⟨dγ, hdγ, hae⟩ := h
  refine ⟨fun i x => ∑ j, frameMatrix he e' x i j • dγ j x,
    fun i => IsWeakFrameDeriv.of_frames he he' hdγ i, ?_⟩
  filter_upwards [hc, hd, (frameVolume_absolutelyContinuous_of_frames he he').ae_le hae]
    with x hx hy hae
  refine ⟨?_, fun i => ?_⟩
  · rw [hx, hy, hdir]
    exact hae.1
  · rw [hx, hy]
    simp only [transportJet, hae.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm,
      Complex.im_sum, Complex.smul_im, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Gauge transformations carry transported configurations alike.** -/
theorem gaugeCarries_iff_of_transportJet (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u) (γ : M → ℂ)
    {c d : Configuration he} {c' d' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = transportJet he e' x (c.1 x))
    (hd : ∀ᵐ x ∂frameVolume e', d'.1 x = transportJet he e' x (d.1 x)) :
    GaugeCarries he u γ c d ↔ GaugeCarries he' u' γ c' d' :=
  and_congr (isGaugeTransformation_iff_frames he he' γ) (and_congr (iff_of_true hu hu')
    ⟨IsGaugeImage.transport he he' hdir (hc.mono fun _ h => congrArg Prod.fst h)
        (hd.mono fun _ h => congrArg Prod.fst h),
      IsGaugeImage.transport he' he hdir.symm (ae_transportJet_fst_swap he he' hc)
        (ae_transportJet_fst_swap he he' hd)⟩)

/-- **Gauge equivalence is transported.** -/
theorem gaugeEquivalent_iff_of_transportJet (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u)
    {c d : Configuration he} {c' d' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = transportJet he e' x (c.1 x))
    (hd : ∀ᵐ x ∂frameVolume e', d'.1 x = transportJet he e' x (d.1 x)) :
    GaugeEquivalent he u c d ↔ GaugeEquivalent he' u' c' d' :=
  exists_congr fun γ => gaugeCarries_iff_of_transportJet he he' hu hu' hdir γ hc hd

/-- **Irreducibility is transported.** -/
theorem isIrreducible_iff_of_transportJet (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u) {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = transportJet he e' x (c.1 x)) :
    IsIrreducible he u c ↔ IsIrreducible he' u' c' :=
  and_congr Iff.rfl (and_congr (iff_of_true hu hu') (forall_congr' fun γ => imp_congr
    (gaugeCarries_iff_of_transportJet he he' hu hu' hdir γ hc hc)
    ⟨fun h => (frameVolume_absolutelyContinuous_of_frames he he').ae_le h,
      fun h => (frameVolume_absolutelyContinuous_of_frames he' he).ae_le h⟩))

end SeibergWitten
