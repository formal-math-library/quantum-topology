/-
Fields of linear maps between functions of class `L²_1` of two frames.
-/
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linear fields between jets of two frames

A smooth field of linear maps carries functions of class `L²_1` of one frame to those of another,
boundedly.  If it is invertible at every point, this is a bijection.

## Main definitions and results

* `SeibergWitten.jetTransportAt`: the map on jets at a point.
* `SeibergWitten.exists_jetTransport`: the bounded map.
* `SeibergWitten.exists_jetTransportEquiv`: the bijection.
* `SeibergWitten.exists_lpTransportEquiv`: the bijection on square integrable functions.
-/

open MeasureTheory Set Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The jet in `e'` of the function `B v`, given the jet of `v` in `e`. -/
def jetTransportAt (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace I x) (B : M → V →L[ℝ] W) (x : M)
    (J : V × (Fin 3 → V)) : W × (Fin 3 → W) :=
  (B x J.1, fun i =>
    B x (∑ k, frameMatrix he e' x i k • J.2 k) + frameDeriv e' i B x J.1)

/-- The point at `θ` of the segment between two linear maps. -/
def mapSegment (θ : ℝ) (T₀ T₁ : V →L[ℝ] W) : V →L[ℝ] W :=
  (1 - θ) • T₀ + θ • T₁

omit [IsManifold I ∞ M] in
/-- The segment between two smooth fields of maps is smooth. -/
theorem contMDiff_mapSegment {B₀ B₁ : M → V →L[ℝ] W} (h₀ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B₀)
    (h₁ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B₁) (θ : ℝ) :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x => mapSegment θ (B₀ x) (B₁ x) :=
  ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := 1 - θ)).smul h₀).add
    ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := θ)).smul h₁)

theorem mapSegment_apply (θ : ℝ) (T₀ T₁ : V →L[ℝ] W) (v : V) :
    mapSegment θ T₀ T₁ v = (1 - θ) • T₀ v + θ • T₁ v := rfl

@[simp]
theorem mapSegment_zero (T₀ T₁ : V →L[ℝ] W) : mapSegment 0 T₀ T₁ = T₀ := by simp [mapSegment]

@[simp]
theorem mapSegment_one (T₀ T₁ : V →L[ℝ] W) : mapSegment 1 T₀ T₁ = T₁ := by simp [mapSegment]

/-- The segment is continuous. -/
theorem continuous_mapSegment (T₀ T₁ : V →L[ℝ] W) : Continuous fun θ => mapSegment θ T₀ T₁ :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [IsManifold I ∞ M] in
/-- The inverse of a smooth field of invertible maps is smooth. -/
theorem exists_contMDiff_inverse {B : M → V →L[ℝ] V} (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ B)
    (hinj : ∀ x, Function.Injective (B x)) :
    ∃ B' : M → V →L[ℝ] V, ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ B' ∧
      ∀ x v, B' x (B x v) = v ∧ B x (B' x v) = v := by
  have hu : ∀ x, IsUnit (B x) := fun x => by
    let L : V ≃L[ℝ] V :=
      (LinearEquiv.ofInjectiveEndo (B x : V →ₗ[ℝ] V) (hinj x)).toContinuousLinearEquiv
    exact ⟨⟨B x, (L.symm : V →L[ℝ] V), ContinuousLinearMap.ext fun v => L.apply_symm_apply v,
      ContinuousLinearMap.ext fun v => L.symm_apply_apply v⟩, rfl⟩
  refine ⟨fun x => Ring.inverse (B x), fun x => ?_, fun x v => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hu x
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (B x) := hb ▸ contDiffAt_ringInverse ℝ b
    exact h1.comp_contMDiffAt (hB x)
  · exact congrArg (fun T : V →L[ℝ] V => T v) (Ring.inverse_mul_cancel _ (hu x))
  · exact congrArg (fun T : V →L[ℝ] V => T v) (Ring.mul_inverse_cancel _ (hu x))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- The volume of a second frame is at most a multiple of that of the first. -/
theorem exists_frameVolume_le_smul (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ∃ C : ℝ≥0, frameVolume e' ≤ C • frameVolume e := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, frameRatio he e' x ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_range (contMDiff_frameRatio he he').continuous).bddAbove
    exact ⟨R, fun x => hR ⟨x, rfl⟩⟩
  refine ⟨R.toNNReal, ?_⟩
  rw [frameVolume_eq_withDensity_frameRatio he he']
  refine (withDensity_mono (g := fun _ => (R.toNNReal : ℝ≥0∞)) (ae_of_all _ fun x => ?_)).trans
    (le_of_eq ?_)
  · exact ENNReal.ofReal_le_ofReal (hR x)
  · rw [withDensity_const]
    rfl

/-- **A smooth field of linear maps between the jets of two frames.** -/
theorem exists_jetTransport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {B : M → V →L[ℝ] W}
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B) :
    ∃ T : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets W he'),
      ∀ J, ∀ᵐ x ∂frameVolume e', (T J).1 x = jetTransportAt he e' B x (J.1 x) := by
  let ev : ∀ x, V × (Fin 3 → V) →L[ℝ] W × (Fin 3 → W) := fun x =>
    ((B x) ∘L .fst ℝ V (Fin 3 → V)).prod (ContinuousLinearMap.pi fun i =>
      B x ∘L (∑ k, frameMatrix he e' x i k • (.proj k ∘L .snd ℝ V (Fin 3 → V)))
        + frameDeriv e' i B x ∘L .fst ℝ V (Fin 3 → V))
  have hev : ∀ x J, ev x J = jetTransportAt he e' B x J := fun x J => by
    refine Prod.ext rfl (funext fun i => ?_)
    simp [ev, jetTransportAt]
  have hd : ∀ i, Continuous (frameDeriv e' i B) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he' i).continuous hB
      (m := ∞) (by exact_mod_cast le_top)
  have hA : ∀ i k, Continuous fun x => frameMatrix he e' x i k := fun i k =>
    (contMDiff_frameMatrix he he' i k).continuous
  have hevc : Continuous ev := continuous_toContinuousLinearMap fun J => by
    have h : (fun x => ev x J) = fun x => jetTransportAt he e' B x J := funext fun x => hev x J
    show Continuous fun x => ev x J
    rw [h]
    simp only [jetTransportAt]
    exact (hB.continuous.clm_apply continuous_const).prodMk (continuous_pi fun i =>
      (hB.continuous.clm_apply (continuous_finsetSum _ fun k _ =>
        (hA i k).smul continuous_const)).add ((hd i).clm_apply continuous_const))
  obtain ⟨C, hC⟩ := exists_frameVolume_le_smul he he'
  obtain ⟨T, hT⟩ := exists_transportLp hC hevc
  have hmem : ∀ J : ↥(frameSobolevJets V he), T J.1 ∈ frameSobolevJets W he' := fun J i => by
    have hm : MemLp (fun x => (J.1 x).1) 2 (frameVolume e) := (Lp.memLp J.1).fst
    have hloc : LocallyIntegrable (fun x => (J.1 x).1) (frameVolume e') :=
      have := isLocallyFiniteMeasure_frameVolume he'
      (hm.of_measure_le_smul (c := (C : ℝ≥0∞)) ENNReal.coe_ne_top hC).locallyIntegrable one_le_two
    refine ((IsWeakFrameDeriv.of_frames he he' (g := fun k x => (J.1 x).2 k) J.2 i).bilin_left
      (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hB hloc).congr ?_ ?_
    all_goals filter_upwards [hT J.1] with x hx
    all_goals rw [hx, hev]
    all_goals simp [jetTransportAt]
  exact ⟨(T.comp (frameSobolevJets V he).subtypeL).codRestrict _ hmem, fun J => by
    filter_upwards [hT J.1] with x hx
    exact hx.trans (hev x _)⟩

/-- **An invertible field gives a bijection of jets.** -/
theorem exists_jetTransportEquiv (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {B : M → V →L[ℝ] V}
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ B) (hinj : ∀ x, Function.Injective (B x)) :
    ∃ T : ↥(frameSobolevJets V he) ≃L[ℝ] ↥(frameSobolevJets V he'),
      ∀ J, ∀ᵐ x ∂frameVolume e', (T J).1 x = jetTransportAt he e' B x (J.1 x) := by
  obtain ⟨B', hB', hinv⟩ := exists_contMDiff_inverse hB hinj
  obtain ⟨T, hT⟩ := exists_jetTransport he he' hB
  obtain ⟨S, hS⟩ := exists_jetTransport he' he hB'
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  have hST : ∀ J, S (T J) = J := fun J => sub_eq_zero.1 <|
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ (by
      filter_upwards [Lp.coeFn_sub (S (T J)).1 J.1, hS (T J), hac' (hT J)] with x h1 h2 h3
      rw [show (S (T J) - J).1 x = _ from h1, Pi.sub_apply, h2,
        show (T J).1 x = _ from h3, Prod.fst_sub]
      exact sub_eq_zero.2 (hinv x _).1)
  have hTS : ∀ J, T (S J) = J := fun J => sub_eq_zero.1 <|
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' _ (by
      filter_upwards [Lp.coeFn_sub (T (S J)).1 J.1, hT (S J), hac (hS J)] with x h1 h2 h3
      rw [show (T (S J) - J).1 x = _ from h1, Pi.sub_apply, h2,
        show (S J).1 x = _ from h3, Prod.fst_sub]
      exact sub_eq_zero.2 (hinv x _).2)
  exact ⟨ContinuousLinearEquiv.equivOfInverse T S hST hTS, hT⟩

omit [T2Space M] in
/-- An invertible field gives a bijection of square integrable functions. -/
theorem exists_lpTransportEquiv (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {B : M → V →L[ℝ] V}
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ B) (hinj : ∀ x, Function.Injective (B x)) :
    ∃ T : Lp V 2 (frameVolume e) ≃L[ℝ] Lp V 2 (frameVolume e'),
      ∀ f, ⇑(T f) =ᵐ[frameVolume e'] fun x => B x (f x) := by
  obtain ⟨B', hB', hinv⟩ := exists_contMDiff_inverse hB hinj
  obtain ⟨C, hC⟩ := exists_frameVolume_le_smul he he'
  obtain ⟨C', hC'⟩ := exists_frameVolume_le_smul he' he
  obtain ⟨T, hT⟩ := exists_transportLp hC hB.continuous
  obtain ⟨S, hS⟩ := exists_transportLp hC' hB'.continuous
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  have hST : ∀ f, S (T f) = f := fun f => Lp.ext (by
    filter_upwards [hS (T f), hac' (hT f)] with x h1 h2
    rw [h1, show (T f) x = _ from h2]
    exact (hinv x _).1)
  have hTS : ∀ f, T (S f) = f := fun f => Lp.ext (by
    filter_upwards [hT (S f), hac (hS f)] with x h1 h2
    rw [h1, show (S f) x = _ from h2]
    exact (hinv x _).2)
  exact ⟨ContinuousLinearEquiv.equivOfInverse T S hST hTS, hT⟩

/-- Segments of transports of jets are transports of segments. -/
theorem bijective_mapSegment_jet (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {B₀ B₁ : M → V →L[ℝ] V}
    (h₀ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ B₀) (h₁ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ B₁) {θ : ℝ}
    (hinj : ∀ x, Function.Injective (mapSegment θ (B₀ x) (B₁ x)))
    {T₀ T₁ : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V he')}
    (hT₀ : ∀ J, ∀ᵐ x ∂frameVolume e', (T₀ J).1 x = jetTransportAt he e' B₀ x (J.1 x))
    (hT₁ : ∀ J, ∀ᵐ x ∂frameVolume e', (T₁ J).1 x = jetTransportAt he e' B₁ x (J.1 x)) :
    Function.Bijective (mapSegment θ T₀ T₁) := by
  obtain ⟨Y, hY⟩ := exists_jetTransportEquiv he he' (contMDiff_mapSegment h₀ h₁ θ) hinj
  have h : ⇑(mapSegment θ T₀ T₁) = ⇑Y := funext fun J => sub_eq_zero.1 <|
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' _ (by
      filter_upwards [Lp.coeFn_sub ((1 - θ) • (T₀ J).1 + θ • (T₁ J).1) (Y J).1,
        Lp.coeFn_add ((1 - θ) • (T₀ J).1) (θ • (T₁ J).1), Lp.coeFn_smul (1 - θ) (T₀ J).1,
        Lp.coeFn_smul θ (T₁ J).1, hT₀ J, hT₁ J, hY J] with x a1 a2 a3 a4 a5 a6 a7
      show (((1 - θ) • (T₀ J).1 + θ • (T₁ J).1 - (Y J).1) x).1 = 0
      rw [a1, Pi.sub_apply, a2, Pi.add_apply, a3, a4, a7, Pi.smul_apply, Pi.smul_apply, a5, a6]
      simp [jetTransportAt, mapSegment_apply])
  exact h ▸ Y.bijective

omit [T2Space M] in
/-- Segments of transports of square integrable functions are transports of segments. -/
theorem bijective_mapSegment_lp (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {B₀ B₁ : M → V →L[ℝ] V}
    (h₀ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ B₀) (h₁ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ B₁) {θ : ℝ}
    (hinj : ∀ x, Function.Injective (mapSegment θ (B₀ x) (B₁ x)))
    {T₀ T₁ : Lp V 2 (frameVolume e) →L[ℝ] Lp V 2 (frameVolume e')}
    (hT₀ : ∀ f, ⇑(T₀ f) =ᵐ[frameVolume e'] fun x => B₀ x (f x))
    (hT₁ : ∀ f, ⇑(T₁ f) =ᵐ[frameVolume e'] fun x => B₁ x (f x)) :
    Function.Bijective (mapSegment θ T₀ T₁) := by
  obtain ⟨Y, hY⟩ := exists_lpTransportEquiv he he' (contMDiff_mapSegment h₀ h₁ θ) hinj
  have h : ⇑(mapSegment θ T₀ T₁) = ⇑Y := funext fun f => Lp.ext (by
    filter_upwards [Lp.coeFn_add ((1 - θ) • T₀ f) (θ • T₁ f), Lp.coeFn_smul (1 - θ) (T₀ f),
      Lp.coeFn_smul θ (T₁ f), hT₀ f, hT₁ f, hY f] with x a1 a2 a3 a4 a5 a6
    show ((1 - θ) • T₀ f + θ • T₁ f) x = Y f x
    rw [a1, Pi.add_apply, a2, a3, a6, Pi.smul_apply, Pi.smul_apply, a4, a5]
    rfl)
  exact h ▸ Y.bijective

end SeibergWitten
