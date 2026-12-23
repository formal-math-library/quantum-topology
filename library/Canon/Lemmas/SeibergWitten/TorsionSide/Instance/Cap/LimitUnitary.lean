/-
Monopoles of long necks of a cut manifold in the unitary gauge, along a subsequence.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.UnitaryLimit
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Closeness
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.Energy
import Canon.Lemmas.SeibergWitten.GaugeGroup.Regularity
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.LimitNeck

/-!
# The unitary gauge on long necks

On the stretched manifolds of a cut the spinors of monopoles have one bound, and a closed
one-form which is the direction on the collars bounds their energy there.  So along a subsequence
smooth representatives, gauged and conjugated by one map which fixes the direction near the
middle tori, converge off every strip and have small tails against the constant solution.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_seam_energy_le`: the energy on the seams.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_unitary_subseq`: the subsequence.
* `SeibergWitten.seibergWittenAt_eq_zero_of_conjugation`: conjugated smooth monopoles.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Module Manifold Quaternion MeasureTheory
open Manifold.FrameHodge

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The square of the deficit in the energy of the neck is at most a multiple of its potential. -/
private theorem sq_deficit_le {a β r B : ℝ} (hr : 0 < r) (hβ : 0 ≤ β) (hβB : β ≤ B) :
    ((a - 2 * β) / 4 - r) ^ 2 ≤ (1 + B / (4 * r)) * ((a - 4 * r) ^ 2 / 8 + 2 * r * β) := by
  have hB : 0 ≤ B := hβ.trans hβB
  have h1 : ((a - 2 * β) / 4 - r) ^ 2 ≤ (a - 4 * r) ^ 2 / 8 + β ^ 2 / 2 := by
    nlinarith [sq_nonneg ((a - 4 * r) + 2 * β)]
  refine h1.trans ?_
  have h2 : β ^ 2 / 2 ≤ B / (4 * r) * (2 * r * β) := by
    rw [show B / (4 * r) * (2 * r * β) = B * β / 2 by field_simp; ring]
    nlinarith [mul_le_mul_of_nonneg_right hβB hβ]
  have h3 : 0 ≤ B / (4 * r) * ((a - 4 * r) ^ 2 / 8) := by positivity
  nlinarith [mul_nonneg hr.le hβ]

section Conjugation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- **A conjugate of a monopole with a smooth representative** solves the equations everywhere. -/
theorem seibergWittenAt_eq_zero_of_conjugation {u u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {g : M → ℍ[ℝ]}
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hgc : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    {c : Configuration he} (hc : IsMonopole he u η c) {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hfc : ∀ᵐ x ∂frameVolume e,
      f x = ((c.1 x).1.1 * g x, (c.1 x).1.2 + conjugationForm he u g x)) (x : M) :
    seibergWittenAt he u' η x (f x, fun i => frameDeriv e i f x) = 0 := by
  obtain ⟨R, hR⟩ := exists_configurationEquiv_of_conjugation
    (contMDiff_direction he u hu.1 hu.2) (fun x => dotProduct_direction_self he u (hu.2 x)) hg hg1
    hgc
  have hm : IsMonopole he u' η (smoothJet he hf) := by
    have heq : smoothJet he hf = R c := configuration_ext_fst (by
      filter_upwards [coeFn_smoothJet he hf, (hR c).1, hfc] with y h1 h2 h3
      rw [h1, h2, ← h3])
    rw [heq]
    exact ((hR c).2 η).1 hc
  have := isOpenPosMeasure_frameVolume he
  refine congrFun (((continuous_seibergWittenAt_jet hu' hη hf).ae_eq_iff_eq
    (frameVolume e) continuous_const).1 ?_) x
  filter_upwards [hm, coeFn_smoothJet he hf] with y h1 h2
  rw [← h2, h1]

end Conjugation

namespace TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  (N : C.Neck d) (h : C.IsMatched d r) (hr : 0 < r) {u : M.Field}
  (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, u x ≠ 0)
  (hud : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
  {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
  (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
  {θ : M.carrier → Fin 3 → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
  (hθc : ∀ k x, frameCurl N.isFrame (fun i y => θ y i) k x = 0)
  (hθU : ∀ z ∈ C.seamRegion d 1, θ z = direction N.isFrame N.field z)

include h hr hu hud hκ hκU hθ hθc hθU in
/-- **The energy on the seams** of smooth monopoles of all stretched manifolds. -/
theorem exists_seam_energy_le :
    ∃ B E₀ : ℝ, ∀ (a : ℝ) (f : M.carrier → C₇) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f),
      IsMonopole (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
        (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
          (cappedProfile a))
        (smoothJet (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) hf) →
      (∀ x, ‖(f x).1‖ ≤ B) ∧ ∀ S ⊆ C.seamRegion d 1, MeasurableSet S →
        ∫ x in S, ((‖(f x).1‖ ^ 2 - 2 * normalBetaSq (direction N.isFrame u x) (f x).1) / 4
            - r) ^ 2
          ∂frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
          ≤ E₀ := by
  have hdir := SeibergWitten.contMDiff_direction N.isFrame u hu.1 hu.2
  have hn : ∀ x, direction N.isFrame u x 0 ^ 2 + direction N.isFrame u x 1 ^ 2 +
      direction N.isFrame u x 2 ^ 2 = 1 := fun x =>
    direction_sq_add_sq_add_sq N.isFrame u (hu.2 x)
  have hcomp := fun (a : ℝ) (x : M.carrier) (k : Fin 3) =>
    N.stretchedForm_apply_eq h hκU (isNeckProfile_cappedProfile a) x k
  have hκc := hκ.1.continuous
  obtain ⟨Bκ, hBκ⟩ := (isCompact_range (continuous_finsetSum (Finset.univ : Finset (Fin 3))
    fun k _ => ((continuous_apply k).comp hκc).pow 2)).bddAbove
  obtain ⟨B, hB0, hB⟩ := hU.exists_norm_spinor_le finrank_euclideanSpace_fin hu Bκ
  obtain ⟨K, hK0, hK⟩ := hU.exists_stretch_energy_le finrank_euclideanSpace_fin hdir hn hθ hθc
    fun x hx => (hθU x hx).trans (hud x hx).symm
  set R := 2 * r * (∫ x, ∑ k : Fin 3, areaComponent N.frame (direction N.isFrame u) (k + 1)
      (k + 2) x * θ x k ∂frameVolume N.frame) + K * (1 + r ^ 2) +
      3 * ∫ z in (C.seamRegion d 1)ᶜ, ∑ i, κ z i ^ 2 ∂frameVolume N.frame
  refine ⟨B, (1 + B ^ 2 / (4 * r)) * R, fun a f hf hm => ?_⟩
  have hρ := isNeckProfile_cappedProfile a
  set he := hU.isLocalFrameOn_stretchFrame hρ
  set η := stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
    (cappedProfile a)
  set μ := frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
  have : IsFiniteMeasure μ := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hfB : ∀ x, ‖(f x).1‖ ≤ B := by
    have hae : ∀ᵐ x ∂μ, ‖(f x).1‖ ≤ B := by
      filter_upwards [hB _ hρ η (fun i j => N.contMDiff_stretchedForm_apply h hκU hκ hρ i j)
        (fun x => le_of_eq_of_le (Finset.sum_congr rfl fun k _ => by
          rw [hcomp a x k]
          rfl) (hBκ ⟨x, rfl⟩)) _ hm, coeFn_smoothJet he hf] with x h1 h2
      rwa [h2] at h1
    exact fun x => (isClosed_le hf.continuous.fst.norm continuous_const).closure_subset
      ((Measure.dense_of_ae hae).closure_eq.symm ▸ mem_univ x)
  refine ⟨hfB, fun S hS hSm => ?_⟩
  set D : M.carrier → ℝ := fun x =>
    ∑ i, ‖spinorDeriv he u x (f x).2 (f x).1
      (fun j => (frameDeriv (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a)
        N.frame) j f x).1) i‖ ^ 2
  set p : M.carrier → ℝ := fun x => (‖(f x).1‖ ^ 2 - 4 * r) ^ 2 / 8 +
    2 * r * normalBetaSq (direction N.isFrame u x) (f x).1
  have hf1 := hf.continuous.fst
  have hd0 := hdir.continuous
  have hDc : Continuous D := continuous_finsetSum _ fun i _ =>
    (continuous_spinorDeriv_of_contMDiff (by rwa [hU.direction_stretchFrame hρ]) hf i).norm.pow 2
  have hsq : ∀ {n : M.carrier → ℝ}, Continuous n → Continuous fun x => n x ^ 2 :=
    fun hn => hn.pow 2
  have hβc : Continuous fun x => normalBetaSq (direction N.isFrame u x) (f x).1 := by
    have hI := Quaternion.continuous_imI.comp hf1
    have hJ := Quaternion.continuous_imJ.comp hf1
    have hK' := Quaternion.continuous_imK.comp hf1
    have hn0 := fun i => (continuous_apply i).comp hd0
    exact (((hsq hI).add (hsq hJ)).add (hsq hK')).sub
      (hsq ((((hn0 0).mul hI).add ((hn0 1).mul hJ)).add ((hn0 2).mul hK')))
  have hpc : Continuous p := by
    simp only [p]
    fun_prop
  have hgc : Continuous fun x => ((‖(f x).1‖ ^ 2 -
      2 * normalBetaSq (direction N.isFrame u x) (f x).1) / 4 - r) ^ 2 := by
    fun_prop
  have hint : ∀ {g : M.carrier → ℝ}, Continuous g → Integrable g μ := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    have := normalBetaSq_nonneg (hn x) (f x).1
    positivity
  have hD0 : ∀ x, 0 ≤ D x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE := hK _ hρ r (∫ z in (C.seamRegion d 1)ᶜ, ∑ i, κ z i ^ 2 ∂frameVolume N.frame) u η
    (smoothJet he hf)
    hr.le hdir hn (fun x _ => rfl)
    (fun x hx k => by rw [hcomp, hκU x hx, hud x hx]; rfl)
    (fun k => by
      simp only [η, hcomp]
      exact (((continuous_apply k).comp hκc)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    (le_of_eq (setIntegral_congr_fun (IsMatched.isOpen_seamRegion 1).measurableSet.compl
      fun z hz => by
        simp only [η, stretchedForm_apply, frameTwoForm_apply_succ, indicator_of_notMem hz,
          add_zero])) hm
  have hDp : ∫ x in (C.seamRegion d 1), D x + p x ∂μ ≤ R := by
    refine le_trans (le_add_of_le_of_nonneg (le_of_eq ?_) (setIntegral_nonneg
      (IsMatched.isOpen_seamRegion 1).measurableSet.compl fun x _ => by positivity)) hE
    refine setIntegral_congr_ae (IsMatched.isOpen_seamRegion 1).measurableSet ?_
    filter_upwards [coeFn_smoothJet he hf] with x hx _
    rw [hx, ← add_assoc]
  refine le_trans (setIntegral_mono_on (hint hgc).integrableOn
    ((hint (hDc.add hpc)).const_mul (1 + B ^ 2 / (4 * r))).integrableOn hSm fun x _ => ?_) ?_
  · exact (sq_deficit_le hr (normalBetaSq_nonneg (hn x) _)
      ((normalBetaSq_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hfB x) 2))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hD0 x)) (by positivity))
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_trans (setIntegral_mono_set
      (hint (hDc.add hpc)).integrableOn (ae_of_all _ fun x => add_nonneg (hD0 x) (hp0 x))
        hS.eventuallyLE) hDp) (by positivity)

include h hr hu hud hκ hκU hθ hθc hθU in
/-- **The subsequence in the unitary gauge.**  Monopoles on growing necks have, along a
subsequence, gauge images which, conjugated by one map fixing the direction near the middle tori,
converge off every strip and have small tails against the constant solution. -/
theorem exists_unitary_subseq {φ : ℕ → ℝ} (hφ : Tendsto φ atTop atTop)
    (m : ∀ k, Configuration (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ k))))
    (hm : ∀ k, IsMonopole (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ k))) u
      (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
        (cappedProfile (φ k))) (m k)) :
    ∃ (ψ : ℕ → ℕ) (q : M.carrier → ℍ[ℝ]) (t B : ℝ) (f : ℕ → M.carrier → C₇),
      StrictMono ψ ∧ 0 < t ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧ (∀ x, normSq (q x) = 1) ∧
      (∀ x ∈ C.seamRegion d 1, |C.seamHeight d x| < t →
        star (q x) * imQ (direction N.isFrame u x) * q x = imQ (direction N.isFrame u x)) ∧
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (f k)) ∧ (∀ k x, ‖(f k x).1‖ ≤ B) ∧
      (∀ k, ∃ m' : Configuration
          (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k)))),
        GaugeEquivalent (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k)))) u
          (m (ψ k)) m' ∧
        ∀ᵐ x ∂frameVolume
          (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (φ (ψ k))) N.frame),
          f k x = ((m'.1 x).1.1 * q x, (m'.1 x).1.2 + conjugationForm
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k)))) u q x)) ∧
      (∀ n₁, 4 ≤ n₁ → ∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K,
        ∫ x in (C.seamRegion d 1 ∩ C.seamHeight d ⁻¹' Icc (-(1 / n₁)) (1 / n₁))ᶜ,
          ‖((f i x - f j x, fun l => frameDeriv
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile n₁) N.frame) l
            (fun z => f i z - f j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
            ∂frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile n₁)
              N.frame) ≤ ε) ∧
      ∀ ε > 0, ∃ t > 0, ∀ᶠ k in atTop, ∫ x in {x ∈ C.seamRegion d 1 | |C.seamHeight d x| < t},
        ‖((f k x - (((2 * √r : ℝ) : ℍ[ℝ]), 0),
          fun l => frameDeriv
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (φ (ψ k))) N.frame) l
            (fun z => f k z - (((2 * √r : ℝ) : ℍ[ℝ]), 0)) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
          ∂frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (φ (ψ k)))
            N.frame) ≤ ε := by
  set η := fun a : ℝ => stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
    (frameTwoForm N.isFrame κ) κ (cappedProfile a)
  set he := fun a : ℝ => hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)
  obtain ⟨B, E₀, hBE⟩ := N.exists_seam_energy_le h hr hU hu hud hκ hκU hθ hθc hθU
  have hη : ∀ a i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => η a x
      ![stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame i x,
        stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame j x] := fun a =>
    N.contMDiff_stretchedForm_apply h hκU hκ (isNeckProfile_cappedProfile a)
  choose v m₁ hv hsol hm₁ hmg using fun k =>
    exists_smooth_gaugeEquivalent finrank_euclideanSpace_fin hu (hη (φ k)) (hm k)
  have hjet : ∀ k, IsMonopole (he (φ k)) u (η (φ k)) (smoothJet (he (φ k)) (hv k)) := fun k => by
    filter_upwards [coeFn_smoothJet (he (φ k)) (hv k)] with x hx
    rw [hx]
    exact hsol k x
  choose A hA using N.exists_neckCoordinates h hud
  obtain ⟨ψ, g, q, f, hψ, hg, hg1, hq, hq1, ⟨t, ht, hqt⟩, hfeq, hf, hpieces, htails⟩ :=
    exists_subseq_unitary_limit finrank_euclideanSpace_fin hu hU hA
      (fun i j hij => (h.disjoint_seamCollar hij).mono (image_subset_range _ _)
        (image_subset_range _ _))
      (fun k => subset_iUnion (fun k => C.seamCollar d k '' slab 1) k)
      (fun x hx _ => mem_iUnion.1 hx) dense_seamPeriods hr (η := η)
      (fun a _ x hx _ k => N.stretchedForm_flatField h hκU hU hud
        (isNeckProfile_cappedProfile a) hx k)
      (fun a a' x hx => by
        have hi : ∀ (a : ℝ) i, (C.seamRegion d 1).indicator
            (fun y => κ y i * (cappedProfile a (C.seamHeight d y) - 1)) x = κ x i *
              (neckScale (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) x - 1) := fun a i => by
          by_cases hxU : x ∈ (C.seamRegion d 1) <;> simp [neckScale, hxU]
        simp only [η, stretchedForm, Pi.add_apply, frameTwoForm, hi, hx])
      (fun a _ k => by
        simp only [η, N.stretchedForm_apply_eq h hκU (isNeckProfile_cappedProfile a)]
        have := isFiniteMeasure_frameVolume (he a)
        exact ((continuous_apply k).comp hκ.1.continuous).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      hφ hv hsol
      (E₀ := E₀) fun k i => (hBE (φ i) (v i) (hv i) (hjet i)).2 _
        (fun x hx => subset_iUnion (fun k => C.seamCollar d k '' slab 1) k hx.1)
        (((hA k).toIsTorusCollar.isOpen_image.measurableSet).congr (Set.ext fun x =>
          ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨(hA k).mapsTo hy, ((hA k).coord_eq y hy).symm ▸ hy⟩,
            fun hx => (hA k).surjOn x hx.1 hx.2⟩))
  refine ⟨ψ, q, t, B, f, hψ, ht, hq, hq1, hqt, hf, fun k x => ?_, fun k => ?_, hpieces, htails⟩
  · have hd := dotProduct_direction_self (he (φ (ψ k))) u (hu.2 x)
    rw [hfeq k, conjugatedGauge, gaugeField, norm_mul,
      show ‖q x‖ = 1 by
        rw [← Real.sqrt_sq (norm_nonneg (q x)), sq, ← Quaternion.normSq_eq_norm_mul_self, hq1,
          Real.sqrt_one], mul_one,
      norm_spinorSMul (direction_sq_add_sq_add_sq _ u (hu.2 x))
        (show ‖(g k x)⁻¹‖ = 1 by rw [norm_inv, hg1, inv_one])]
    exact (hBE _ _ _ (hjet (ψ k))).1 x
  · set w := gaugeField (he (φ (ψ k))) u (g k) (v (ψ k))
    have hw : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ w :=
      contMDiffOn_univ.1 (contMDiffOn_gaugeField (he (φ (ψ k))) hu (hg k) (fun x _ => hg1 k x)
        (hv (ψ k)))
    refine ⟨smoothJet (he (φ (ψ k))) hw, (hmg (ψ k)).trans finrank_euclideanSpace_fin ⟨g k,
      isGaugeTransformation_of_smooth _ (hg k) (hg1 k), hu, _,
      fun i => isWeakFrameDeriv_frameDeriv _ i ((hg k).of_le (by simp)), ?_⟩, ?_⟩
    · filter_upwards [coeFn_smoothJet (he (φ (ψ k))) hw, hm₁ (ψ k)] with x h1 h2
      rw [h1, h2]
      exact ⟨rfl, fun i => rfl⟩
    · filter_upwards [coeFn_smoothJet (he (φ (ψ k))) hw] with x h1
      rw [h1, hfeq k]
      rfl

end TorsionSide.TorusCut.Neck

end SeibergWitten

end
