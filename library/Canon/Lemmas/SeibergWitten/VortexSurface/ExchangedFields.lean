/-
Complex structures which exchange the fields over two slices, on test fields.
-/
import Canon.Lemmas.MonopoleFloer.Signs.ExchangedCores
import Canon.Lemmas.SeibergWitten.VortexSurface.FreeLines
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Test fields over two slices whose cores are exchanged

The fields in the cores of one slice are mixed and carried to the cores of another one. For smooth
fields with compact support over the cylinders we give the values on square integrable paths. The
fields may be turned before, by maps which agree in the cores.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.compLpL_squarePath`: operators on the slices.
* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores.coreTerm_squarePath`: the fields in the cores.
* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores.exchange_squarePath`: **the fields of both
  slices** after the exchange.
-/

open ContinuousLinearMap (adjoint)
open FarTopology.InstantonClosed (FrameFields)
open Manifold MeasureTheory MonopoleFloer Set UniformSpace
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Topology

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 40000

namespace FurtherProofs

/-- Differences of values. -/
private theorem InstantonKnot.sub_compLpL_eq {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {S T : H →L[ℝ] H'}
    (hST : S = T) {f : SquarePaths H} {g g' : SquarePaths H'}
    (h : g + (-1 : ℝ) • T.compLpL 2 volume f = g') : g - S.compLpL 2 volume f = g' := by
  rw [hST, ← h, neg_one_smul, sub_eq_add_neg]

/-- Values of operators on functions which are known almost everywhere. -/
private theorem InstantonKnot.compLpL_eq_of_ae {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {T : H →L[ℝ] H'}
    {f : SquarePaths H} {g : SquarePaths H'} {x : ℝ → H} {y : ℝ → H'} (hf : f =ᵐ[volume] x)
    (hg : g =ᵐ[volume] y) (h : ∀ t, T (x t) = y t) : T.compLpL 2 volume f = g := by
  refine Lp.ext ?_
  filter_upwards [T.coeFn_compLpL f, hf, hg] with t h1 h2 h3
  rw [h1, h2, h3, h]

namespace MonopoleKnot.SliceDatum

open InstantonKnot

variable {D D' : SliceDatum}

/-- Operators between the sections over two slices, on test fields. -/
theorem compLpL_squarePath
    {T : Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D'.pairs)}
    {V : ℝ → D.Slice → SpinorPair} {U : ℝ → D'.Slice → SpinorPair} (hV : IsTestField univ V)
    (hU : IsTestField univ U) (h : ∀ t {v : FrameFields D.isLocalFrameOn SpinorPair}
      {u : FrameFields D'.isLocalFrameOn SpinorPair}, (∀ y, v y = V t y) → (∀ y, u y = U t y) →
        T (D.sectionEquiv v) = (D'.sectionEquiv u : Completion (SmoothSection D'.pairs))) :
    T.compLpL 2 volume (D.squarePath V) = D'.squarePath U :=
  (exists_frameFields hV).elim fun _ hv => (exists_frameFields hU).elim fun _ hu =>
    compLpL_eq_of_ae (coeFn_squarePath hV hv) (coeFn_squarePath hU hu) fun t => h t (hv t) (hu t)

/-- Multiples of test fields, as paths. -/
private theorem squarePath_smul {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (r : ℝ) :
    D.squarePath (fun t y => r • V t y) = r • D.squarePath V :=
  (congrArg D.paths (quaternionLp_smul (IsTestField.isCompactPath hV) r)).trans
    (map_smul D.paths _ _)

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {c : ι → OpenPartialHomeomorph X D.Slice} {c' : ι → OpenPartialHomeomorph X D'.Slice}
  {B : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ' : D'.Slice → ℝ}

namespace AreCores

variable (h : AreCores D D' c c' B χ χ') {V : ℝ → D.Slice → SpinorPair}
  {W : ℝ → D'.Slice → SpinorPair}
include h

/-- The values of smooth families in the cores. -/
private theorem contMDiff_core
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × D.Slice => V p.1 p.2)
    (hW : ∀ t k, ∀ p ∈ (c' k).source, W t (c' k p) = χ' (c' k p) • ∑ i, B k i • V t (c i p))
    (hW0 : ∀ t y, χ' y = 0 → W t y = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × D'.Slice => W p.1 p.2 := by
  rintro ⟨t, y⟩
  by_cases hy : y ∈ tsupport χ'
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (h.tsupport_subset' hy)
    have h1 : (fun p : ℝ × D'.Slice => W p.1 p.2) =ᶠ[𝓝 (t, y)] fun p =>
        χ' p.2 • ∑ i, B k i • V p.1 (c i ((c' k).symm p.2)) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((c' k).open_target.mem_nhds hk)] with p hp
      have h2 := hW p.1 k _ ((c' k).map_target hp)
      rwa [(c' k).right_inv hp] at h2
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
    refine (h.contMDiff'.comp contMDiff_snd).contMDiffAt.smul (contMDiffAt_finsetSum fun i _ => ?_)
    by_cases hB : B k i = 0
    · simpa only [hB, zero_smul] using contMDiffAt_const
    · have h2 : y ∈ ((c' k).symm.trans (c i)).source := by
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨hk, h.source_eq k i ▸ (c' k).map_target hk⟩
      have h3 := (h.isFrameIdentification hB).contMDiffOn.contMDiffAt
        (((c' k).symm.trans (c i)).open_source.mem_nhds h2)
      have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
          (fun p : ℝ × D'.Slice => V p.1 (c i ((c' k).symm p.2))) (t, y) :=
        hV.contMDiffAt.comp (t, y) (contMDiffAt_fst.prodMk (h3.comp (t, y) contMDiffAt_snd))
      exact (contMDiffAt_const (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓘(ℝ)) (c := B k i)).smul h4
  · refine (contMDiffAt_const (c := (0 : SpinorPair))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ').isOpen_compl.mem_nhds hy)] with p hp
    exact hW0 p.1 p.2 (image_eq_zero_of_notMem_tsupport hp)

/-- **The map of the fields in the cores** on test fields. -/
theorem coreTerm_squarePath (hV : IsTestField univ V)
    (hW : ∀ t k, ∀ p ∈ (c' k).source, W t (c' k p) = χ' (c' k p) • ∑ i, B k i • V t (c i p))
    (hW0 : ∀ t y, χ' y = 0 → W t y = 0) :
    IsTestField univ W ∧ h.coreTerm.compLpL 2 volume (D.squarePath V) = D'.squarePath W := by
  have h1 : IsTestField univ W := by
    obtain ⟨R, hR⟩ := hV.exists_forall_eq_zero
    refine ⟨h.contMDiff_core hV.1 hW hW0, ?_, subset_univ _⟩
    refine .intro ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun p hp => ?_
    have h2 : R < |p.1| := not_le.1 fun h2 => hp ⟨abs_le.1 h2, mem_univ _⟩
    by_cases hy : χ' p.2 = 0
    · exact hW0 _ _ hy
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (h.tsupport_subset' (subset_tsupport _ hy))
      have h3 := hW p.1 k _ ((c' k).map_target hk)
      simp only [(c' k).right_inv hk, hR _ _ h2, smul_zero, Finset.sum_const_zero] at h3
      exact h3
  refine ⟨h1, compLpL_squarePath hV h1 fun t v u hv hu => h.coreTerm_coe (fun k p hp => ?_)
    fun y hy => ?_⟩
  · simp only [hu, hv, hW t k p hp]
  · rw [hu, hW0 t y hy]

/-- The fields of one slice. -/
private theorem fieldTerm_add (σ : ℝ) {K : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K) (hV : IsTestField univ V)
    {V' U : ℝ → D'.Slice → SpinorPair} (hV' : IsTestField univ V')
    (hU : ∀ t k, ∀ p ∈ (c' k).source, U t (c' k p) =
      K (c' k p) (V' t (c' k p)) + σ • χ' (c' k p) • ∑ i, B k i • V t (c i p))
    (hU0 : ∀ t y, χ' y = 0 → U t y = K y (V' t y)) :
    (D'.fieldTerm K).compLpL 2 volume (D'.squarePath V') +
      σ • h.coreTerm.compLpL 2 volume (D.squarePath V) = D'.squarePath U := by
  have h1 : IsTestField univ fun t y => σ • V t y :=
    isTestField_clm_apply hV (A := fun _ _ => σ • .id ℝ SpinorPair) contMDiff_const
  have h2 := isTestField_clm_apply hV' (A := fun _ => K) (hK.comp contMDiff_snd)
  have h3 := h.coreTerm_squarePath h1 (W := fun t y => U t y - K y (V' t y))
    (fun t k p hp => by
      rw [hU t k p hp, add_sub_cancel_left, smul_comm, Finset.smul_sum]
      simp only [smul_comm σ]) fun t y hy => by rw [hU0 t y hy, sub_self]
  have h4 : (D'.fieldTerm K).compLpL 2 volume (D'.squarePath V') =
      D'.squarePath fun t y => K y (V' t y) :=
    compLpL_squarePath hV' h2 fun t v u hv hu => fieldTerm_coe fun y => by rw [hu, hv]
  have h5 := (map_smul (h.coreTerm.compLpL 2 volume) σ (D.squarePath V)).symm.trans
    ((congrArg (h.coreTerm.compLpL 2 volume) (squarePath_smul hV σ).symm).trans h3.2)
  exact (congrArg₂ (· + ·) h4 h5).trans ((squarePath_add h2 h3.1).symm.trans
    (congrArg D'.squarePath (funext₂ fun t y => add_sub_cancel _ _)))

section Turned

variable {T : ℝ → D.Slice → SpinorPair →ₗ[ℝ] SpinorPair}
  (hT : ∀ V, IsTestField univ V → IsTestField univ fun t y => T t y (V t y))
  {T' : ℝ → D'.Slice → SpinorPair →ₗ[ℝ] SpinorPair}
  (hT' : ∀ V, IsTestField univ V → IsTestField univ fun t y => T' t y (V t y))
  (hTT' : ∀ {k i}, B k i ≠ 0 → ∀ p ∈ (c i).source, χ (c i p) ≠ 0 → ∀ t, T' t (c' k p) = T t (c i p))
include hT hT' hTT'

/-- The fields of one slice which are turned. -/
private theorem fieldTerm_add_turned (σ : ℝ) {K : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    {L : ℝ → D'.Slice → SpinorPair → SpinorPair} (hL : ∀ t y p, K y (T' t y p) = T' t y (L t y p))
    (hV : IsTestField univ V) {V' U : ℝ → D'.Slice → SpinorPair} (hV' : IsTestField univ V')
    (hU : ∀ t k, ∀ p ∈ (c' k).source, U t (c' k p) =
      L t (c' k p) (V' t (c' k p)) + σ • χ' (c' k p) • ∑ i, B k i • V t (c i p))
    (hU0 : ∀ t y, χ' y = 0 → U t y = L t y (V' t y)) :
    (D'.fieldTerm K).compLpL 2 volume (D'.squarePath fun t y => T' t y (V' t y)) +
      σ • h.coreTerm.compLpL 2 volume (D.squarePath fun t y => T t y (V t y)) =
        D'.squarePath fun t y => T' t y (U t y) := by
  refine h.fieldTerm_add σ hK (hT _ hV) (hT' _ hV') (fun t k p hp => ?_) fun t y hy => by
    rw [hU0 t y hy, hL]
  rw [hU t k p hp, hL, map_add, map_smul, map_smul, map_sum]
  congr 2
  by_cases h0 : χ' (c' k p) = 0
  · rw [h0, zero_smul, zero_smul]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hB : B k i = 0
    · rw [hB, zero_smul, zero_smul, map_zero]
    · have hp' : p ∈ (c i).source := h.source_eq k i ▸ hp
      rw [map_smul, hTT' hB p hp' (h.apply_eq hB hp' ▸ h0)]

/-- **The fields of both slices** after the exchange. -/
theorem exchange_squarePath {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    {K' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    (hK' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K')
    {L : ℝ → D.Slice → SpinorPair → SpinorPair} {L' : ℝ → D'.Slice → SpinorPair → SpinorPair}
    (hL : ∀ t y p, K y (T t y p) = T t y (L t y p))
    (hL' : ∀ t y p, K' y (T' t y p) = T' t y (L' t y p)) {U V : ℝ → D.Slice → SpinorPair}
    {U' V' : ℝ → D'.Slice → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V')
    (hU : ∀ t i, ∀ p ∈ (c i).source, U t (c i p) =
      L t (c i p) (V t (c i p)) - χ (c i p) • ∑ k, B k i • V' t (c' k p))
    (hU0 : ∀ t y, χ y = 0 → U t y = L t y (V t y))
    (hU' : ∀ t k, ∀ p ∈ (c' k).source, U' t (c' k p) =
      L' t (c' k p) (V' t (c' k p)) + χ' (c' k p) • ∑ i, B k i • V t (c i p))
    (hU0' : ∀ t y, χ' y = 0 → U' t y = L' t y (V' t y)) :
    (D.fieldTerm K).compLpL 2 volume (D.squarePath fun t y => T t y (V t y)) -
        (adjoint h.coreTerm).compLpL 2 volume (D'.squarePath fun t y => T' t y (V' t y)) =
      D.squarePath (fun t y => T t y (U t y)) ∧
    h.coreTerm.compLpL 2 volume (D.squarePath fun t y => T t y (V t y)) +
        (D'.fieldTerm K').compLpL 2 volume (D'.squarePath fun t y => T' t y (V' t y)) =
      D'.squarePath fun t y => T' t y (U' t y) := by
  have h1 := h.symm.fieldTerm_add_turned hT' hT (fun {i k} hB p hp h0 t => by
    have hp' : p ∈ (c i).source := h.source_eq k i ▸ hp
    exact (hTT' hB p hp' (h.apply_eq hB hp' ▸ h0) t).symm) (-1) hK hL hV' hV
    (fun t i p hp => (hU t i p hp).trans (by rw [neg_one_smul, sub_eq_add_neg]; rfl)) hU0
  have h2 := h.fieldTerm_add_turned hT hT' hTT' 1 hK' hL' hV hV'
    (fun t k p hp => (hU' t k p hp).trans (by rw [one_smul])) hU0'
  exact ⟨sub_compLpL_eq h.adjoint_coreTerm h1,
    (add_comm _ _).trans ((congrArg (_ + ·) (one_smul ℝ _).symm).trans h2)⟩

end Turned

end AreCores

end MonopoleKnot.SliceDatum

end FurtherProofs
