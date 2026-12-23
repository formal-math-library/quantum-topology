/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Supplements.GraphHQFT.Unique.FramedLine
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CouponPair

/-!
# Moving a small coupon along a framed arc

Two thick boxes in a cobordism have the same middle, and their middle lines run along one arc in the
same direction, with the same direction of the framing.  Then an isotopy of the cobordism carries
the square of the first box to that of the second and keeps the arc with its framing.

## Main definitions

* `Supplements.GraphHQFT.KeepsFraming`: isotopies that keep a field of tangent vectors.
* `Supplements.GraphHQFT.IsFramedBy`: boxes whose middle lines run along a framed arc.

## Main results

* `Supplements.GraphHQFT.exists_match`: the isotopy.
-/

open Set Function Filter Topology Clasper Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheorems.GraphHQFT.Thickening (IsPatch)

section Framing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : M → Set E} {Ψ Φ : SupportedIsotopy I M}

/-- The isotopy carries the tangent vectors in `F` at every point onto those at its image. -/
def KeepsFraming (F : M → Set E) (Ψ : SupportedIsotopy I M) : Prop :=
  ∀ t w, ∃ D : E →L[ℝ] E, HasMFDerivAt I I (Ψ.toFun t) w D ∧ D '' F w = F (Ψ.toFun t w)

theorem KeepsFraming.trans (hΨ : KeepsFraming F Ψ) (hΦ : KeepsFraming F Φ) :
    KeepsFraming F (Ψ.trans Φ) := by
  intro t w
  obtain ⟨D, hD, h⟩ := hΨ t w
  obtain ⟨D', hD', h'⟩ := hΦ t (Ψ.toFun t w)
  have h₁ : HasMFDerivAt I I (Φ.toFun t ∘ Ψ.toFun t) w (D'.comp D) := HasMFDerivAt.comp w hD' hD
  refine ⟨D'.comp D, h₁, ?_⟩
  rw [SupportedIsotopy.trans_toFun, ← h', ← h, image_image]
  rfl

theorem KeepsFraming.symm (hΨ : KeepsFraming F Ψ) : KeepsFraming F Ψ.symm := by
  intro t w
  obtain ⟨x, rfl⟩ : ∃ x, Ψ.toFun t x = w := ⟨_, Ψ.right_inv t w⟩
  obtain ⟨D, hD, h⟩ := hΨ t x
  let D' : E →L[ℝ] E := mfderiv I I (Ψ.invFun t) (Ψ.toFun t x)
  have hD' : HasMFDerivAt I I (Ψ.invFun t) (Ψ.toFun t x) D' :=
    ((Ψ.contMDiff_inv t).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨D', hD', ?_⟩
  have h₁ : HasMFDerivAt I I (Ψ.invFun t ∘ Ψ.toFun t) x (D'.comp D) := HasMFDerivAt.comp x hD' hD
  rw [show Ψ.invFun t ∘ Ψ.toFun t = id from funext (Ψ.left_inv t)] at h₁
  have h₂ : D'.comp D = ContinuousLinearMap.id ℝ E := hasMFDerivAt_unique h₁ (hasMFDerivAt_id x)
  rw [SupportedIsotopy.symm_toFun, Ψ.left_inv, ← h, image_image]
  exact (image_congr fun v _ => DFunLike.congr_fun h₂ v).trans (image_id _)

/-- The vectors `F` frame the middle line in the parametrisation `Q`, whose derivatives are `A`. -/
def IsFramedOn (F : M → Set E) (Q : ℝ × ℝ × ℝ → M) (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] E)
    (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, F (Q p) = {v | p ∈ axis ∧ ∃ r > (0 : ℝ), r • A p (0, 0, 1) = v}

/-- **Isotopies of space that keep the middle line** give isotopies of a manifold that keep a framed
arc. -/
theorem exists_keepsFraming [CompleteSpace E] [IsManifold I ∞ M] [T2Space M]
    {Q : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)} (hQ : IsPatch I Q U)
    {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] E}
    (hA : ∀ p ∈ U, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) I Q p (A p)) (hF : IsFramedOn F Q A U)
    {ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (hψU : ψ.support ⊆ U) (hψ : KeepsAxis ψ) :
    ∃ Ψ : SupportedIsotopy I M, Ψ.support ⊆ Q '' U ∧
      (∀ t, ∀ p ∈ U, Ψ.toFun t (Q p) = Q (ψ.toFun t p)) ∧ KeepsFraming F Ψ := by
  obtain ⟨Ψ, hΨ, hΨQ, -⟩ := ψ.exists_push hQ.isOpen
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hQ.contMDiffOn hQ.injOn hQ.bijective hψU
  have hΨU : Ψ.support ⊆ Q '' U := hΨ.trans_subset (image_mono hψU)
  refine ⟨Ψ, hΨU, hΨQ, fun t w => ?_⟩
  by_cases hw : w ∈ Q '' U
  · obtain ⟨p, hp, rfl⟩ := hw
    let D : E →L[ℝ] E := mfderiv I I (Ψ.toFun t) (Q p)
    have hD : HasMFDerivAt I I (Ψ.toFun t) (Q p) D :=
      ((Ψ.contMDiff t).mdifferentiableAt (by simp)).hasMFDerivAt
    have hp' : ψ.toFun t p ∈ U := by
      by_cases h : p ∈ ψ.support
      · exact hψU (ψ.mapsTo_support t h)
      · rwa [ψ.fixed t p h]
    refine ⟨D, hD, ?_⟩
    have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) I (Ψ.toFun t ∘ Q) p (D.comp (A p)) :=
      HasMFDerivAt.comp p hD (hA p hp)
    have h₂ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) I (Q ∘ ψ.toFun t) p
        ((A (ψ.toFun t p)).comp (fderiv ℝ (ψ.toFun t) p)) :=
      HasMFDerivAt.comp p (hA _ hp') (differentiable_toFun ψ t p).hasFDerivAt.hasMFDerivAt
    have h₃ : D.comp (A p) = (A (ψ.toFun t p)).comp (fderiv ℝ (ψ.toFun t) p) :=
      hasMFDerivAt_unique h₁ (h₂.congr_of_eventuallyEq
        (eventually_of_mem (hQ.isOpen.mem_nhds hp) (hΨQ t)))
    rw [hΨQ t p hp, hF p hp, hF _ hp']
    have key : p ∈ axis → ∃ l > (0 : ℝ), D (A p (0, 0, 1)) = l • A (ψ.toFun t p) (0, 0, 1) :=
      fun hax => by
        obtain ⟨-, l, hl, hz⟩ := hψ t p hax
        refine ⟨l, hl, (DFunLike.congr_fun h₃ (0, 0, 1)).trans ?_⟩
        rw [ContinuousLinearMap.comp_apply, hz, ← map_smul]
        simp
    ext v
    constructor
    · rintro ⟨_, ⟨hax, r, hr, rfl⟩, rfl⟩
      obtain ⟨l, hl, h⟩ := key hax
      exact ⟨(hψ t p hax).1, r * l, mul_pos hr hl, by rw [map_smul, h, smul_smul]⟩
    · rintro ⟨hax, r, hr, rfl⟩
      rw [hψ.mem_iff] at hax
      obtain ⟨l, hl, h⟩ := key hax
      exact ⟨_, ⟨hax, r / l, div_pos hr hl, rfl⟩, by
        rw [map_smul, h, smul_smul, div_mul_cancel₀ _ hl.ne']⟩
  · have h : Ψ.toFun t =ᶠ[𝓝 w] id := by
      filter_upwards [Ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds fun h => hw (hΨU h)]
        with x hx using Ψ.fixed t x hx
    exact ⟨_, (hasMFDerivAt_id w).congr_of_eventuallyEq h, by rw [h.self_of_nhds]; exact image_id _⟩

end Framing

section Cobordism

open FurtherTheory.GraphHQFT (IsThick within velocity)
open FurtherTheorems.GraphHQFT (IsThickOn)
open FurtherTheorems.GraphHQFT.Thickening (derivUpTo det_of_sheet)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {F : W.W → Set (EuclideanSpace ℝ (Fin (2 + 1)))}
  {c c' : ℝ × ℝ × ℝ → W.W}

/-- The middle line of the box `c` runs along the arc framed by the vectors in `F`, which meets the
box in this line only. -/
structure IsFramedBy (F : W.W → Set (EuclideanSpace ℝ (Fin (2 + 1)))) (c : ℝ × ℝ × ℝ → W.W) :
    Prop where
  line : ∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), F (c (1 / 2, t, 0)) =
    {v | v ≠ 0 ∧ SameRay ℝ (velocity fun z => c (1 / 2, t, z)) v}
  off : ∀ᶠ p in 𝓝ˢ box, (F (c p)).Nonempty → p.1 = 1 / 2 ∧ p.2.2 = 0

/-- The set `U` is a neighbourhood of the square of the box on which `c` is a parametrisation whose
middle line is framed by the vectors in `F`. -/
structure IsFramedPatch (F : W.W → Set (EuclideanSpace ℝ (Fin (2 + 1)))) (c : ℝ × ℝ × ℝ → W.W)
    (U : Set (ℝ × ℝ × ℝ)) : Prop where
  isPatch : IsPatch (𝓡∂ (2 + 1)) c U
  square_subset : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ U
  isThickOn : IsThickOn W ∅ c U
  hasMFDerivAt : ∀ p ∈ U,
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c p (derivUpTo ∅ c p)
  isFramedOn : IsFramedOn F c (derivUpTo ∅ c) U

/-- The square of a coupon is in its box. -/
theorem square_subset_box : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ box := by
  rintro p ⟨h₁, h₂, h₃⟩
  exact ⟨h₁, h₂, by rw [h₃]; norm_num⟩

theorem IsFramedBy.exists_patch (hF : IsFramedBy F c) (hc : IsThick W ∅ c) {O : Set W.W}
    (hO : IsOpen O) (hcO : c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ O) :
    ∃ U, IsFramedPatch F c U ∧ c '' U ⊆ O := by
  obtain ⟨U, hU, hbU, hcU⟩ := hc
  replace hcU : IsThickOn W ∅ c U := hcU
  have hw : within ∅ = univ := by simp [within]
  have hUw : U ∩ within ∅ = U := by rw [hw, inter_univ]
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ c U := hUw ▸ hcU.1
  obtain ⟨N, hN, hbN, hNo⟩ := mem_nhdsSet_iff_exists.1 hF.off
  obtain ⟨T, hT, hIT, hTl⟩ := mem_nhdsSet_iff_exists.1 hF.line
  have hA : ∀ p ∈ U, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c p (derivUpTo ∅ c p) :=
    fun p hp => by
      rw [derivUpTo, hw, mfderivWithin_univ]
      exact ((hs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hi : ∀ p ∈ U, Injective (derivUpTo ∅ c p) := fun p hp => (hcU.2.2 p (hUw.symm ▸ hp)).1
  have hn : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by
    simp
  set V : Set (ℝ × ℝ × ℝ) := U ∩ c ⁻¹' O ∩ (N ∩ (fun p => p.2.1) ⁻¹' T) with hV
  have hVU : V ⊆ U := fun p hp => hp.1.1
  have hVo : IsOpen V := (hs.continuousOn.isOpen_inter_preimage hU hO).inter
    (hN.inter (hT.preimage (by fun_prop)))
  refine ⟨V, ⟨⟨hVo, hs.mono hVU, (hUw ▸ hcU.2.1).mono hVU, fun p hp => ?_⟩,
    fun p hp => ⟨⟨hbU (square_subset_box hp), hcO (mem_image_of_mem c hp)⟩,
      hbN (square_subset_box hp), hIT hp.2.1⟩,
    ⟨hcU.1.mono (inter_subset_inter_left _ hVU), hcU.2.1.mono (inter_subset_inter_left _ hVU),
      fun p hp => hcU.2.2 p ⟨hVU hp.1, hp.2⟩⟩,
    fun p hp => hA p (hVU hp), fun p hp => ?_⟩, image_subset_iff.2 fun p hp => hp.1.2⟩
  · have h : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c p = derivUpTo ∅ c p := (hA p (hVU hp)).mfderiv
    rw [h]
    exact ⟨hi p (hVU hp), (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (derivUpTo ∅ c p).toLinearMap) hn).1 (hi p (hVU hp))⟩
  · by_cases hax : p ∈ axis
    · have hu : derivUpTo ∅ c p (0, 0, 1) ≠ 0 := (map_ne_zero_iff _ (hi p (hVU hp))).2 (by simp)
      have hv : velocity (fun z => c (p.1, p.2.1, z)) = derivUpTo ∅ c p (0, 0, 1) :=
        hcU.speed_eq hU (hUw.symm ▸ hVU hp) hax.2
      have hp' : p = (1 / 2, p.2.1, 0) := Prod.ext hax.1 (Prod.ext rfl hax.2)
      have h : F (c p) = {v | v ≠ 0 ∧ SameRay ℝ (derivUpTo ∅ c p (0, 0, 1)) v} := by
        rw [← hv, hax.1]
        conv_lhs => rw [hp']
        exact hTl hp.2.2
      rw [h]
      ext v
      refine ⟨fun ⟨hv₀, hr⟩ => ⟨hax, hr.exists_pos_left hu hv₀⟩, ?_⟩
      rintro ⟨-, r, hr, rfl⟩
      exact ⟨smul_ne_zero hr.ne' hu, SameRay.sameRay_pos_smul_right _ hr⟩
    · have h : F (c p) = ∅ := not_nonempty_iff_eq_empty.1 fun h => hax (hNo hp.2.1 h)
      rw [h]
      exact (eq_empty_iff_forall_notMem.2 fun v hv => hax hv.1).symm

theorem IsFramedPatch.injective {U : Set (ℝ × ℝ × ℝ)} (hc : IsFramedPatch F c U) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ U) : Injective (derivUpTo ∅ c p) := by
  have h := (hc.isPatch.bijective p hp).1
  rwa [(hc.hasMFDerivAt p hp).mfderiv] at h

/-- **The change between two boxes along one framed arc** is, near the common middle of the boxes,
the end of an isotopy of space that keeps the middle line with its framing. -/
theorem IsFramedPatch.exists_change {U U' : Set (ℝ × ℝ × ℝ)} (hc : IsFramedPatch F c U)
    (hc' : IsFramedPatch F c' U') (hm : c (1 / 2, 1 / 2, 0) = c' (1 / 2, 1 / 2, 0))
    (hup : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), ∃ t' ∈ Ioc (1 / 2 : ℝ) 1,
      c (1 / 2, t, 0) = c' (1 / 2, t', 0)) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), ψ.support ⊆ U' ∧ KeepsAxis ψ ∧
      ∀ᶠ p in 𝓝 (1 / 2, 1 / 2, 0), c' (ψ.toFun 1 p) = c p := by
  set m : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 0) with hmdef
  have hmS : m ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} := by norm_num [hmdef]
  have hmax : m ∈ axis := ⟨rfl, rfl⟩
  have hmU := hc.square_subset hmS
  have hmU' := hc'.square_subset hmS
  obtain ⟨κ, O, hO, hmO, hOU, hκ, hκm, hκc⟩ :=
    hc'.isPatch.exists_transition hc.isPatch hmU' hmU hm.symm
  set N : Set (ℝ × ℝ × ℝ) := O ∩ κ ⁻¹' U' ∩ U' with hN
  have hNo : IsOpen N :=
    (hκ.continuousOn.isOpen_inter_preimage hO hc'.isPatch.isOpen).inter hc'.isPatch.isOpen
  have hmN : m ∈ N := ⟨⟨hmO, by rw [mem_preimage, hκm]; exact hmU'⟩, hmU'⟩
  have hκd : ∀ p ∈ N, HasFDerivAt κ (fderiv ℝ κ p) p := fun p hp =>
    ((hκ.contDiffAt (hO.mem_nhds hp.1.1)).differentiableAt (by simp)).hasFDerivAt
  -- the derivatives
  have hd : ∀ p ∈ N, ∀ v, derivUpTo ∅ c' (κ p) (fderiv ℝ κ p v) = derivUpTo ∅ c p v :=
    fun p hp v => by
      have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (c' ∘ κ) p
          ((derivUpTo ∅ c' (κ p)).comp (fderiv ℝ κ p)) :=
        HasMFDerivAt.comp p (hc'.hasMFDerivAt _ hp.1.2) (hκd p hp).hasMFDerivAt
      exact DFunLike.congr_fun (hasMFDerivAt_unique h ((hc.hasMFDerivAt p
        (hOU hp.1.1)).congr_of_eventuallyEq (eventually_of_mem (hO.mem_nhds hp.1.1) hκc))) v
  have hax : ∀ p ∈ N, p ∈ axis → κ p ∈ axis ∧ ∃ l > (0 : ℝ), fderiv ℝ κ p (0, 0, 1) = (0, 0, l) :=
    fun p hp hpa => by
      have h : derivUpTo ∅ c p (0, 0, 1) ∈ F (c' (κ p)) := by
        rw [hκc p hp.1.1, hc.isFramedOn p (hOU hp.1.1)]
        exact ⟨hpa, 1, one_pos, one_smul _ _⟩
      rw [hc'.isFramedOn _ hp.1.2] at h
      obtain ⟨hκa, l, hl, h⟩ := h
      refine ⟨hκa, l, hl, hc'.injective hp.1.2 ?_⟩
      rw [hd p hp, ← h, ← map_smul]
      simp
  -- the direction of the line
  have hκt : HasDerivAt (fun t : ℝ => κ (1 / 2, t, 0)) (fderiv ℝ κ m (0, 1, 0)) (1 / 2) :=
    (hκd m hmN).comp_hasDerivAt (1 / 2) (HasDerivAt.prodMk (hasDerivAt_const _ _)
      (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)))
  have hNt : ∀ᶠ t : ℝ in 𝓝 (1 / 2), ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ N :=
    (by fun_prop : Continuous fun t : ℝ => ((1 / 2, t, 0) : ℝ × ℝ × ℝ)).continuousAt.eventually_mem
      (hNo.mem_nhds hmN)
  have hκt₂ := hasFDerivAt_snd.comp_hasDerivAt (1 / 2) hκt
  have h₁ : (fderiv ℝ κ m (0, 1, 0)).1 = 0 :=
    (hasFDerivAt_fst.comp_hasDerivAt (1 / 2) hκt).unique <|
      (hasDerivAt_const _ (1 / 2 : ℝ)).congr_of_eventuallyEq <| hNt.mono fun t ht =>
        (hax _ ht ⟨rfl, rfl⟩).1.1
  have h₃ : (fderiv ℝ κ m (0, 1, 0)).2.2 = 0 :=
    (hasFDerivAt_snd.comp_hasDerivAt (1 / 2) hκt₂).unique <|
      (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq <| hNt.mono fun t ht =>
        (hax _ ht ⟨rfl, rfl⟩).1.2
  have ha₀ : 0 ≤ (fderiv ℝ κ m (0, 1, 0)).2.1 := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1
      (hasFDerivAt_fst.comp_hasDerivAt (1 / 2) hκt₂)).mono_left (nhdsGT_le_nhdsNE _)) ?_
    filter_upwards [hup, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hNt] with t ⟨t', ht', h⟩
      (ht : 1 / 2 < t) htN
    have h₂ : κ (1 / 2, t, 0) = (1 / 2, t', 0) := by
      refine hc'.isPatch.injOn htN.1.2 (hc'.square_subset ?_) ((hκc _ htN.1.1).trans h)
      exact ⟨by norm_num, ⟨by linarith [ht'.1], ht'.2⟩, rfl⟩
    have h₄ : κ (1 / 2, 1 / 2, 0) = (1 / 2, 1 / 2, 0) := hκm
    rw [slope_def_field]
    simp only [comp_apply, h₂, h₄]
    exact div_nonneg (sub_nonneg.2 ht'.1.le) (sub_nonneg.2 ht.le)
  have ht : fderiv ℝ κ m (0, 1, 0) = (0, (fderiv ℝ κ m (0, 1, 0)).2.1, 0) :=
    Prod.ext h₁ (Prod.ext rfl h₃)
  have ha : 0 < (fderiv ℝ κ m (0, 1, 0)).2.1 := by
    refine ha₀.lt_of_ne fun h => ?_
    rw [← h] at ht
    have h₅ := hd m hmN (0, 1, 0)
    rw [ht, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl, map_zero] at h₅
    exact (map_ne_zero_iff _ (hc.injective hmU)).2 (by simp) h₅.symm
  -- the first direction
  obtain ⟨-, l, hl, hz⟩ := hax m hmN hmax
  have hw : within ∅ = univ := by simp [within]
  have hdet : 0 < (fderiv ℝ κ m).det := hc.isThickOn.det_pos hc'.isThickOn hc'.isPatch.isOpen
    ⟨hmU, by simp [hw]⟩ ⟨hmN.1.2, by simp [hw]⟩
    (mem_nhdsWithin_of_mem_nhds (mem_of_superset (hO.mem_nhds hmO) hκc)) (by simp) (hκd m hmN)
  rw [det_of_sheet hz, ht] at hdet
  have hs : 0 < (fderiv ℝ κ m (1, 0, 0)).1 := by
    simp only [mul_zero, sub_zero] at hdet
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hdet hl.le) ha.le
  obtain ⟨ψ, hψN, hψ, hψκ⟩ := exists_germ hmax hNo hmN (hκ.mono fun p hp => hp.1.1) hκm hax ha ht hs
  refine ⟨ψ, hψN.trans fun p hp => hp.2, hψ, ?_⟩
  filter_upwards [hψκ, hO.mem_nhds hmO] with p hp hpO
  rw [hp, hκc p hpO]

/-- **Moving a small coupon along a framed arc**: the square of the box `c` is carried to that of
`c'` by an isotopy that keeps the arc with its framing. -/
theorem exists_isotopy_match (hc : IsThick W ∅ c) (hc' : IsThick W ∅ c') (hF : IsFramedBy F c)
    (hF' : IsFramedBy F c') (hm : c (1 / 2, 1 / 2, 0) = c' (1 / 2, 1 / 2, 0))
    (hup : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), ∃ t' ∈ Ioc (1 / 2 : ℝ) 1,
      c (1 / 2, t, 0) = c' (1 / 2, t', 0))
    {O : Set W.W} (hO : IsOpen O) (hcO : c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ O)
    (hcO' : c' '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ O) :
    ∃ Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W, Ψ.support ⊆ O ∧ KeepsFraming F Ψ ∧
      ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}), Ψ.toFun 1 (c p) = c' p := by
  obtain ⟨U, hU, hUO⟩ := hF.exists_patch hc hO hcO
  obtain ⟨U', hU', hUO'⟩ := hF'.exists_patch hc' hO hcO'
  obtain ⟨φ, hφU, hφ, hφc⟩ := hU.exists_change hU' hm hup
  obtain ⟨ε, hε, hφε⟩ := Metric.eventually_nhds_iff.1 hφc
  have hr : min 1 ε ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
  obtain ⟨ψ, hψU, hψ, hψr⟩ := exists_shrink (hU.isPatch.isOpen.inter hU'.isPatch.isOpen)
    (subset_inter hU.square_subset hU'.square_subset) hr
  obtain ⟨Ψ, hΨ, hΨc, hΨF⟩ := exists_keepsFraming hU.isPatch hU.hasMFDerivAt hU.isFramedOn
    (hψU.trans inter_subset_left) hψ
  obtain ⟨Φ, hΦ, hΦc, hΦF⟩ := exists_keepsFraming hU'.isPatch hU'.hasMFDerivAt hU'.isFramedOn
    (ψ := ψ.trans φ) (union_subset (hψU.trans inter_subset_right) hφU) (hψ.trans hφ)
  refine ⟨Ψ.trans Φ.symm, union_subset (hΨ.trans hUO) (hΦ.trans hUO'), hΨF.trans hΦF.symm, ?_⟩
  have hd : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}), dist (α := ℝ × ℝ × ℝ)
      (1 / 2 + min 1 ε * (p.1 - 1 / 2), 1 / 2 + min 1 ε * (p.2.1 - 1 / 2), p.2.2)
        (1 / 2, 1 / 2, 0) < ε := by
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhdsSet.2 fun p ⟨h₁, h₂, h₃⟩ => ?_
    have key : ∀ s ∈ Icc (0 : ℝ) 1, |min 1 ε * (s - 1 / 2)| < ε := fun s hs => by
      rw [abs_mul, abs_of_pos hr.1]
      have h : |s - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      nlinarith [min_le_right 1 ε, hr.1]
    change dist (α := ℝ × ℝ × ℝ) _ _ < ε
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [Real.dist_eq, add_sub_cancel_left]
      exact key _ h₁
    · rw [Real.dist_eq, add_sub_cancel_left]
      exact key _ h₂
    · rw [h₃, dist_self]
      exact hε
  filter_upwards [hψr, hd, hU.isPatch.isOpen.mem_nhdsSet.2 hU.square_subset,
    hU'.isPatch.isOpen.mem_nhdsSet.2 hU'.square_subset] with p hp hpd hpU hpU'
  have h : Φ.toFun 1 (c' p) = Ψ.toFun 1 (c p) := by
    rw [hΦc 1 p hpU', hΨc 1 p hpU, SupportedIsotopy.trans_toFun, hp, hφε hpd]
  rw [SupportedIsotopy.trans_toFun, SupportedIsotopy.symm_toFun, ← h, Φ.left_inv]

open scoped unitInterval in
/-- **Moving a small coupon along a framed arc**, as a diffeomorphism with a homotopy to the
identity. -/
theorem exists_match (hc : IsThick W ∅ c) (hc' : IsThick W ∅ c') (hF : IsFramedBy F c)
    (hF' : IsFramedBy F c') (hm : c (1 / 2, 1 / 2, 0) = c' (1 / 2, 1 / 2, 0))
    (hup : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), ∃ t' ∈ Ioc (1 / 2 : ℝ) 1,
      c (1 / 2, t, 0) = c' (1 / 2, t', 0))
    {O : Set W.W} (hO : IsOpen O) (hcO : c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ O)
    (hcO' : c' '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ O) :
    ∃ (D : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W) (H : C(I × W.W, W.W)),
      W.orientation.IsPreserving W.orientation D ∧
      (∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}), D (c p) = c' p) ∧
      (∀ w, H (0, w) = w) ∧ (∀ w, H (1, w) = D w) ∧
      (∃ K ⊆ O, IsClosed K ∧ ∀ t, ∀ w ∉ K, H (t, w) = w) ∧
      (∀ t w, (F (H (t, w))).Nonempty → (F w).Nonempty) ∧
      ∀ w, ∀ v ∈ F w, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) D w v ∈ F (D w) := by
  obtain ⟨Ψ, hΨO, hΨF, hΨ⟩ := exists_isotopy_match hc hc' hF hF' hm hup hO hcO hcO'
  refine ⟨Ψ.diffeo 1, ⟨fun p => Ψ.toFun p.1 p.2, Ψ.contMDiff_toFun.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩, ?_, hΨ, Ψ.map_zero,
    fun w => rfl, ⟨Ψ.support, hΨO, Ψ.isCompact_support.isClosed, fun t => Ψ.fixed t⟩,
    fun t w h => ?_, fun w v hv => ?_⟩
  · exact (HQFT.ManifoldOrientation.isPreserving_iff_preservesAt _ _).2
      (Orientation.preserves_of_diffeomorph_family _ Ψ.diffeo Ψ.contMDiff_toFun Ψ.diffeo_zero 1)
  · obtain ⟨D, -, hD⟩ := hΨF t w
    rw [← image_nonempty (f := D), hD]
    exact h
  · obtain ⟨D, hDw, hD⟩ := hΨF 1 w
    have h : mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Ψ.diffeo 1) w = D := hDw.mfderiv
    rw [h]
    exact hD.subset (mem_image_of_mem D hv)

end Cobordism

end Supplements.GraphHQFT

end
