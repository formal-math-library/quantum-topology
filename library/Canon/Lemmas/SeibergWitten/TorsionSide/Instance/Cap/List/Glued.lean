/-
The configurations glued from monopoles of the pieces of a cut are approximate monopoles.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence.SobolevBound
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Closeness
import Canon.Lemmas.SeibergWitten.Cylinder.GluedModuli.EndPiece
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelSolution
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedParallel
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedConfiguration
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Form
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.PieceInverse

/-!
# Glued configurations on long necks

Let monopoles of the pieces of a cut manifold with necks be read on the manifold with the middle
tori removed and glued to the reference into the long necks.  The configuration read there solves
the equations of the one-form of the manifold.  So the glued configurations have residual tending
to zero; their operators have one bound on the inverse; and monopoles near them move into their
slices, with radii which do not depend on the neck.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.seibergWittenAt_endPiece_eq_zero`: the equations.
* `SeibergWitten.TorsionSide.TorusCut.Neck.ae_seibergWittenAt_reference_eq_zero`: the reference
  solves them in the middle of the necks.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_glued_bounds`: residual, inverse and slices.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion ENNReal NNReal
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d) (h : C.IsMatched d r) {u : M.Field}
  (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, u x ≠ 0)
  {κ : M.carrier → Fin 3 → ℝ}

include h hu in
/-- **The configuration of the pieces solves the equations** on the manifold with the middle tori
removed, with the one-form of the manifold as perturbation. -/
theorem seibergWittenAt_endPiece_eq_zero (hκp : ∀ a z, κ (C.pushed d a z) = N.pieceForm a z)
    {w : ∀ a, (P a).Field} (hw : ∀ a, IsEndField (d a).isFrame (d a).endField (w a))
    (hwu : ∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (w a) z)
    (hform : ∀ a, (d a).form (w a) = (d a).form (d a).endField)
    {f : ∀ a, (P a).carrier → C₇}
    (hf : ∀ a, IsEndMonopole (d a).isFrame (w a) ((d a).form (w a)) (d a).reference (f a))
    {F : endPiece hU → C₇} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ F)
    (hFp : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), F ⟨C.pushed d a z, hz⟩ =
      rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w a) (fun y => (f a y).1)
        (fun y => (f a y).2) z)
    (x : endPiece hU) :
    seibergWittenAt hU.isLocalFrameOn_endFrame (fun y : endPiece hU => (u (y : M.carrier) : E₃))
      (frameTwoForm hU.isLocalFrameOn_endFrame fun y => κ (y : M.carrier)) x
      (F x, fun i => frameDeriv (endFrame hU) i F x) = 0 := by
  obtain ⟨a, z, hz⟩ := N.exists_pushed_eq h hU x
  have : Nonempty (P a).carrier := ⟨z⟩
  obtain ⟨j, hj, hsrc, hid⟩ := N.exists_pieceIdentification h hU a
  obtain rfl : j z = x := Subtype.ext ((hj z).trans hz)
  have hzs : z ∈ j.source := hsrc ▸ mem_univ z
  rw [← seibergWittenAt_of_identification hid (he := hU.isLocalFrameOn_endFrame)
    (he' := N.isFrame_piece a) (u' := w a) (η' := (d a).form (w a)) (hU.contMDiff_endField hu)
    (fun y _ => by rw [hU.direction_endFrame, hj, hwu]) hzs fun k => by
      rw [frameTwoForm_apply_succ, hj, hκp, hform]
      rfl]
  have hcomp : F ∘ j = fun y => rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w a)
      (fun y => (f a y).1) (fun y => (f a y).2) y := funext fun y => by
    rw [comp_apply, show j y = ⟨C.pushed d a y, N.pushed_mem_endPiece h hU a y⟩ from
      Subtype.ext (hj y), hFp]
  have hjet : (F (j z), fun i => frameDeriv (endFrame hU) i F (j z)) =
      rotatedJet (d a).isFrame (N.pieceFrame a) (w a) z
        (f a z, fun k => frameDeriv (d a).frame k (f a) z) := by
    refine Prod.ext (congrFun hcomp z) (funext fun i => ?_)
    dsimp only
    rw [← hid.frameDeriv_comp hzs i (hF.mdifferentiableAt (by simp)), hcomp]
    exact frameDeriv_rotatedConfiguration (d a).isFrame (N.isFrame_piece a)
      (N.frameMatrix_mul_transpose a) (hw a).contMDiff (hw a).ne_zero (w := f a)
      ((hf a).contMDiff z) i
  rw [hjet, seibergWittenAt_rotatedJet (d a).isFrame (N.isFrame_piece a)
    (N.frameMatrix_mul_transpose a) (N.det_frameMatrix a) (hw a).contMDiff (hw a).ne_zero,
    (hf a).equation z]
  exact Prod.ext (rotQ_zero _) (funext fun i => by simp)

include h in
/-- **The reference solves the equations where the cut-off is not one.** -/
theorem ae_seibergWittenAt_reference_eq_zero [CompactSpace M.carrier] (hr : 0 < r)
    (hud : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
    {R : M.carrier → C₇} (hR : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ R)
    (hRU : ∀ x ∈ C.seamRegion d 1, R x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)) (a : ℝ)
    {χ' : M.carrier → ℝ}
    (hfar : ∀ y, (y ∈ C.seamRegion d 1 → 1 / 4 ≤ |C.seamHeight d y|) → χ' y = 1) :
    ∀ᵐ y ∂frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame),
      χ' y ≠ 1 → seibergWittenAt
        (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
        (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
          (cappedProfile a)) y
        ((Manifold.FrameHodge.smoothJet
          (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) hR).1 y) = 0 := by
  have hρ := isNeckProfile_cappedProfile a
  refine ae_seibergWittenAt_smoothJet (hU.isLocalFrameOn_stretchFrame hρ) hR hfar
    fun y hy _ => ?_
  have hflat := hU.isRotatedFlatRegion_stretchFrame hρ
  have hev : R =ᶠ[𝓝 y] fun _ => (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)) :=
    eventually_of_mem ((IsMatched.isOpen_seamRegion 1).mem_nhds hy) hRU
  have hd0 : (fun i => frameDeriv (stretchFrame (C.seamRegion d 1) (C.seamHeight d)
      (cappedProfile a) N.frame) i R y) = fun _ => 0 := funext fun i => by
    unfold frameDeriv
    rw [hev.mfderiv_eq, mfderiv_const]
    rfl
  rw [hd0, hRU y hy]
  refine (hflat.isParallelRegion.isParallelAt y hy).seibergWittenAt_constant
    (fun i l => areaComponent_eq_zero_of_horizontal ((hflat.contMDiffOn_direction.contMDiffAt
      (hflat.isOpen.mem_nhds hy)).mdifferentiableAt (by simp))
      (eventually_of_mem (hflat.isOpen.mem_nhds hy) hflat.direction_two) i l) hr.le fun k => ?_
  rw [N.stretchedForm_apply_eq h hκU hρ, hκU y hy, hU.direction_stretchFrame hρ, hud y hy,
    Pi.smul_apply, smul_eq_mul]

section Bounds

variable [CompactSpace M.carrier] (hr : 0 < r)
  (hud : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
  (hκ : κ ∈ coclosedForms N.isFrame)
  (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
  (hκp : ∀ a z, κ (C.pushed d a z) = N.pieceForm a z)
  {R : M.carrier → C₇} (hR : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ R)
  (hRU : ∀ x ∈ C.seamRegion d 1, R x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0))
  {w : ∀ a, (P a).Field} (hw : ∀ a, IsEndField (d a).isFrame (d a).endField (w a))
  (hwu : ∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (w a) z)
  (hwd : ∀ a z, 1 < (d a).exhaustion z →
    direction (d a).isFrame (w a) z = direction (d a).isFrame (d a).endField z)
  (hform : ∀ a, (d a).form (w a) = (d a).form (d a).endField)
  {f : ∀ a, (P a).carrier → C₇}
  (hf : ∀ a, IsEndMonopole (d a).isFrame (w a) ((d a).form (w a)) (d a).reference (f a))
  (hflim : ∀ a, Tendsto (f a) (comap (d a).exhaustion atTop)
    (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)))
  {F : endPiece hU → C₇} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ F)
  (hFp : ∀ a z (hz : C.pushed d a z ∈ endPiece hU), F ⟨C.pushed d a z, hz⟩ =
    rotatedConfiguration (d a).isFrame (N.pieceFrame a) (w a) (fun y => (f a y).1)
      (fun y => (f a y).2) z)
  {D : Configuration hU.isLocalFrameOn_endFrame}
  (hD : ∀ᵐ x : endPiece hU ∂frameVolume (endFrame hU), D.1 x = (F x - R (x : M.carrier),
    fun i => frameDeriv (endFrame hU) i (fun y => F y - R (y : M.carrier)) x))
  {N₀ : ℝ} {j : ℝ → OpenPartialHomeomorph (endPiece hU) M.carrier} {δ : ℝ → ℝ}
  {χ : ℝ → endPiece hU → ℝ} {χ' ψ : ℝ → M.carrier → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
  (hdata : ∀ a, N₀ ≤ a → ⇑(j a) = Subtype.val ∧
    IsFrameIdentification (endFrame hU)
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame) (j a) ∧
    IsSharedCutoff (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
      (j a) (δ a) (χ a) (χ' a) ∧
    IsSharedCutoff (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
      (OpenPartialHomeomorph.ofSet (C.seamRegion d 1) hU.isOpen) (δ a) (ψ a) (ψ a) ∧
    (∀ y, χ' a y ^ 2 + ψ a y ^ 2 = 1) ∧
    ∀ y, (y ∈ C.seamRegion d 1 → 1 / 4 ≤ |C.seamHeight d y|) → χ' a y = 1)
  (hone : ∀ K, IsCompact K → ∀ᶠ a in atTop, ∀ x ∈ K, χ a =ᶠ[𝓝 x] fun _ => 1)
  {c : ∀ a, Configuration (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))}
  (hc : ∀ a, N₀ ≤ a → IsGlued (j a) (χ' a) (Manifold.FrameHodge.smoothJet
    (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) hR) D (c a))

include hκU hκp hR hRU hw hwu hform hf hF hFp hD hδ hdata hone hc hud hu hr h in
/-- **The glued configurations are approximate monopoles.** -/
theorem tendsto_residual_glued [Finite ι] :
    Tendsto (fun a => eLpNorm (fun y => seibergWittenAt
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
      (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
        (cappedProfile a)) y ((c a).1 y)) 2
      (frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)))
      atTop (𝓝 0) := by
  have hρ := fun a => isNeckProfile_cappedProfile a
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).isOpen.locallyCompactSpace
  obtain ⟨S, hS⟩ := hU.exists_eLpNorm_four_le_endFrame (V := C₇) finrank_euclideanSpace_fin
  have hD4 : MemLp (fun x => (D.1 x).1) 4 (frameVolume (endFrame hU)) :=
    ⟨continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable D.1),
      (hS D).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
  -- the necks from `N₀` on
  set η := fun a : ℝ => stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
    (frameTwoForm N.isFrame κ) κ (cappedProfile a)
  let G := {a : ℝ // N₀ ≤ a}
  set l : Filter G := comap Subtype.val atTop
  have hmap : range (Subtype.val : G → ℝ) ∈ (atTop : Filter ℝ) := by
    refine mem_of_superset (Ici_mem_atTop N₀) fun a ha => ⟨⟨a, ha⟩, rfl⟩
  have hlm : map Subtype.val l = (atTop : Filter ℝ) := map_comap_of_mem hmap
  have hl : Tendsto (Subtype.val : G → ℝ) l atTop := tendsto_comap
  have hG : ∀ a : G, IsGlueing (hU.isLocalFrameOn_stretchFrame (hρ a.1)) hU.isLocalFrameOn_endFrame
      u (fun y : endPiece hU => (u (y : M.carrier) : E₃)) (η a.1)
      (frameTwoForm hU.isLocalFrameOn_endFrame fun y => κ (y : M.carrier)) (j a.1) (δ a.1) (χ a.1)
      (χ' a.1) (interior {x | χ a.1 x = 1})ᶜ := fun a => by
    obtain ⟨hj0, hid, hcut, -⟩ := hdata _ a.2
    refine ⟨hid, hcut, hu, fun x _ => ?_, fun x _ k => ?_, isOpen_interior.measurableSet.compl,
      fun x _ hx => ?_⟩
    · rw [hU.direction_endFrame, hU.direction_stretchFrame (hρ a.1), hj0]
    · rw [frameTwoForm_apply_succ, hj0]
      exact (N.stretchedForm_apply_eq h hκU (hρ a.1) _ k).symm
    · have hev : χ a.1 =ᶠ[𝓝 x] fun _ => (1 : ℝ) := mem_interior_iff_mem_nhds.1 (not_not.1 hx)
      refine ⟨hev.self_of_nhds, fun i => ?_⟩
      unfold frameDeriv
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
  have hA : ∀ x, ∀ᶠ a : G in l, x ∉ (interior {y | χ a.1 y = 1})ᶜ := fun x =>
    (hl.eventually (hone {x} isCompact_singleton)).mono fun a ha hx =>
      hx (mem_interior_iff_mem_nhds.2 (ha x (mem_singleton x)))
  have hjet : ∀ a : G, ∀ᵐ x ∂frameVolume (endFrame hU), x ∈ (j a.1).source →
      (Manifold.FrameHodge.smoothJet (hU.isLocalFrameOn_stretchFrame (hρ a.1)) hR).1 (j a.1 x) +
        D.1 x = (F x, fun i => frameDeriv (endFrame hU) i F x) := fun a => by
    obtain ⟨hj0, hid, -⟩ := hdata _ a.2
    filter_upwards [ae_smoothJet_comp hid (hU.isLocalFrameOn_stretchFrame (hρ a.1)) hR, hD]
      with x h1 h2 hx
    rw [h1 hx, h2, hj0]
    have hsum : (fun y : endPiece hU => R (y : M.carrier) + (F y - R (y : M.carrier))) = F := by
      funext y
      abel
    refine Prod.ext (congrFun hsum x) (funext fun i => ?_)
    refine Eq.trans ?_ (congrArg (fun g => frameDeriv (endFrame hU) i g x) hsum)
    exact (frameDeriv_fun_add (endFrame hU) i
      ((hR.comp contMDiff_subtype_val).mdifferentiableAt (by simp))
      ((hF.sub (hR.comp contMDiff_subtype_val)).mdifferentiableAt (by simp))).symm
  rw [← hlm, tendsto_map'_iff]
  exact tendsto_eLpNorm_seibergWittenAt_glued hG (fun a => hc _ a.2)
    (fun a => N.ae_seibergWittenAt_reference_eq_zero h hU hr hud hκU hR hRU a.1
      (hdata _ a.2).2.2.2.2.2)
    (fun a => (hjet a).mono fun x hx hxs _ => by
      rw [hx hxs]
      exact N.seibergWittenAt_endPiece_eq_zero h hU hu hκp hw hwu hform hf hF hFp x)
    hD4 (hδ.comp hl) hA

include hwd hflim hRU hw hwu hf hFp hD hδ hdata hone hc hu hr h in
/-- **The inverses at the glued configurations have one bound.** -/
theorem exists_inverse_glued [Finite ι] :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      (∀ᶠ a in atTop, ∀ T : ↥(frameSobolevJets V₈
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))) →L[ℝ]
          Lp TripleSpace 2 (frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)),
        (∀ J, T J =ᵐ[frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)]
          fun y => tripleEquiv (linearizationSymbol
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u y
              ((c a).1 y).1.1 ((c a).1 y).1.2 (J.1 y))) →
        Function.Bijective T ∧ ∀ J, ‖J‖ ≤ c₀ * ‖T J‖) := by
  have hρ := fun a => isNeckProfile_cappedProfile a
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).isOpen.locallyCompactSpace
  -- the necks from `N₀` on
  let G := {a : ℝ // N₀ ≤ a}
  set l : Filter G := comap Subtype.val atTop
  have hmap : range (Subtype.val : G → ℝ) ∈ (atTop : Filter ℝ) := by
    refine mem_of_superset (Ici_mem_atTop N₀) fun a ha => ⟨⟨a, ha⟩, rfl⟩
  have hlm : map Subtype.val l = (atTop : Filter ℝ) := map_comap_of_mem hmap
  have hl : Tendsto (Subtype.val : G → ℝ) l atTop := tendsto_comap
  obtain ⟨c₀, hc₀, hinv⟩ := N.exists_eventually_bijective_glued h hr hU hu hw hwu
    (T := fun _ => 1) hwd hflim hf (c' := F) hFp (m := fun a : G => a.1)
    (fun a => (hdata _ a.2).1) (fun a => (hdata _ a.2).2.1) (fun a => (hdata _ a.2).2.2.1)
    (fun a => (hdata _ a.2).2.2.2.1) (fun a => (hdata _ a.2).2.2.2.2.1)
    (fun a => (hdata _ a.2).2.2.2.2.2) (fun K hK => hl.eventually (hone K hK)) (hδ.comp hl)
    (F := R) (fun y hy _ => hRU y hy)
    (R := fun a : G => Manifold.FrameHodge.smoothJet (hU.isLocalFrameOn_stretchFrame (hρ a.1)) hR)
    (fun a => (Manifold.FrameHodge.coeFn_smoothJet _ hR).mono fun y hy => by rw [hy])
    (g := D) (hD.mono fun x hx => by rw [hx]; exact (add_sub_cancel _ _).symm)
    (c := fun a : G => c a.1) (fun a => hc _ a.2)
  refine ⟨c₀, hc₀, ?_⟩
  rw [← hlm, eventually_map]
  exact hinv

include hw hwu hwd hflim hF hFp hD hdata hc hu hr h in
/-- **The spinors of the glued configurations have one bound.** -/
theorem exists_norm_spinor_glued_le [Finite ι] :
    ∃ B : ℝ, ∀ a, N₀ ≤ a → ∀ᵐ x ∂frameVolume
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame),
        ‖((c a).1 x).1.1‖ ≤ B := by
  obtain ⟨BR, hBR⟩ := (isCompact_univ.image (continuous_norm.comp
    (continuous_fst.comp hR.continuous))).bddAbove
  obtain ⟨K, hK, hKε⟩ := N.exists_compact_norm_sub_le h hU hw hwu (T := fun _ => 1) hwd hFp hflim
    one_pos
  obtain ⟨BK, hBK⟩ := (hK.image (continuous_norm.comp hF.continuous)).bddAbove
  set BF := max BK (1 + 2 * Real.sqrt r)
  have hFB : ∀ x, ‖(F x).1‖ ≤ BF := fun x => by
    refine (norm_fst_le _).trans ?_
    by_cases hx : x ∈ K
    · exact (hBK (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine (norm_le_norm_sub_add _ (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ))).trans
        (add_le_add (hKε x hx).2.2 (le_of_eq ?_))
      rw [Prod.norm_def, norm_zero, Quaternion.norm_coe, Real.norm_eq_abs,
        max_eq_left (abs_nonneg _), abs_of_pos (by positivity)]
  have hBR0 : ∀ y, ‖(R y).1‖ ≤ max BR 0 := fun y =>
    (hBR (mem_image_of_mem _ (mem_univ y))).trans (le_max_left _ _)
  have hDB : ∀ᵐ x ∂frameVolume (endFrame hU), ‖(D.1 x).1.1‖ ≤ max (BF + max BR 0) 0 :=
    hD.mono fun x hx => by
      rw [hx]
      exact ((norm_sub_le _ _).trans (add_le_add (hFB x) (hBR0 _))).trans (le_max_left _ _)
  refine ⟨max BR 0 + max (BF + max BR 0) 0, fun a ha => ?_⟩
  obtain ⟨hj0, hid, hcut, -⟩ := hdata a ha
  have hρ := isNeckProfile_cappedProfile a
  have hG : IsGlueing (hU.isLocalFrameOn_stretchFrame hρ) hU.isLocalFrameOn_endFrame u
      (fun y : endPiece hU => (u (y : M.carrier) : E₃)) 0 0 (j a) (δ a) (χ a) (χ' a) univ :=
    ⟨hid, hcut, hu, fun x _ => by rw [hU.direction_endFrame, hU.direction_stretchFrame hρ, hj0],
      fun _ _ _ => rfl, MeasurableSet.univ, fun x _ hx => absurd (mem_univ x) hx⟩
  exact IsGlued.ae_norm_spinor_le hG (hc a ha) (le_max_right _ _)
    ((Manifold.FrameHodge.coeFn_smoothJet _ hR).mono fun y hy => by rw [hy]; exact hBR0 y) hDB

include hκ hκU hκp hR hRU hw hwu hwd hform hf hflim hF hFp hD hδ hdata hone hc hud hu hr h in
/-- **The glued configurations are approximate monopoles with bounded inverses**, and monopoles
near them move into their slices, uniformly along the necks. -/
theorem exists_glued_bounds [ConnectedSpace M.carrier] [Finite ι] :
    Tendsto (fun a => eLpNorm (fun y => seibergWittenAt
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
      (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
        (cappedProfile a)) y ((c a).1 y)) 2
      (frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)))
      atTop (𝓝 0) ∧
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      (∀ᶠ a in atTop, ∀ T : ↥(frameSobolevJets V₈
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))) →L[ℝ]
          Lp TripleSpace 2 (frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)),
        (∀ J, T J =ᵐ[frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)]
          fun y => tripleEquiv (linearizationSymbol
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u y
              ((c a).1 y).1.1 ((c a).1 y).1.2 (J.1 y))) →
        Function.Bijective T ∧ ∀ J, ‖J‖ ≤ c₀ * ‖T J‖) ∧
      ∀ ρ > 0, ∃ ε > 0, ∀ᶠ a in atTop, ∀ m,
        IsMonopole (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
          (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ)
            κ (cappedProfile a)) m →
        ‖m - c a‖ ≤ ε → ∃ k, ‖k‖ ≤ ρ ∧
          IsInSlice (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u (c a) k ∧
          GaugeEquivalent (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u m
            (c a + k) := by
  have hρ := fun a => isNeckProfile_cappedProfile a
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hU) := (endPiece hU).isOpen.locallyCompactSpace
  -- the necks from `N₀` on
  set η := fun a : ℝ => stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
    (frameTwoForm N.isFrame κ) κ (cappedProfile a)
  have hres := N.tendsto_residual_glued h hU hu hr hud hκU hκp hR hRU hw hwu hform hf hF hFp hD hδ
    hdata hone hc
  obtain ⟨c₀, hc₀, hinv⟩ := N.exists_inverse_glued h hU hu hr hR hRU hw hwu hwd hf hflim hFp hD
    hδ hdata hone hc
  refine ⟨hres, c₀, hc₀, hinv, ?_⟩
  -- the bounds of the spinors
  obtain ⟨B₁, hB₁⟩ := (isCompact_univ.image (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hκ.1.continuous).pow 2 :
      Continuous fun x => ∑ i, κ x i ^ 2)).bddAbove
  obtain ⟨Bm, -, hBm⟩ := hU.exists_norm_spinor_le finrank_euclideanSpace_fin hu B₁
  obtain ⟨Bc, hBc⟩ := N.exists_norm_spinor_glued_le h hU hu hr hR hw hwu hwd hflim hF hFp hD
    hdata hc
  intro ρ₁ hρ₁
  obtain ⟨ε, hε, hev⟩ := forall_exists_eventually_isInSlice (ι := Unit) (l := (atTop : Filter ℝ))
    finrank_euclideanSpace_fin (he := fun a => hU.isLocalFrameOn_stretchFrame (hρ a))
    (u := fun _ => u) (η := η) (fun _ => hu) (c := fun a _ => c a)
    (B := max Bm Bc) hc₀
    (fun _ => hinv) (fun _ => hres)
    ((eventually_ge_atTop N₀).mono fun a ha _ =>
      (hBc a ha).mono fun x hx => hx.trans (le_max_right _ _))
    (Eventually.of_forall fun a m hm => (hBm _ (hρ a) _
      (N.contMDiff_stretchedForm_apply h hκU hκ (hρ a))
      (fun x => le_of_eq_of_le (Finset.sum_congr rfl fun k _ => by
        rw [N.stretchedForm_apply_eq h hκU (hρ a)]) (hB₁ (mem_image_of_mem _ (mem_univ x)))) m
      hm).mono fun x hx => hx.trans (le_max_left _ _)) ρ₁ hρ₁
  exact ⟨ε, hε, hev.mono fun a ha m hm hd => ha () m hm hd⟩

end Bounds

end SeibergWitten.TorsionSide.TorusCut.Neck

end
