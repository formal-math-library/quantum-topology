import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Handlebody
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingBox
import Canon.Other.Proofs.Lemmas.Skein.Stacking
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.StraightMeridian

/-!
# The loop round the right puncture is a meridian of the model pretzel knot

In the thickened twice-punctured disc the right puncture is the chord of the model knot, so the
vertically framed loop round it, stacked on any link, adds a meridian of the knot to that link.

## Main results

* `Canon.PretzelTwoThree.exists_isMeridianExtension_map_loopRight`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology
open Canon.Skein (twicePuncturedDisc thickeningOrientation horizontalVec horizontalPart unitLoop
  spaceFramedPoint vertical)
open Canon.Skein.TwicePuncturedDisc (discModel spaceModel discToSpace discToSpace_mem
  contMDiff_discToSpace differential_discToSpace)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point of space as planar coordinates and a height. -/
private def tripleCoord : E →L[ℝ] (ℝ × ℝ) × ℝ :=
  ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).prod
    (EuclideanSpace.proj (2 : Fin 3))

private lemma injective_tripleCoord : Injective tripleCoord := fun a b h => by
  simp [tripleCoord, Prod.ext_iff] at h
  ext i
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

lemma handlebodyVector_rightPuncture (t : ℝ) :
    handlebodyVector ((2, 0), t) = chordVector (chordHeight t) := by
  have hz : Complex.equivRealProdCLM.symm ((2 : ℝ), (0 : ℝ)) = (2 : ℂ) := by
    apply Complex.ext <;> simp
  have hv : discCoord 2 = ((4 / 5 : ℝ) : ℂ) := by rw [discCoord]; norm_num
  have hn : ‖((4 / 5 : ℝ) : ℂ)‖ = 4 / 5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hs : sideCoord ((2, 0), t) = 0 := by
    rw [sideCoord, hz, hv, hn]; norm_num [annulusHeight]
  ext i
  fin_cases i <;>
    simp [handlebodyVector, chordVector, circleCoord, hz, hv, hs, chordPhase, Complex.exp_re,
      Complex.exp_im]

/-- Over the disc with the right puncture filled in, exactly the line over that puncture goes to
the model knot. -/
lemma toSphereThree_handlebodyMap_mem_iff {n : ℤ} {p : (ℝ × ℝ) × ℝ} (hp : p ∈ filledRegion) :
    toSphereThree (handlebodyMap p) ∈ (modelKnot n).1.sphereImage ↔ p.1 = (2, 0) := by
  rw [mem_sphereImage_modelKnot_iff (by
    rw [coe_toSphereThree_handlebodyMap hp]; exact sideCoord_sq_lt hp),
    coe_toSphereThree_handlebodyMap hp]
  refine ⟨fun h => fst_eq_of_handlebodyVector_eq hp h, fun h => ?_⟩
  obtain ⟨p₁, t⟩ := p
  obtain rfl : p₁ = (2, 0) := h
  rw [handlebodyVector_rightPuncture]
  rfl

/-- The right loop stacked on a link adds, up to isotopy, a meridian of the model knot to a link
isotopic to the given one. -/
theorem exists_isMeridianExtension_map_loopRight (n : ℤ)
    (L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)) :
    ∃ L' U, L'.IsIsotopic (L.map (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n)
        (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv) ∧
      (modelKnot n).IsMeridianExtension L' U ∧
      U.IsIsotopic ((Skein.TwicePuncturedDisc.loopRight.flatLift.stack L).map
        (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n)
        (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv) := by
  set hs := contMDiff_handlebodyEmbedding n
  set hi := injective_handlebodyEmbedding n
  set hd' := (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv
  set γ := Skein.TwicePuncturedDisc.loopRight.flatLift with hγ
  obtain ⟨Γ, hΓ, h0, h1, -⟩ := γ.exists_isSmoothFamily_scaleFraming (c := 2) (by norm_num)
  set γ' := hΓ.member 1 with hγ'
  have hγi : γ.IsIsotopic γ' :=
    .trans _ (hΓ.member 0) _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i =>
      funext fun t => h0 i t) hΓ.isIsotopic
  set μ := (γ'.map Skein.contMDiff_raise Skein.raise_injective
    Skein.injective_mfderiv_raise).map hs hi hd' with hμdef
  set L' := (L.map Skein.contMDiff_lower Skein.lower_injective
    Skein.injective_mfderiv_lower).map hs hi hd' with hL'def
  have hd : Disjoint L'.image μ.image := by
    rw [hμdef, hL'def, FramedLink.image_map, FramedLink.image_map, FramedLink.image_map,
      FramedLink.image_map]
    exact (disjoint_image_iff hi).2 (Skein.disjoint_range_raise_lower.symm.mono
      (image_subset_range _ _) (image_subset_range _ _))
  set q₀ : E := !₂[2, 0, 3 / 4] with hq₀
  set W : Set E := {q | (q 0 - 2) ^ 2 + q 1 ^ 2 < 2 ∧ q 2 ∈ Ioo (1 / 2 : ℝ) 1}
  have hW : IsOpen W := by
    refine (?_ : IsOpen ({q : E | (q 0 - 2) ^ 2 + q 1 ^ 2 < 2} ∩
      (fun q : E => q 2) ⁻¹' Ioo (1 / 2 : ℝ) 1))
    exact     (isOpen_lt (f := fun q : E => (q 0 - 2) ^ 2 + q 1 ^ 2) (g := fun _ => 2) (by fun_prop)
      continuous_const).inter
      ((isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 1)).preimage (f := fun q : E => q 2) (by fun_prop))
  have hWr : ∀ q ∈ W, tripleCoord q ∈ filledRegion := fun q hq => by
    obtain ⟨hq1, hq2, hq3⟩ := hq
    refine ⟨?_, fun e => ?_, by simp [tripleCoord]; constructor <;> linarith⟩
    · simp [tripleCoord]
      have : q 0 < 2 + 3 / 2 := by nlinarith [sq_nonneg (q 1)]
      nlinarith
    · simp [tripleCoord, Prod.ext_iff] at e
      rw [e.1, e.2] at hq1
      norm_num at hq1
  have hvec : ∀ q ∈ W, (toSphereThree (handlebodyMap (tripleCoord q))).1 =
      handlebodyVector (tripleCoord q) := fun q hq =>
    coe_toSphereThree_handlebodyMap (hWr q hq)
  have hpoint : ∀ q ∈ W, ∀ q' ∈ filledRegion,
      handlebodyVector q' = handlebodyVector (tripleCoord q) → q' = tripleCoord q :=
    fun q hq q' hq' e => by
      rw [← handlebodyInv_handlebodyVector hq', e, handlebodyInv_handlebodyVector (hWr q hq)]
  have hfd : ∀ q ∈ W, HasFDerivAt (fun q => handlebodyMap (tripleCoord q))
      ((fderiv ℝ handlebodyMap (tripleCoord q)).comp tripleCoord) q := fun q hq =>
    ((contDiffAt_handlebodyMap (hWr q hq)).differentiableAt (by simp)).hasFDerivAt.comp q
      tripleCoord.hasFDerivAt
  obtain ⟨U, hU, hiso⟩ := Knot.exists_isMeridianExtension_union_chartCircle (K := modelKnot n)
    (Φ := fun q => handlebodyMap (tripleCoord q)) hW
    (fun q hq => ((contDiffAt_handlebodyMap (hWr q hq)).comp q
      tripleCoord.contDiff.contDiffAt).contDiffWithinAt)
    (fun a ha b hb e => injective_tripleCoord (hpoint b hb _ (hWr a ha) (by
      rw [← hvec a ha, ← hvec b hb]; simp only at e; rw [e])))
    (fun q hq => by
      rw [(hfd q hq).fderiv]
      exact (injective_fderiv_handlebodyMap (hWr q hq)).comp injective_tripleCoord)
    (q₀ := q₀) (r := 1) one_pos
    (fun z hz => by
      have h2 : ‖z‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h2
      refine ⟨?_, ?_⟩ <;> simp [hq₀]
      · nlinarith
      · norm_num)
    (fun q hq => by
      rw [← toSphereThree_injective.mem_set_image, ← Link.sphereImage,
        toSphereThree_handlebodyMap_mem_iff (hWr q hq), Skein.horizontalPart_apply]
      simp [tripleCoord, hq₀, Prod.ext_iff, Complex.ext_iff, sub_eq_zero])
    (L := L') (μ := μ)
    (fun p hp q hq e => by
      rw [hL'def, FramedLink.image_map, FramedLink.image_map, image_image] at hp
      obtain ⟨x, -, rfl⟩ := hp
      have e' := congrArg Subtype.val e
      rw [hvec q hq, coe_handlebodyEmbedding] at e'
      have := congrArg Prod.snd
        (hpoint q hq _ (discToSpace_mem_filledRegion _) e'.symm)
      simp [discToSpace, Skein.lower, tripleCoord] at this
      linarith [hq.2.1, x.2.2.2])
    (by
      -- the framed circle in space
      set S : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun p => (p.1, (1 + p.2) / 2) with hS
      set γ₀ : ℝ → twicePuncturedDisc × openUnitInterval := fun t =>
        (Skein.TwicePuncturedDisc.loopRight t, middleHeight) with hγ₀
      have hband : ∀ (i : Fin γ.numComponents) t, scaleFraming discModel 2 (γ.band i t) =
          ⟨γ₀ t, (2 : ℝ) • (((0, 0), 1) : (ℝ × ℝ) × ℝ)⟩ := fun _ _ => rfl
      have hpt : ∀ t : ℝ, S (discToSpace (γ₀ t)) =
          tripleCoord (q₀ + horizontalVec ((1 : ℝ) * unitLoop t)) := fun t => by
        simp [hS, hγ₀, discToSpace, tripleCoord, hq₀, Skein.TwicePuncturedDisc.loopRight,
          Skein.TwicePuncturedDisc.circleCurve, Skein.TwicePuncturedDisc.curveOfPlane,
          Skein.TwicePuncturedDisc.circlePoint, Skein.unitLoop_eq, Complex.exp_re, Complex.exp_im,
          middleHeight, Prod.ext_iff]
        norm_num
      have hmemW : ∀ t : ℝ, q₀ + horizontalVec ((1 : ℝ) * unitLoop t) ∈ W := fun t => by
        have h2 : ‖((1 : ℝ) : ℂ) * unitLoop t‖ ^ 2 = 1 := by simp [Skein.norm_unitLoop]
        rw [Complex.sq_norm, Complex.normSq_apply] at h2
        refine ⟨?_, ?_⟩ <;> simp [hq₀] at h2 ⊢
        · nlinarith
        · norm_num
      have hdS : ∀ p, HasFDerivAt S
          ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
            ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) p := fun p => by
        refine (hasFDerivAt_fst).prodMk ?_
        simpa [div_eq_inv_mul] using ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_add 1).const_mul
          (2⁻¹ : ℝ)
      have hcomp : (Subtype.val ∘ handlebodyEmbedding n) ∘ Skein.raise =
          toSphereThree ∘ (handlebodyMap ∘ S) ∘ discToSpace := rfl
      have key : ∀ t, tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap discModel (𝓡 3)
          (handlebodyEmbedding n) (tangentMap discModel discModel Skein.raise
            ⟨γ₀ t, (2 : ℝ) • (((0, 0), 1) : (ℝ × ℝ) × ℝ)⟩)) =
          tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint
            (handlebodyMap (tripleCoord (q₀ + horizontalVec ((1 : ℝ) * unitLoop t))))
            (fderiv ℝ (fun q => handlebodyMap (tripleCoord q))
              (q₀ + horizontalVec ((1 : ℝ) * unitLoop t)) vertical)) := fun t => by
        set x := γ₀ t
        have hr : MDifferentiableAt discModel discModel Skein.raise x :=
          Skein.contMDiff_raise.mdifferentiableAt (by simp)
        have hd1 : MDifferentiableAt spaceModel (𝓡 3) (handlebodyMap ∘ S) (discToSpace x) := by
          refine (DifferentiableAt.comp _ ?_ (hdS _).differentiableAt).hasFDerivAt.hasMFDerivAt
            |>.mdifferentiableAt
          rw [hpt t]
          exact (contDiffAt_handlebodyMap (hWr _ (hmemW t))).differentiableAt (by simp)
        have hd2 : MDifferentiableAt discModel spaceModel discToSpace x :=
          contMDiff_discToSpace.mdifferentiableAt (by simp)
        rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
            (hs.mdifferentiableAt (by simp)),
          ← tangentMap_comp_at _ (((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
            (by simp)).comp _ (hs.mdifferentiableAt (by simp))) hr, hcomp,
          tangentMap_comp_at _ (contMDiff_toSphereThree.mdifferentiableAt (by simp))
            (hd1.comp x hd2)]
        refine congrArg (tangentMap (𝓡 3) (𝓡 3) toSphereThree) ?_
        refine Bundle.TotalSpace.ext (congrArg handlebodyMap (hpt t)) (heq_of_eq ?_)
        show differential discModel (𝓡 3) ((handlebodyMap ∘ S) ∘ discToSpace) x
          ((2 : ℝ) • (((0, 0), 1) : (ℝ × ℝ) × ℝ)) = _
        rw [differential_comp hd1 hd2, differential_discToSpace, ContinuousLinearMap.comp_id,
          (hfd _ (hmemW t)).fderiv]
        show mfderiv spaceModel (𝓡 3) (handlebodyMap ∘ S) (discToSpace x) _ = _
        rw [mfderiv_eq_fderiv, fderiv_comp _ (by
            rw [hpt t]; exact (contDiffAt_handlebodyMap (hWr _ (hmemW t))).differentiableAt
              (by simp)) (hdS _).differentiableAt, (hdS _).fderiv, hpt t]
        show fderiv ℝ handlebodyMap _ _ = fderiv ℝ handlebodyMap _ (tripleCoord vertical)
        congr 1
        simp [tripleCoord, vertical]
      rw [hμdef, FramedLink.support_map, FramedLink.support_map, image_image, image_image,
        hγ']
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
        exact ⟨t, (key t).symm.trans (congrArg (fun v => tangentMap (𝓡 3) (𝓡 3) Subtype.val
          (tangentMap discModel (𝓡 3) (handlebodyEmbedding n) (tangentMap discModel discModel
            Skein.raise v))) ((h1 i t).trans (hband i t)).symm)⟩
      · rintro ⟨t, rfl⟩
        let i₀ : Fin γ.numComponents := ⟨0, Nat.one_pos⟩
        exact ⟨_, mem_iUnion.2 ⟨i₀, t, rfl⟩, (congrArg (fun v => tangentMap (𝓡 3) (𝓡 3) Subtype.val
          (tangentMap discModel (𝓡 3) (handlebodyEmbedding n) (tangentMap discModel discModel
            Skein.raise v))) ((h1 i₀ t).trans (hband i₀ t))).trans (key t)⟩)
    hd
  refine ⟨L', U, ?_, hU, ?_⟩
  · refine FramedLink.IsIsotopic.map ?_ hs hi hd'
    have := FramedLink.isIsotopic_map_vmap Skein.lowerHalf L
    simpa [Skein.lower_eq_vmap] using this
  · refine .trans _ _ _ (.symm _ _ hiso) (.trans _ ((γ'.stack L).map hs hi hd') _ ?_
      ((FramedLink.IsIsotopic.stack (.symm _ _ hγi) (.refl L)).map hs hi hd'))
    refine FramedLink.isIsotopic_of_support_eq ?_
    simp only [hμdef, hL'def, FramedLink.stack, FramedLink.support_union, FramedLink.support_map,
      image_union]
    exact union_comm _ _

end Canon.PretzelTwoThree

end
