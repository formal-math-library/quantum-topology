/-
Strips in a manifold over a map that is framed by the tangent bundle and a line.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingSection

/-!
# Framed sections

Let a map of complex manifolds have a complex frame that identifies the sum of the tangent bundle of
the first and a line with the pullback of that of the second.  The map need not be holomorphic, nor
an immersion.  If the frame carries the tangent spaces of two subsets, with two lines that cross, to
those of two others, then representatives of discs in the first manifold give such in the second,
whose operator is that in the first and the normal form of a crossing.

## Main definitions

* `RefinedNotions.SignedNaturality.IsSectionFrameAt`: smooth complex frames along a map.
* `RefinedNotions.SignedNaturality.IsFramedSection`: framed sections.

## Main results

* `RefinedNotions.SignedNaturality.IsFramedSection.exists_productRep`: the representatives.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (extendCoord restrictCoord extendBorder IsSplitOff)
open Supplements.ContactIndependence
open SeidelSmith (crossedClass image_blockMap)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin (d + 1) → ℂ) X]

/-- The representative over the map `j` with the frame `E`: the added coordinate turns by the angle
`θ` from the one edge to the other. -/
def productRep (θ : ℝ) (j : Z → X) (E : Z → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ))
    (r : StripRep d Z) : StripRep (d + 1) X :=
  (fun p => j (r.map p),
    fun p => E (r.map p) *
      blockMap (lastSplitting d) (r.frame p) (TR.endRotation (fun _ => θ) p.1),
    fun p => blockMap (lastSplitting d) (r.coframe p) (TR.endRotation (fun _ => θ) (-p.1)) *
      Ring.inverse (E (r.map p)),
    fun p => blockMap (lastSplitting d) (r.potential p) (diagI fun _ => θ))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ X]

/-- The field `E` is near `z` a smooth complex frame, along the map `j`, of the sum of the tangent
bundle and a line. -/
structure IsSectionFrameAt (j : Z → X) (E : Z → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) (z : Z) :
    Prop where
  contMDiffAt : ∀ (u : Fin d → ℂ) (w : Fin 1 → ℂ),
    ContMDiffAt (𝓘(ℝ, Fin d → ℂ).tangent.prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
      (fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) Z × (Fin 1 → ℂ) =>
        (⟨j a.1.1, E a.1.1 ((lastSplitting d).inl a.1.2 + (lastSplitting d).inr a.2)⟩ :
          TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) X)) (⟨z, u⟩, w)
  isUnit : IsUnit (E z)
  commute : Commute (E z) (Gauge.mulI (d + 1))

/-- The map `j` with the frame `E` is a *framed section* with the angle `θ`: the frame carries the
tangent spaces of `Aα` and `Aβ`, each with a line in the added coordinate, to those of `Tα` and
`Tβ`.  The line of `Tβ` is real, that of `Tα` is turned by `θ`. -/
structure IsFramedSection (θ : ℝ) (j : C(Z, X))
    (E : Z → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) (Aα Aβ : Set Z) (Tα Tβ : Set X) :
    Prop where
  isFrame : ∀ z, IsSectionFrameAt j E z
  isGeneric : IsGeneric fun _ : Fin 1 => θ
  mapsTo_fst : MapsTo j Aα Tα
  mapsTo_snd : MapsTo j Aβ Tβ
  tangent_fst : ∀ z ∈ Aα, tangentVectors Tα (j z) = E z ''
    {u | (lastSplitting d).fst u ∈ tangentVectors Aα z ∧
      (lastSplitting d).snd u ∈ TR.endRotation (fun _ => θ) 1 '' realVectors 1}
  tangent_snd : ∀ z ∈ Aβ, tangentVectors Tβ (j z) = E z ''
    {u | (lastSplitting d).fst u ∈ tangentVectors Aβ z ∧ (lastSplitting d).snd u ∈ realVectors 1}

variable {θ : ℝ} {j : C(Z, X)} {E : Z → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} {Aα Aβ : Set Z}
  {Tα Tβ : Set X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ X] in
/-- **The coefficient of the operator**, for the complex structures. -/
theorem lead_productRep (hu : ∀ z, IsUnit (E z)) (hI : ∀ z, Commute (E z) (Gauge.mulI (d + 1)))
    (r : StripRep d Z) (p : ℝ × ℝ) :
    lead (productRep θ j E r) (complexStructurePath X) p =
      blockMap (lastSplitting d) (lead r (complexStructurePath Z) p) (Gauge.mulI 1) := by
  have h1 : TR.endRotation (fun _ : Fin 1 => θ) (-p.1) * Gauge.mulI 1 *
      TR.endRotation (fun _ => θ) p.1 = Gauge.mulI 1 := by
    rw [mul_assoc, ← (commute_endRotation (fun _ : Fin 1 => θ) p.1).eq, ← mul_assoc]
    refine ContinuousLinearMap.ext fun v => ?_
    exact TR.endRotation_neg_apply (fun _ : Fin 1 => θ) p.1 _
  show blockMap (lastSplitting d) (r.coframe p) (TR.endRotation (fun _ => θ) (-p.1)) *
      Ring.inverse (E (r.map p)) * (Gauge.mulI (d + 1) * (E (r.map p) *
        blockMap (lastSplitting d) (r.frame p) (TR.endRotation (fun _ => θ) p.1))) = _
  rw [← mul_assoc (Gauge.mulI (d + 1)), ← (hI _).eq, mul_assoc (E _), mul_assoc,
    ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ (hu _), one_mul, ← blockMap_mulI,
    blockMap_mul, blockMap_mul, ← mul_assoc (TR.endRotation _ _), h1]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ X] in
/-- **An operator with the normal form of a crossing added splits.** -/
theorem isSplitOff_fieldOperator {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A' B' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}
    (hA : ∀ p ∈ strip, A' p = blockMap (lastSplitting d) (A p) (Gauge.mulI 1))
    (hB : ∀ p ∈ strip, B' p = blockMap (lastSplitting d) (B p) (diagI fun _ => θ)) :
    IsSplitOff Fin.castSuccEmb (fieldOperator A B) (fieldOperator A' B') := by
  have hinc : ∀ ξ : ℝ × ℝ → Fin d → ℂ,
      extendCoord Fin.castSuccEmb ∘ ξ = fun p => (lastSplitting d).inl (ξ p) := fun ξ =>
    funext fun p => extendCoord_castSucc (ξ p)
  have hfst : ∀ ξ, ContDiffOn ℝ ∞ ξ strip →
      fieldOperator A B (fun p => (lastSplitting d).fst (ξ p)) =
        fun p => (lastSplitting d).fst (fieldOperator A' B' ξ p) := fun ξ =>
    fieldOperator_comp _ (fun p hp v => by rw [hA p hp, fst_blockMap])
      fun p hp v => by rw [hB p hp, fst_blockMap]
  have hsnd : ∀ ξ, ContDiffOn ℝ ∞ ξ strip →
      fieldOperator (fun _ => Gauge.mulI 1) (fun _ => diagI fun _ => θ)
          (fun p => (lastSplitting d).snd (ξ p)) =
        fun p => (lastSplitting d).snd (fieldOperator A' B' ξ p) := fun ξ =>
    fieldOperator_comp _ (fun p hp v => by rw [hA p hp, snd_blockMap])
      fun p hp v => by rw [hB p hp, snd_blockMap]
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => (hfst ξ hξ.1.2.1).symm, fun ξ hξ h0 t => funext fun q => ?_⟩
  · rw [hinc, hinc]
    exact fieldOperator_comp _ (fun p hp v => by rw [hA p hp, blockMap_inl])
      (fun p hp v => by rw [hB p hp, blockMap_inl]) hξ.1.2.1
  have hξc := (stripShift_mem_stripSections t hξ).1.2.1
  have hz : fieldOperator A B 0 = 0 := (isLinearMap_fieldOperator A B).map_zero
  have h1 : ∀ q, (lastSplitting d).fst (ξ q) = 0 := fun q => congrFun h0 q
  have e1 := (hfst ξ hξ.1.2.1).symm.trans ((congrArg _ (funext h1)).trans hz)
  have e1' := (hfst _ hξc).symm.trans ((congrArg _ (funext fun q => h1 _)).trans hz)
  have e2 := hsnd ξ hξ.1.2.1
  have e2' := (hsnd _ hξc).symm.trans (fieldOperator_stripShift (fun _ => Gauge.mulI 1)
    (fun _ => diagI fun _ => θ) t fun q => (lastSplitting d).snd (ξ q))
  rw [← (lastSplitting d).inl_add_inr (fieldOperator A' B' (stripShift t ξ) q),
    ← (lastSplitting d).inl_add_inr (stripShift t (fieldOperator A' B' ξ) q)]
  exact congrArg₂ (fun v w => (lastSplitting d).inl v + (lastSplitting d).inr w)
    ((congrFun e1' q).trans (congrFun e1 (q.1, q.2 - t)).symm)
    ((congrFun e2' q).trans (congrFun e2 (q.1, q.2 - t)))

namespace IsFramedSection

variable (h : IsFramedSection θ j E Aα Aβ Tα Tβ)
include h

/-- **The frame is smooth and invertible.** -/
theorem isFramed_productRep {r : StripRep d Z} (hr : r.IsFramed) :
    (productRep θ j E r).IsFramed := by
  refine ⟨fun p hp => ?_, ?_⟩
  · have h1 := (h.isFrame (r.map p)).isUnit
    have h2 : ∀ s, TR.endRotation (fun _ : Fin 1 => θ) (-s) * TR.endRotation (fun _ => θ) s = 1 :=
      fun s => ContinuousLinearMap.ext fun v => TR.endRotation_neg_apply _ s v
    have h3 := h2 (-p.1)
    rw [neg_neg] at h3
    constructor
    · show E (r.map p) * blockMap _ (r.frame p) (TR.endRotation _ p.1) *
        (blockMap _ (r.coframe p) (TR.endRotation _ (-p.1)) * Ring.inverse (E (r.map p))) = 1
      rw [mul_assoc, ← mul_assoc (blockMap _ _ _), blockMap_mul, h3,
        show r.frame p * r.coframe p = 1 from (hr.1 p hp).1, blockMap_one, one_mul,
        Ring.mul_inverse_cancel _ h1]
    · show blockMap _ (r.coframe p) (TR.endRotation _ (-p.1)) * Ring.inverse (E (r.map p)) *
        (E (r.map p) * blockMap _ (r.frame p) (TR.endRotation _ p.1)) = 1
      rw [mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ h1, one_mul,
        blockMap_mul, h2, show r.coframe p * r.frame p = 1 from (hr.1 p hp).2, blockMap_one]
  · have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + 1) → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun a : (ℝ × ℝ) × (Fin (d + 1) → ℂ) =>
          (⟨r.map a.1, r.frame a.1 ((lastSplitting d).fst a.2)⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) Z)) (strip ×ˢ univ) :=
      hr.2.comp (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
        ((lastSplitting d).fst.contDiff.comp contDiff_snd))).contMDiffOn fun a ha =>
          ⟨ha.1, mem_univ _⟩
    have h2 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + 1) → ℂ)) 𝓘(ℝ, Fin 1 → ℂ) ∞
        (fun a : (ℝ × ℝ) × (Fin (d + 1) → ℂ) =>
          TR.endRotation (fun _ => θ) a.1.1 ((lastSplitting d).snd a.2)) (strip ×ˢ univ) :=
      (contMDiff_iff_contDiff.2 (((TR.contDiff_endRotation _).comp
        (contDiff_fst.comp contDiff_fst)).clm_apply
          ((lastSplitting d).snd.contDiff.comp contDiff_snd))).contMDiffOn
    exact fun a ha => ((h.isFrame _).contMDiffAt _ _).comp_contMDiffWithinAt a
      ((h1 a ha).prodMk (h2 a ha))

/-- **The ends** of a representative over one that stands still. -/
theorem hasEnd_productRep {r : StripRep d Z} {z : Z} {σ : ℤˣ} {R : ℝ}
    {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC : IsUnit C) (a : Fin d → ℝ)
    (hr : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map p = z ∧ r.frame p = C * TR.endRotation a p.1 ∧ r.potential p = diagI a) :
    (productRep θ j E r).HasEnd (j z) σ := by
  refine hasEnd_of_still (R := R) (C := E z * blockMap (lastSplitting d) C 1)
    ((h.isFrame z).isUnit.mul (SeidelSmith.isUnit_blockMap _ hC isUnit_one)) (withAngle θ a)
    fun p hp hR => ?_
  obtain ⟨h1, h2, h3⟩ := hr p hp hR
  refine ⟨congrArg j h1, ?_, ?_⟩
  · show E (r.map p) * blockMap _ (r.frame p) _ = _
    rw [h1, h2, endRotation_withAngle, mul_assoc, blockMap_mul, one_mul]
  · show blockMap _ (r.potential p) _ = _
    rw [h3, diagI_withAngle]

variable {x y : Z} {φ : WhitneyClass Aα Aβ x y}

/-- **The class** of the representative. -/
theorem isOver_productRep {r : StripRep d Z} (hr : r.IsOver φ)
    (hx : (productRep θ j E r).HasEnd (j x) (-1)) (hy : (productRep θ j E r).HasEnd (j y) 1) :
    (productRep θ j E r).IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) := by
  have hfr := h.isFramed_productRep (r := r) ⟨hr.2.1, hr.2.2.1⟩
  obtain ⟨u, hu, hφ, hmap⟩ := hr.1
  refine ⟨⟨j.comp u, MaslovTransport.isWhitneyDisk_comp j h.mapsTo_fst h.mapsTo_snd rfl rfl hu,
      hφ ▸ rfl, fun p hp => ?_⟩, hfr.1, hfr.2,
    (contDiff_blockMap _ _).comp_contDiffOn hr.2.2.2.1, fun t => ?_, hx, hy⟩
  · show j (r.map p) = _
    rw [hmap p hp]
    exact (MaslovTransport.diskExtension_comp j u _).symm
  · obtain ⟨h1, h0⟩ := map_edge_mem hr t
    obtain ⟨e1, e0⟩ := hr.2.2.2.2.1 t
    constructor
    · show (fun v => E (r.map (1, t)) (blockMap _ (r.frame (1, t)) (TR.endRotation _ 1) v)) ''
        realVectors (d + 1) = tangentVectors Tα (j (r.map (1, t)))
      rw [h.tangent_fst _ h1, ← e1, ← image_image, image_blockMap]
    · show (fun v => E (r.map (0, t)) (blockMap _ (r.frame (0, t)) (TR.endRotation _ 0) v)) ''
        realVectors (d + 1) = tangentVectors Tβ (j (r.map (0, t)))
      rw [h.tangent_snd _ h0, ← e0, ← image_image, image_blockMap, TR.endRotation_zero]
      simp

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Z] [T2Space Z]

/-- **Products of discs.**  Every class of discs has a representative with one over the map whose
operator is the sum of its operator and the normal form of a crossing, so that the two have the
same framings. -/
theorem exists_productRep (hfl : HasFlatCharts (d := d) Aα Aβ) {F : FramedTori (d := d) Aα Aβ}
    (hF : F.ExtendsLocally) (hJ : IsTamedPath (d := d) Aα Aβ (complexStructurePath Z))
    (hx : x ∈ Aα ∩ Aβ) (hy : y ∈ Aα ∩ Aβ) (φ : WhitneyClass Aα Aβ x y) :
    ∃ (r : StripRep d Z) (r' : StripRep (d + 1) X) (b : StripBorder d), r.IsOver φ ∧
      r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) ∧
      (∀ p, r'.map p = j (r.map p) ∧ ∀ v, r'.frame p (extendCoord Fin.castSuccEmb v) =
        E (r.map p) ((lastSplitting d).inl (r.frame p v))) ∧
      IsSplitOff Fin.castSuccEmb (r.operator (complexStructurePath Z))
        (r'.operator (complexStructurePath X)) ∧
      b.IsFraming (r.operator (complexStructurePath Z)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      (extendBorder Fin.castSuccEmb b).IsFraming (r'.operator (complexStructurePath X))
        (stripSections (d + 1)) (stripTargets (d + 1)) (stripForms (d + 1)) := by
  obtain ⟨k, R, r, hR, hr, hst, -, -, -, hend⟩ := exists_isOver_static hfl hF hx hy φ 0
  obtain ⟨b, hb⟩ := hJ.exists_framing hF hr
  obtain ⟨u, hu, -, hmap⟩ := hr.1
  have hmap' : ∀ p ∈ strip, r.map p = stripForm u p := fun p hp =>
    (hmap p hp).trans (diskExtension_stripPoint_eq u p)
  have hC : ∀ z ∈ Aβ, IsUnit ((F.frameβ z).restrictScalars ℝ) := fun z hz =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β z hz)
  have hl := lead_productRep (θ := θ) (j := j) (fun z => (h.isFrame z).isUnit)
    (fun z => (h.isFrame z).commute) r
  refine ⟨r, productRep θ j E r, b, hr, h.isOver_productRep hr
    (h.hasEnd_productRep (R := R) (hC x hx.2) (shiftEnd 0 (F.angle x)) fun p hp hp2 => ?_)
    (h.hasEnd_productRep (R := R) (hC y hy.2) (shiftEnd k (F.angle y)) fun p hp hp2 => ?_),
    fun p => ⟨rfl, fun v => ?_⟩, ?_, hb, ?_⟩
  · have h1 : p.2 ≤ -R := by simpa using le_neg.1 (by simpa using hp2)
    exact ⟨(hmap' p hp).trans (stripForm_eq_of_le_neg hu hmap' hst hp.1
      (by rwa [abs_of_nonneg hR])), (hend p.1 hp.1 p.2).1 h1⟩
  · have h1 : R ≤ p.2 := by simpa using hp2
    exact ⟨(hmap' p hp).trans (stripForm_eq_of_le hu hmap' hst hp.1
      (by rwa [abs_of_nonneg hR])), (hend p.1 hp.1 p.2).2 h1⟩
  · rw [extendCoord_castSucc]
    exact congrArg (E (r.map p)) (blockMap_inl _ _ _ v)
  · rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
    exact isSplitOff_fieldOperator (fun p _ => hl p) fun p _ => rfl
  · rw [extendBorder_eq extendCoord_castSucc restrictCoord_castSucc, operator_eq_fieldOperator]
    exact isFraming_liftBorder _ h.isGeneric (fun p _ => hl p) (fun p _ => rfl)
      (operator_eq_fieldOperator r _ ▸ hb)

end IsFramedSection

end RefinedNotions.SignedNaturality
