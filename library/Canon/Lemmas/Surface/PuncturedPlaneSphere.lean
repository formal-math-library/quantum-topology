/-
The punctured plane inside the Riemann sphere.
-/
import Canon.Surface.Punctured
import Canon.Lemmas.Surface.PuncturedPlaneCircle
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The punctured plane as a twice-punctured sphere

The punctured plane `ℂ ∖ {0}` is the Riemann sphere `OnePoint ℂ` with the two points `0` and `∞`
removed.  This file gives the inclusion, shows that it presents the punctured plane as a
punctured surface of genus zero with two punctures, and shows that the unit circle is a small
loop around each of the two punctures.

## Main results

* `Surface.isOfType_onePoint_complex`: the Riemann sphere is a closed surface of genus zero.
* `Surface.PuncturedPlane.isPuncturedSurface_toSphere`: the punctured plane in the Riemann
  sphere is a punctured surface of genus zero with two punctures, `0` and `∞`.
* `Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere` and
  `Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere_infty`: the unit circle is
  a peripheral loop around `0` and around `∞`.
-/

open Set Topology Metric Filter OnePoint

namespace Surface

/-- The Riemann sphere, the one-point compactification of the complex plane, is a closed
orientable surface of genus zero. -/
theorem isOfType_onePoint_complex : IsOfType (OnePoint ℂ) 0 0 0 := by
  have e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  exact isOfType_of_homeomorph_standard
    (e.trans (Homeomorph.setCongr standard_zero_eq_sphere.symm))

namespace PuncturedPlane

/-- The inclusion of the punctured plane into the Riemann sphere. -/
def toSphere (z : opens) : OnePoint ℂ := ((z : ℂ) : OnePoint ℂ)

/-- The inclusion of the punctured plane into the Riemann sphere is the inclusion into the
plane followed by that of the plane. -/
theorem toSphere_apply (z : opens) : toSphere z = ((z : ℂ) : OnePoint ℂ) := rfl

/-- The inclusion of the punctured plane into the Riemann sphere is an open embedding. -/
theorem isOpenEmbedding_toSphere : IsOpenEmbedding toSphere :=
  OnePoint.isOpenEmbedding_coe.comp opens.isOpen.isOpenEmbedding_subtypeVal

/-- The points of the Riemann sphere off the punctured plane are `0` and `∞`. -/
theorem compl_range_toSphere :
    (range toSphere)ᶜ = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [mem_compl_iff, mem_range, mem_insert_iff, mem_singleton_iff, or_true, iff_true]
    rintro ⟨z, hz⟩
    exact coe_ne_infty _ hz
  | coe w =>
    simp only [mem_compl_iff, mem_range, mem_insert_iff, mem_singleton_iff, coe_ne_infty,
      or_false, OnePoint.coe_eq_coe]
    constructor
    · intro h
      by_contra hw
      exact h ⟨⟨w, hw⟩, rfl⟩
    · rintro rfl ⟨z, hz⟩
      exact z.2 (OnePoint.coe_injective hz)

/-- The point `0` of the Riemann sphere is a puncture of the punctured plane. -/
theorem coe_zero_notMem_range_toSphere : ((0 : ℂ) : OnePoint ℂ) ∉ range toSphere := by
  have h : ((0 : ℂ) : OnePoint ℂ) ∈ (range toSphere)ᶜ := by
    rw [compl_range_toSphere]
    exact mem_insert _ _
  exact h

/-- The point `∞` of the Riemann sphere is a puncture of the punctured plane. -/
theorem infty_notMem_range_toSphere : (∞ : OnePoint ℂ) ∉ range toSphere := by
  have h : (∞ : OnePoint ℂ) ∈ (range toSphere)ᶜ := by
    rw [compl_range_toSphere]
    exact mem_insert_of_mem _ rfl
  exact h

/-- The punctured plane in the Riemann sphere is a punctured surface of genus zero with two
punctures. -/
theorem isPuncturedSurface_toSphere : IsPuncturedSurface toSphere 0 2 := by
  refine ⟨isOfType_onePoint_complex, isOpenEmbedding_toSphere, ?_, ?_⟩
  · rw [compl_range_toSphere]
    exact toFinite _
  · rw [compl_range_toSphere]
    exact ncard_pair (coe_ne_infty 0)

/-- In the Riemann sphere the unit circle of the punctured plane is the unit circle of the
plane. -/
theorem image_toSphere_range_unitCircle :
    toSphere '' range unitCircle = (fun w : ℂ => (w : OnePoint ℂ)) '' sphere (0 : ℂ) 1 := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨(z : ℂ), by rw [mem_sphere_zero_iff_norm, Circle.norm_coe], rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨unitCircle ⟨w, by simpa [Submonoid.unitSphere] using hw⟩, ⟨_, rfl⟩, rfl⟩

/-- The unit circle is a small loop around the puncture `0` of the punctured plane in the
Riemann sphere: it bounds the closed unit disc, which contains `0` and not `∞`. -/
theorem isPeripheralLoopAround_unitCircle_toSphere :
    IsPeripheralLoopAround (range toSphere)ᶜ ((0 : ℂ) : OnePoint ℂ)
      (toSphere '' range unitCircle) := by
  rw [image_toSphere_range_unitCircle, compl_range_toSphere]
  refine Surface.isPeripheralLoopAround_iff.2 ⟨?_, fun z => (((z : ℂ)) : OnePoint ℂ),
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal, ?_, ?_⟩
  · rintro ⟨w, hw, hw0⟩
    rw [OnePoint.coe_eq_coe] at hw0
    rw [hw0, mem_sphere_zero_iff_norm, norm_zero] at hw
    exact zero_ne_one hw
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z : ℂ), by rw [mem_sphere_zero_iff_norm]; exact hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      exact ⟨⟨w, by rw [mem_closedBall_zero_iff, hw]⟩, hw, rfl⟩
  · ext x
    simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, rfl⟩, h | h⟩
      · exact h
      · exact absurd h (coe_ne_infty _)
    · rintro rfl
      exact ⟨⟨⟨0, by simp⟩, rfl⟩, Or.inl rfl⟩

/-- The inversion `z ↦ 1 / z` of the plane, extended to a map into the Riemann sphere by sending
the origin to the point at infinity. -/
noncomputable def inversionToSphere (z : ℂ) : OnePoint ℂ :=
  if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ)

/-- The inversion into the Riemann sphere is continuous, also at the origin. -/
theorem continuous_inversionToSphere : Continuous inversionToSphere := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : inversionToSphere 0 = ∞ := if_pos rfl
    rw [ContinuousAt, h0, ← nhdsNE_sup_pure, tendsto_sup]
    constructor
    · have h1 : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      refine (tendsto_coe_infty.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [inversionToSphere, show w ≠ 0 from hw]
    · rw [tendsto_pure_left]
      intro s hs
      rw [h0]
      exact mem_of_mem_nhds hs
  · have h1 : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
      continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [inversionToSphere, show w ≠ 0 from hw]

/-- The inversion into the Riemann sphere is injective. -/
theorem inversionToSphere_injective : Function.Injective inversionToSphere := by
  intro z w h
  by_cases hz : z = 0 <;> by_cases hw : w = 0
  · rw [hz, hw]
  · simp [inversionToSphere, hz, hw] at h
  · simp [inversionToSphere, hz, hw] at h
  · simpa [inversionToSphere, hz, hw] using h

/-- The unit circle is also a small loop around the puncture `∞` of the punctured plane in the
Riemann sphere: it bounds the disc of all points of norm at least one together with `∞`, which
does not contain `0`. -/
theorem isPeripheralLoopAround_unitCircle_toSphere_infty :
    IsPeripheralLoopAround (range toSphere)ᶜ (∞ : OnePoint ℂ)
      (toSphere '' range unitCircle) := by
  rw [image_toSphere_range_unitCircle, compl_range_toSphere]
  refine Surface.isPeripheralLoopAround_iff.2 ⟨?_, fun z => inversionToSphere (z : ℂ), ?_, ?_, ?_⟩
  · rintro ⟨z, -, hz⟩
    exact coe_ne_infty z hz
  · exact ((continuous_inversionToSphere.comp continuous_subtype_val).isClosedEmbedding
      (inversionToSphere_injective.comp Subtype.val_injective)).isEmbedding
  · ext w
    simp only [mem_image, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : (z : ℂ) ≠ 0 := by
        intro h
        rw [h, norm_zero] at hz
        exact zero_ne_one hz
      exact ⟨(z : ℂ)⁻¹, by rw [norm_inv, hz, inv_one], by simp [inversionToSphere, hz0]⟩
    · rintro ⟨u, hu, rfl⟩
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, norm_zero] at hu
        exact zero_ne_one hu
      refine ⟨⟨u⁻¹, by simp [hu]⟩, by simp [hu], ?_⟩
      simp [inversionToSphere, hu0]
  · ext w
    simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, rfl⟩, h | h⟩
      · exfalso
        by_cases hz : (z : ℂ) = 0
        · simp [inversionToSphere, hz] at h
        · simp [inversionToSphere, hz] at h
      · exact h
    · rintro rfl
      exact ⟨⟨⟨0, by simp⟩, by simp [inversionToSphere]⟩, Or.inr rfl⟩

end PuncturedPlane

end Surface
