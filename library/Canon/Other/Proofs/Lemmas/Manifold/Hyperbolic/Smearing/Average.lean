import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.OrbitMeasure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Integral

/-!
# Averages over the orbit preimage of a fundamental domain

The integral of a function of the isometries that is invariant under a group over the preimage of
a fundamental domain by an orbit map does not depend on the orbit map, so it is invariant under
right translations.

## Main results

* `Canon.UpperHalfSpace3.setIntegral_orbit_mul_right`
-/

noncomputable section

open MeasureTheory Measure Set Topology Filter Function
open scoped MatrixGroups ENNReal Pointwise

namespace Canon.UpperHalfSpace3

attribute [local instance] borelSpecialLinear

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {D : Set UpperHalfSpace3}

/-- All orbit maps carry the Haar measure to the same measure. -/
theorem map_orbit_eq (q : UpperHalfSpace3) :
    (haar : Measure SL(2, ℂ)).map (fun g => g • q) =
      (haar : Measure SL(2, ℂ)).map (fun g => g • (default : UpperHalfSpace3)) := by
  obtain ⟨s, hs⟩ := exists_smul_eq_default q
  have h : (fun g : SL(2, ℂ) => g • q) =
      (fun g => g • (default : UpperHalfSpace3)) ∘ (· * s⁻¹) :=
    funext fun g => by simp [mul_smul, ← hs]
  rw [h, ← Measure.map_map (continuous_orbitMap _).measurable (measurable_mul_const _),
    map_mul_right_eq_self]

/-- Orbit maps pull null sets back to null sets. -/
theorem quasiMeasurePreserving_orbit (q : UpperHalfSpace3) :
    QuasiMeasurePreserving (fun g : SL(2, ℂ) => g • q) haar hyperbolicMeasure := by
  obtain ⟨c, -, -, hc⟩ := exists_map_orbit_eq_smul
  exact ⟨(continuous_orbitMap q).measurable, by
    rw [map_orbit_eq, hc]; exact smul_absolutelyContinuous⟩

/-- The preimage of a set of finite measure has finite measure. -/
theorem haar_orbit_preimage_ne_top (q : UpperHalfSpace3) (hDm : MeasurableSet D)
    (hDf : hyperbolicMeasure D ≠ ⊤) :
    (haar : Measure SL(2, ℂ)) {g | g • q ∈ D} ≠ ⊤ := by
  obtain ⟨c, -, hct, hc⟩ := exists_map_orbit_eq_smul
  change haar ((fun g : SL(2, ℂ) => g • q) ⁻¹' D) ≠ ⊤
  rw [← Measure.map_apply (continuous_orbitMap q).measurable hDm, map_orbit_eq, hc]
  exact ENNReal.mul_ne_top hct hDf

variable [Countable Γ]

/-- The integral does not depend on the point of the orbit map. -/
theorem setIntegral_orbit_eq (hD : IsFundamentalDomain Γ D hyperbolicMeasure)
    (hDm : MeasurableSet D) (hlift : ∀ γ : Γ, ∃ a : SL(2, ℂ), toIsometryEquiv a = γ.1)
    {f : SL(2, ℂ) → ℝ} (hf : ∀ a, toIsometryEquiv a ∈ Γ → ∀ g, f (a * g) = f g)
    {p q : UpperHalfSpace3} (hp : IntegrableOn f {g | g • p ∈ D} haar)
    (hq : IntegrableOn f {g | g • q ∈ D} haar) :
    ∫ g in {g : SL(2, ℂ) | g • p ∈ D}, f g ∂haar = ∫ g in {g | g • q ∈ D}, f g ∂haar := by
  choose σ hσ using hlift
  have hσ' : ∀ (γ : Γ) (x : UpperHalfSpace3), σ γ • x = γ • x := fun γ x => by
    rw [← toIsometryEquiv_apply, hσ]; rfl
  have hmeas : ∀ (q : UpperHalfSpace3) (γ : Γ),
      MeasurableSet {g : SL(2, ℂ) | γ • g • q ∈ D} := fun q γ =>
    hDm.preimage ((γ.1.continuous.comp (continuous_orbitMap q)).measurable)
  -- the translates tile almost everywhere
  have htile : ∀ q : UpperHalfSpace3,
      Pairwise (AEDisjoint (haar : Measure SL(2, ℂ)) on fun γ : Γ => {g | γ • g • q ∈ D}) ∧
      ∀ᵐ g ∂(haar : Measure SL(2, ℂ)), ∃ γ : Γ, γ • g • q ∈ D := by
    refine fun q => ⟨fun γ δ h => ?_,
      QuasiMeasurePreserving.ae (p := fun x : UpperHalfSpace3 => ∃ γ : Γ, γ • x ∈ D)
        (quasiMeasurePreserving_orbit q) hD.ae_covers⟩
    have h0 : hyperbolicMeasure (γ⁻¹ • D ∩ δ⁻¹ • D) = 0 :=
      hD.aedisjoint (show γ⁻¹ ≠ δ⁻¹ from fun he => h (inv_injective he))
    have h1 : (haar : Measure SL(2, ℂ)) ((fun g : SL(2, ℂ) => g • q) ⁻¹' (γ⁻¹ • D ∩ δ⁻¹ • D)) = 0 :=
        (quasiMeasurePreserving_orbit q).preimage_null h0
    refine measure_mono_null (fun g hg => ?_) h1
    simp only [mem_preimage, mem_inter_iff, mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact hg
  have hsplit : ∀ p q : UpperHalfSpace3, IntegrableOn f {g | g • p ∈ D} haar →
      ∫ g in {g : SL(2, ℂ) | g • p ∈ D}, f g ∂haar =
        ∑' γ : Γ, ∫ g in {g | g • p ∈ D} ∩ {g | γ • g • q ∈ D}, f g ∂haar := by
    intro p q hp
    have hm : ∀ γ : Γ, MeasurableSet
        ({g : SL(2, ℂ) | g • p ∈ D} ∩ {g | γ • g • q ∈ D}) := fun γ =>
      (hDm.preimage (continuous_orbitMap p).measurable).inter (hmeas q γ)
    rw [← integral_iUnion_ae (fun γ => (hm γ).nullMeasurableSet) (fun γ δ h =>
        ((htile q).1 h).mono inter_subset_right
        inter_subset_right) (hp.mono_set (iUnion_subset fun γ => inter_subset_left))]
    refine setIntegral_congr_set (eventuallyEq_set.2 ?_)
    filter_upwards [(htile q).2] with g hg
    simp only [mem_iUnion, mem_inter_iff, exists_and_left]
    exact (and_iff_left hg).symm
  rw [hsplit p q hp, hsplit q p hq, ← (Equiv.inv Γ).tsum_eq
    (fun γ : Γ => ∫ g in {g | g • q ∈ D} ∩ {g | γ • g • p ∈ D}, f g ∂haar)]
  refine tsum_congr fun γ => ?_
  have h := (measurePreserving_mul_left (haar : Measure SL(2, ℂ)) (σ γ)).setIntegral_preimage_emb
    (measurableEmbedding_mulLeft (σ γ)) f
    ({g | g • q ∈ D} ∩ {g | γ⁻¹ • g • p ∈ D})
  rw [Equiv.inv_apply, ← h]
  simp only [hf (σ γ) ((hσ γ).symm ▸ γ.2)]
  congr 2
  ext g
  simp [mul_smul, hσ', and_comm]

/-- The integral over the orbit preimage is invariant under right translations. -/
theorem setIntegral_orbit_mul_right (hD : IsFundamentalDomain Γ D hyperbolicMeasure)
    (hDm : MeasurableSet D) (hDf : hyperbolicMeasure D ≠ ⊤)
    (hlift : ∀ γ : Γ, ∃ a : SL(2, ℂ), toIsometryEquiv a = γ.1)
    {f : SL(2, ℂ) → ℝ} (hfm : Measurable f) {S : ℝ} (hfb : ∀ g, |f g| ≤ S)
    (hf : ∀ a, toIsometryEquiv a ∈ Γ → ∀ g, f (a * g) = f g) (h : SL(2, ℂ)) :
    ∫ g in {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ D}, f (g * h) ∂haar =
      ∫ g in {g | g • (default : UpperHalfSpace3) ∈ D}, f g ∂haar := by
  have hint : ∀ q : UpperHalfSpace3, IntegrableOn f {g | g • q ∈ D} haar := fun q =>
    IntegrableOn.of_bound (haar_orbit_preimage_ne_top q hDm hDf).lt_top
      hfm.aestronglyMeasurable S (.of_forall fun g => by simpa using hfb g)
  rw [← setIntegral_orbit_eq hD hDm hlift hf (hint (h⁻¹ • default)) (hint default),
    ← (measurePreserving_mul_right (haar : Measure SL(2, ℂ)) h).setIntegral_preimage_emb
      (measurableEmbedding_mulRight h) f {g | g • h⁻¹ • (default : UpperHalfSpace3) ∈ D}]
  congr 2
  ext g
  simp [mul_smul]

end Canon.UpperHalfSpace3

end
