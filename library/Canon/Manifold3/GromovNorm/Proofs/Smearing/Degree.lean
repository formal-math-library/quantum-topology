/-
The smeared simplices cover almost every point with total weight one.
-/
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Tuples
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The degree of the smeared simplices

The weights of the smeared simplices, divided by twice their share of the volume, have total at
most the covolume over the volume of the fixed simplex, and count almost every point of an open
set of the core exactly once, as every small measurable set is filled evenly.

Route: the degree of the smeared chain read off the smeared volumes, without homotopies.

## Main results

* `Manifold3.GromovThurston.exists_degree_one_tuples`: the normalised weights.
-/

noncomputable section

open MeasureTheory Measure Set Function
open scoped MatrixGroups ENNReal

namespace Manifold3.GromovThurston

open Canon Canon.UpperHalfSpace3

attribute [local instance] borelSpecialLinear

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]
  {D B : Set UpperHalfSpace3}

/-- The measure of a window is a fixed positive multiple of the measure of its set. -/
theorem exists_haar_orbitWindow_eq : ∃ c : ℝ, 0 < c ∧ ∀ A : Set UpperHalfSpace3, MeasurableSet A →
    (haar : Measure SL(2, ℂ)).real (orbitWindow A) = c * hyperbolicMeasure.real A := by
  obtain ⟨c, hc0, hct, hc⟩ := exists_map_orbit_eq_smul
  refine ⟨c.toReal, ENNReal.toReal_pos hc0 hct, fun A hA => ?_⟩
  have h : ((haar : Measure SL(2, ℂ)).map fun g => g • (default : UpperHalfSpace3)) A =
      (haar : Measure SL(2, ℂ)) (orbitWindow A) :=
    Measure.map_apply (continuous_orbitMap _).measurable hA
  rw [hc, Measure.smul_apply, smul_eq_mul] at h
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, h]

/-- The union of the translates of a set. -/
def orbitUnion (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (B : Set UpperHalfSpace3) :
    Set UpperHalfSpace3 :=
  ⋃ γ : Γ, γ.1 '' B

/-- The union of the translates is invariant. -/
theorem mem_orbitUnion_iff {γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hγ : γ ∈ Γ)
    (p : UpperHalfSpace3) : γ p ∈ orbitUnion Γ B ↔ p ∈ orbitUnion Γ B := by
  simp only [orbitUnion, mem_iUnion, mem_image]
  constructor
  · rintro ⟨δ, q, hq, h⟩
    refine ⟨⟨γ⁻¹, inv_mem hγ⟩ * δ, q, hq, ?_⟩
    show γ⁻¹ (δ.1 q) = p
    rw [h, IsometryEquiv.inv_apply_self]
  · rintro ⟨δ, q, hq, rfl⟩
    exact ⟨⟨γ, hγ⟩ * δ, q, hq, rfl⟩

/-- The translates of a set that no other element of the group makes meet itself are disjoint. -/
theorem pairwise_disjoint_image (hdisj : ∀ γ : Γ, ∀ y ∈ B, γ • y ∈ B → γ = 1) :
    Pairwise (Disjoint on fun γ : Γ => γ.1 '' B) := fun γ δ h => by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  refine h (inv_mul_eq_one.1 (hdisj (δ⁻¹ * γ) p hp ?_)).symm
  change δ.1⁻¹ (γ.1 p) ∈ B
  rwa [← hqp, IsometryEquiv.inv_apply_self]

/-- A set that no other element of the group makes meet itself has the measure of the part of the
fundamental domain in its translates. -/
theorem IsSmearDomain.measure_inter_orbitUnion (hD : IsSmearDomain Γ D) (hB : MeasurableSet B)
    (hdisj : ∀ γ : Γ, ∀ y ∈ B, γ • y ∈ B → γ = 1) :
    hyperbolicMeasure (D ∩ orbitUnion Γ B) = hyperbolicMeasure B := by
  have := hD.countable
  have hd : Pairwise (Disjoint on fun γ : Γ => D ∩ γ.1 '' B) := fun γ δ h =>
    (pairwise_disjoint_image hdisj h).mono inter_subset_right inter_subset_right
  rw [orbitUnion, inter_iUnion, measure_iUnion hd fun γ => hD.measurableSet.inter
    (γ.1.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hB),
    hD.isFundamentalDomain.measure_eq_tsum B]
  exact tsum_congr fun γ => congrArg hyperbolicMeasure (inter_comm _ _)

/-- The translates of the simplex on four points that can count a given point. -/
def coverCount (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (v : Fin 4 → UpperHalfSpace3)
    (y : UpperHalfSpace3) : ℝ :=
  ∑ᶠ γ : Γ, (coneSign (fun l => lorentzPoint (v l)) (lorentzPoint (γ.1 y)) : ℝ)

/-- The union of the translates of a measurable set is measurable. -/
theorem measurableSet_orbitUnion [Countable Γ] (hB : MeasurableSet B) :
    MeasurableSet (orbitUnion Γ B) :=
  MeasurableSet.iUnion fun γ => γ.1.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hB

/-- Only finitely many translates count the points of a compact set. -/
theorem exists_finset_coverCount (hU : IsUniformizingGroup Γ X) {L : Set UpperHalfSpace3}
    (hL : IsCompact L) (v : Fin 4 → UpperHalfSpace3) :
    ∃ G : Finset Γ,
      (∀ γ ∉ G, ∀ y ∈ L, (coneSign (fun l => lorentzPoint (v l)) (lorentzPoint (γ.1 y)) : ℝ) = 0) ∧
      ∀ y ∈ L, coverCount Γ v y =
        ∑ γ ∈ G, (coneSign (fun l => lorentzPoint (v l)) (lorentzPoint (γ.1 y)) : ℝ) := by
  classical
  have := hU.properlyDiscontinuous
  have hG : {γ : Γ | ((γ • ·) '' L ∩ range (straightOther v)).Nonempty}.Finite :=
    finite_disjoint_inter_image hL (isCompact_range (straightOther v).continuous)
  have hvanish : ∀ γ ∉ hG.toFinset, ∀ y ∈ L,
      (coneSign (fun l => lorentzPoint (v l)) (lorentzPoint (γ.1 y)) : ℝ) = 0 := fun γ hγ y hy => by
    by_contra hne
    obtain ⟨t, ht⟩ := exists_straightOther_eq (v := v) (p := γ.1 y) fun h0 => hne (by simp [h0])
    exact hγ (hG.mem_toFinset.2 ⟨γ.1 y, ⟨y, hy, rfl⟩, t, ht⟩)
  refine ⟨hG.toFinset, hvanish, fun y hy => finsum_eq_sum_of_support_subset _ fun γ hγ => ?_⟩
  by_contra hG'
  exact hγ (hvanish γ hG' y hy)

/-- A translated count is integrable. -/
theorem integrable_coneSign_isometry (γ : Γ) (v : Fin 4 → UpperHalfSpace3) :
    Integrable (fun y => (coneSign (fun l => lorentzPoint (v l)) (lorentzPoint (γ.1 y)) : ℝ))
      hyperbolicMeasure :=
  (measurePreserving_isometryEquiv γ.1).integrable_comp_of_integrable
    (g := fun p => (coneSign (fun l => lorentzPoint (v l)) (lorentzPoint p) : ℝ))
    (integrable_coneSign (isConeForm_vertices v))

/-- The cut volume of translates is the integral of the number of counting translates. -/
theorem cutVolume_orbitUnion (hU : IsUniformizingGroup Γ X) {L : Set UpperHalfSpace3}
    (hL : IsCompact L) (hBL : B ⊆ L) (hB : MeasurableSet B)
    (hdisj : ∀ γ : Γ, ∀ y ∈ B, γ • y ∈ B → γ = 1) (v : Fin 4 → UpperHalfSpace3) :
    IntegrableOn (coverCount Γ v) B hyperbolicMeasure ∧
      cutVolume (orbitUnion Γ B) v = ∫ y in B, coverCount Γ v y ∂hyperbolicMeasure := by
  classical
  have := hU.countable
  obtain ⟨G, hvanish, hsum⟩ := exists_finset_coverCount hU hL v
  set f : UpperHalfSpace3 → ℝ := fun p =>
    (coneSign (fun l => lorentzPoint (v l)) (lorentzPoint p) : ℝ)
  have hf : Integrable f hyperbolicMeasure := integrable_coneSign (isConeForm_vertices v)
  have hγi : ∀ γ : Γ, Integrable (fun y => f (γ.1 y)) hyperbolicMeasure := fun γ =>
    integrable_coneSign_isometry γ v
  have hint : IntegrableOn (coverCount Γ v) B hyperbolicMeasure :=
    IntegrableOn.congr_fun (integrable_finsetSum G fun γ _ => hγi γ).integrableOn
      (fun y hy => (hsum y (hBL hy)).symm) hB
  refine ⟨hint, ?_⟩
  set U := ⋃ γ ∈ G, γ.1 '' B
  have hm : ∀ γ : Γ, MeasurableSet (γ.1 '' B) := fun γ =>
    γ.1.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hB
  have hpair : Set.Pairwise (G : Set Γ) (Disjoint on fun γ : Γ => γ.1 '' B) :=
    (pairwise_disjoint_image hdisj).set_pairwise _
  calc cutVolume (orbitUnion Γ B) v
      = ∫ p in U, f p ∂hyperbolicMeasure := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.iUnion hm)
          (iUnion₂_subset fun γ _ => subset_iUnion (fun δ : Γ => δ.1 '' B) γ) ?_)
        rintro p ⟨hp, hpU⟩
        obtain ⟨γ, y, hy, rfl⟩ := mem_iUnion.1 hp
        exact hvanish γ (fun hγ => hpU (mem_biUnion hγ ⟨y, hy, rfl⟩)) y (hBL hy)
    _ = ∑ γ ∈ G, ∫ p in γ.1 '' B, f p ∂hyperbolicMeasure :=
        integral_biUnion_finset G (fun γ _ => hm γ) hpair fun γ _ => hf.integrableOn
    _ = ∑ γ ∈ G, ∫ y in B, f (γ.1 y) ∂hyperbolicMeasure :=
        Finset.sum_congr rfl fun γ _ =>
          (measurePreserving_isometryEquiv γ.1).setIntegral_image_emb
            γ.1.toHomeomorph.measurableEmbedding f B
    _ = ∫ y in B, coverCount Γ v y ∂hyperbolicMeasure := by
        rw [← integral_finsetSum _ fun γ _ => (hγi γ).integrableOn]
        exact setIntegral_congr_fun hB fun y hy => (hsum y (hBL hy)).symm

/-- Finitely many straight simplices with weights of total at most the covolume over the volume
of a fixed one, cancelling on the faces that meet the translates of a compact set, and counting
almost every point of an open subset exactly once. -/
theorem exists_degree_one_tuples (hU : IsUniformizingGroup Γ X) (hD : IsSmearDomain Γ D)
    {C : Set UpperHalfSpace3} (hC : IsCompact C) (hB : MeasurableSet B) (hBC : B ⊆ C)
    (hdisj : ∀ γ : Γ, ∀ y ∈ B, γ • y ∈ B → γ = 1) {x : Fin 4 → UpperHalfSpace3}
    (hx : 0 < straightVolume fun l => lorentzPoint (x l)) :
    ∃ (T : Finset (Fin 4 → UpperHalfSpace3)) (w : (Fin 4 → UpperHalfSpace3) → ℝ),
      ∑ v ∈ T, |w v| ≤ hyperbolicMeasure.real D / straightVolume (fun l => lorentzPoint (x l)) ∧
      (∀ {α : Type*} [DecidableEq α] (ψ : (Fin 3 → UpperHalfSpace3) → α),
        (∀ γ ∈ Γ, ∀ a, ψ (fun l => γ (a l)) = ψ a) → ∀ τ,
        (∀ a, ψ a = τ → MeetsOrbit Γ C (straightOther a)) → ∀ i : Fin 4,
          ∑ v ∈ T with ψ (v ∘ i.succAbove) = τ, w v = 0) ∧
      ∀ᵐ y ∂hyperbolicMeasure.restrict B, ∑ v ∈ T, w v * coverCount Γ v y = 1 := by
  classical
  obtain ⟨T, w, hnorm, hcancel, hfill⟩ := exists_smeared_tuples hU hD hC x
  obtain ⟨c, hc, hwin⟩ := exists_haar_orbitWindow_eq
  have := hU.countable
  set V := straightVolume fun l => lorentzPoint (x l)
  set k := 2 * c * V
  have hk : 0 < k := by positivity
  refine ⟨T, fun v => w v / k, ?_, fun ψ hψ τ hτ i => ?_, ?_⟩
  · simp only [abs_div, abs_of_pos hk, ← Finset.sum_div]
    rw [hwin D hD.measurableSet] at hnorm
    rw [div_le_div_iff₀ hk hx]
    calc (∑ v ∈ T, |w v|) * V ≤ 2 * (c * hyperbolicMeasure.real D) * V :=
          mul_le_mul_of_nonneg_right hnorm hx.le
      _ = hyperbolicMeasure.real D * k := by ring
  · rw [← Finset.sum_div, hcancel ψ hψ τ hτ i, zero_div]
  have hloc : IsFiniteMeasure (hyperbolicMeasure.restrict B) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (hyperbolicMeasure_ne_top_of_isCompact hC)
      (measure_mono hBC))
  have hF : Integrable (fun y => ∑ v ∈ T, w v / k * coverCount Γ v y)
      (hyperbolicMeasure.restrict B) :=
    integrable_finsetSum _ fun v _ => (cutVolume_orbitUnion hU hC hBC hB hdisj v).1.const_mul _
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hF (integrable_const 1) fun A hA _ => ?_
  have hAB : MeasurableSet (A ∩ B) := hA.inter hB
  have hdA : ∀ γ : Γ, ∀ y ∈ A ∩ B, γ • y ∈ A ∩ B → γ = 1 := fun γ y hy hy' =>
    hdisj γ y hy.2 hy'.2
  have hAC : A ∩ B ⊆ C := inter_subset_right.trans hBC
  rw [Measure.restrict_restrict hA, setIntegral_const, smul_eq_mul, mul_one,
    integral_finsetSum _ fun v _ => ((cutVolume_orbitUnion hU hC hAC hAB hdA v).1.const_mul _)]
  have h := hfill (orbitUnion Γ (A ∩ B)) (measurableSet_orbitUnion hAB)
    (fun γ hγ p => mem_orbitUnion_iff hγ p) fun p hp => by
      obtain ⟨γ, y, hy, rfl⟩ := mem_iUnion.1 hp
      exact ⟨γ.1⁻¹, inv_mem γ.2, by rw [IsometryEquiv.inv_apply_self]; exact hAC hy⟩
  rw [hwin _ (hD.measurableSet.inter (measurableSet_orbitUnion hAB)), measureReal_def,
    hD.measure_inter_orbitUnion hAB hdA, ← measureReal_def] at h
  simp only [(cutVolume_orbitUnion hU hC hAC hAB hdA _).2] at h
  simp only [integral_const_mul]
  rw [show ∑ v ∈ T, w v / k * ∫ y in A ∩ B, coverCount Γ v y ∂hyperbolicMeasure =
    (∑ v ∈ T, (∫ y in A ∩ B, coverCount Γ v y ∂hyperbolicMeasure) * w v) / k by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by ring, h]
  simp only [k]
  field_simp

end Manifold3.GromovThurston
