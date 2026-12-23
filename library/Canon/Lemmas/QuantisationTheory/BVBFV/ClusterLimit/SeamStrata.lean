/-
Flat limits of factors cut off by a set, at a stratum at the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Patches
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ScalarFactor
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamRegion
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumVanishing

/-!
# The strata at the seam in coordinates

In coordinates at a seam the coefficient near a configuration is a function cut off by the image
of the coordinates times the factors.  Where every factor has flat parts and every block has few
loops, such products have flat limits: the cut-off sees only the points away from the seam.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.seamHeights`, `pointSeparations`: the functions measuring
  the scales.
* `QuantisationTheory.BVBFV.ClusterLimit.HasSeamParts`: the hypothesis at one stratum.
* `QuantisationTheory.BVBFV.ClusterLimit.cutFamilies`: the function and the factors cut off.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.hasFlatLimit_cutFamilies`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m : ℕ}

/-- The first and second coordinates of the bulk points: seam and boundary heights. -/
def seamHeights : Fin k ⊕ Fin k → ConfigurationVector (n + 1) k m →L[ℝ] ℝ
  | Sum.inl v => (coordsHeight n).comp (patchPosition (Sum.inl v))
  | Sum.inr v => (EuclideanSpace.proj (1 : Fin (n + 2))).comp (patchPosition (Sum.inl v))

/-- The separations of the points. -/
def pointSeparations (pq : {pq : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m) // pq.1 ≠ pq.2}) :
    ConfigurationVector (n + 1) k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  patchPosition pq.1.1 - patchPosition pq.1.2

/-- The heights are not zero. -/
theorem seamHeights_ne_zero (j : Fin k ⊕ Fin k) : seamHeights (n := n) (m := m) j ≠ 0 := by
  intro h
  rcases j with v | v
  · simpa [seamHeights, coordsHeight, patchPosition, configurationPosition_inl] using
      DFunLike.congr_fun h ((Pi.single v (EuclideanSpace.single 0 1), 0) :
        ConfigurationVector (n + 1) k m)
  · simpa [seamHeights, patchPosition, configurationPosition_inl] using
      DFunLike.congr_fun h ((Pi.single v (EuclideanSpace.single 1 1), 0) :
        ConfigurationVector (n + 1) k m)

/-- The separations are not zero. -/
theorem pointSeparations_ne_zero
    (pq : {pq : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m) // pq.1 ≠ pq.2}) :
    pointSeparations (n := n) pq ≠ 0 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := pq
  intro h
  have hb : axisSwap n (horizontalLift (n + 1) (EuclideanSpace.single 0 1)) ≠ 0 := by
    simp [axisSwap_horizontalLift_single]
  have key : ∀ x, patchPosition p x = patchPosition q x := fun x =>
    sub_eq_zero.1 (DFunLike.congr_fun h x)
  rcases p with v | b <;> rcases q with v' | b'
  · have hv : v' ≠ v := fun e => hpq (by rw [e])
    simpa [patchPosition, configurationPosition_inl, hv] using congrArg
      (fun w : EuclideanSpace ℝ (Fin (n + 2)) => w 0)
      (key ((Pi.single v (EuclideanSpace.single 0 1), 0) : ConfigurationVector (n + 1) k m))
  · simpa [patchPosition, configurationPosition_inl, configurationPosition_inr] using congrArg
      (fun w : EuclideanSpace ℝ (Fin (n + 2)) => w 0)
      (key ((Pi.single v (EuclideanSpace.single 0 1), 0) : ConfigurationVector (n + 1) k m))
  · simpa [patchPosition, configurationPosition_inl, configurationPosition_inr] using congrArg
      (fun w : EuclideanSpace ℝ (Fin (n + 2)) => w 0)
      (key ((Pi.single v' (EuclideanSpace.single 0 1), 0) : ConfigurationVector (n + 1) k m))
  · have hv : b' ≠ b := fun e => hpq (by rw [e])
    have h1 := key ((0, Pi.single b (EuclideanSpace.single 0 1)) :
      ConfigurationVector (n + 1) k m)
    refine hb ?_
    simpa [patchPosition, configurationPosition_inr, hv] using h1

/-- **Flat parts at the stratum of `z`** over its part in `T`, with fields, motions and shears,
and few loops in every block. -/
def HasSeamParts {Q : Type*} (cls : Fin k → Q) (z : ConfigurationVector (n + 1) k m)
    (T : Set (ConfigurationVector (n + 1) k m)) {J : Type} (L : List J) (q : J → ℕ)
    (ends : J → Fin k × Fin k)
    (η : ∀ i, ℝ → ConfigurationVector (n + 1) k m →
      (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) : Prop :=
  ∃ (N : ℕ) (A : ConfigurationVector (n + 1) k m → Fin k → Coord (n + 2) →L[ℝ] Coord N)
    (M : ConfigurationVector (n + 1) k m → Fin k →
      ConfigurationVector (n + 1) k m →L[ℝ] NormalMotions n N)
    (Sh : ConfigurationVector (n + 1) k m → Fin k →
      Coord (n + 2) →L[ℝ] ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2))
    (S : Set (ConfigurationVector (n + 1) k m)),
    IsCompact S ∧ S ∈ 𝓝 z ∧
    (∀ x ∈ S, stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z x = 0 →
      ∀ v ∈ seamSet (coordsHeight n) z, A x v ∈ AngularForm.immersive) ∧
    (∀ x v w, M x v (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z w) = 0) ∧
    (∀ x v w c, coordsHeight n (M x v w c) = 0) ∧
    (∀ x v d w, Sh x v d (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z w) = 0) ∧
    (∀ x v d w, coordsHeight n (Sh x v d w) = 0) ∧
    (∀ v₀ ∈ seamSet (coordsHeight n) z,
      HasLowLoops L ends n (blockSet (coordsHeight n) cls z v₀)) ∧
    ∀ i ∈ L, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) cls z seamHeights
      pointSeparations (S ∩ T) A M Sh (ends i) (η i)

variable {T : Set (ConfigurationVector (n + 1) k m)} {J : Type} {q : J → ℕ}

/-- **The factors cut off by `T`**, with a function in front. -/
def cutFamilies (T : Set (ConfigurationVector (n + 1) k m))
    (φ : ConfigurationVector (n + 1) k m → ℝ)
    (η : ∀ i, ℝ → ConfigurationVector (n + 1) k m →
      (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) :
    ∀ i : Option J, ℝ → ConfigurationVector (n + 1) k m →
      (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin (i.elim 0 q)]→L[ℝ] ℝ
  | none => fun _ w => (T.indicator (fun _ => (1 : ℝ)) w •
      ContinuousAlternatingMap.constOfIsEmpty ℝ (ConfigurationVector (n + 1) k m) (Fin 0)
        (φ w)).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ (ConfigurationVector (n + 1) k m) ℝ)
  | some j => fun h w => T.indicator (fun _ => (1 : ℝ)) w • η j h w

variable {φ : ConfigurationVector (n + 1) k m → ℝ}
  {η : ∀ i, ℝ → ConfigurationVector (n + 1) k m →
    (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}

/-- The products are the function cut off times the products of the factors cut off. -/
theorem factorValue_cutFamilies {d : ℕ} (b : Fin d → ConfigurationVector (n + 1) k m)
    (L : List J) (h : ℝ) (w : ConfigurationVector (n + 1) k m) :
    factorValue (none :: L.map some) (fun i => i.elim 0 q) (cutFamilies T φ η) b h w =
      T.indicator φ w *
        factorValue L q (fun i h w => T.indicator (fun _ => (1 : ℝ)) w • η i h w) b h w := by
  simp only [factorValue, List.map_cons, List.map_map, Function.comp_def]
  refine (wedgeValue_cons_scalar (cutFamilies T φ η none h w) _ _).trans ?_
  refine congrArg₂ (· * ·) ?_ rfl
  by_cases hw : w ∈ T <;> simp [cutFamilies, hw]

/-- Off `T` the products vanish. -/
theorem factorValue_cutFamilies_eq_zero {d : ℕ} (b : Fin d → ConfigurationVector (n + 1) k m)
    (L : List J) {h : ℝ} {w : ConfigurationVector (n + 1) k m} (hw : w ∉ T) :
    factorValue (none :: L.map some) (fun i => i.elim 0 q) (cutFamilies T φ η) b h w = 0 := by
  simp [factorValue_cutFamilies, hw]

/-- The function in front is a limit of base parts. -/
theorem isFlatLimit_cutFamilies_none
    {R : ConfigurationVector (n + 1) k m →L[ℝ] ConfigurationVector (n + 1) k m}
    (hR : ∀ w, R (R w) = R w) (hφ : Continuous φ) {S : Set (ConfigurationVector (n + 1) k m)}
    (hS : IsCompact S) {ρ : ℝ} (hρ : 0 < ρ)
    (hρT : ∀ x ∈ S, ∀ y, R y = y → ‖y‖ ≤ ρ → (x + y ∈ T ↔ x ∈ T)) :
    IsFlatLimit R seamHeights pointSeparations S (cutFamilies T φ η none)
      (baseFamily R (S.indicator fun x => T.indicator (fun _ => (1 : ℝ)) x •
        ContinuousAlternatingMap.constOfIsEmpty ℝ (ConfigurationVector (n + 1) k m) (Fin 0)
          (φ x))) := by
  refine isFlatLimit_continuous hR hS isOpen_univ (subset_univ S) ?_ (B := 1) (fun x _ => ?_)
    hρ fun x hx y hy hyρ => ?_
  · exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ConfigurationVector (n + 1) k m) ℝ
      (Fin 0)).continuous.comp hφ).continuousOn
  · by_cases hxT : x ∈ T <;> simp [hxT]
  · by_cases hxT : x ∈ T
    · simp [hxT, (hρT x hx y hy hyρ).2 hxT]
    · rw [indicator_of_notMem hxT, indicator_of_notMem fun h => hxT ((hρT x hx y hy hyρ).1 h)]

/-- **Flat limits at a stratum** of factors with seam parts, cut off by a compact set which near
the stratum does not see the relative coordinates. -/
theorem hasFlatLimit_cutFamilies {Q : Type*} {cls : Fin k → Q}
    {z : ConfigurationVector (n + 1) k m} (hzs : (seamSet (coordsHeight n) z).Nonempty)
    {N : ℕ} (b : Basis (Fin N) ℝ (ConfigurationVector (n + 1) k m)) (hT : IsCompact T)
    (hφ : Continuous φ) {U : Set (ConfigurationVector (n + 1) k m)} (hU : IsOpen U) (hz : z ∈ U)
    (hUT : ∀ x ∈ U, ∀ y, stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z y = y →
      x + y ∈ U → (x + y ∈ T ↔ x ∈ T))
    {L : List J} (hL : L.Nodup) (ends : J → Fin k × Fin k)
    (hparts : z ∈ T → HasSeamParts cls z T L q ends η) :
    HasFlatLimit (coordsHeight n) (EuclideanSpace.single 0 1) cls b (none :: L.map some)
      (fun i => i.elim 0 q) (cutFamilies T φ η) z := by
  have he : coordsHeight n (EuclideanSpace.single 0 1) = 1 := coordsHeight_single n
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  set R := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z
  have hR : ∀ w, R (R w) = R w := stratumRel_stratumRel he
  have hinv : ∀ S : Set (ConfigurationVector (n + 1) k m), IsCompact S → S ⊆ U →
      ∃ ρ, 0 < ρ ∧ ∀ x ∈ S, ∀ y, R y = y → ‖y‖ ≤ ρ → (x + y ∈ T ↔ x ∈ T) := fun S hS hSU => by
    obtain ⟨ρ, hρ, hρU⟩ := hS.exists_cthickening_subset_open hU hSU
    exact ⟨ρ, hρ, fun x hx y hy hyρ => hUT x (hSU hx) y hy (hρU
      (Metric.mem_cthickening_of_dist_le _ x ρ S hx
        (by rwa [dist_eq_norm, add_sub_cancel_left])))⟩
  set a : Set (ConfigurationVector (n + 1) k m) → ConfigurationVector (n + 1) k m →
      ConfigurationVector (n + 1) k m [⋀^Fin 0]→L[ℝ] ℝ := fun S => S.indicator fun x =>
    T.indicator (fun _ => (1 : ℝ)) x •
      ContinuousAlternatingMap.constOfIsEmpty ℝ (ConfigurationVector (n + 1) k m) (Fin 0) (φ x)
  have ham : ∀ S : Set (ConfigurationVector (n + 1) k m), MeasurableSet S →
      ∀ v, Measurable fun x => a S x v := fun S hS v => by
    have h : (fun x => a S x v) = S.indicator (T.indicator φ) := funext fun x => by
      by_cases hx : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [a, hx, hxT]
    rw [h]
    exact (hφ.measurable.indicator hTm).indicator hS
  have hab : ∀ S : Set (ConfigurationVector (n + 1) k m), IsCompact S →
      ∃ B, ∀ x ∈ S, ‖a S x‖ ≤ B := fun S hS => by
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hφ.continuousOn
    refine ⟨B, fun x hx => ?_⟩
    by_cases hxT : x ∈ T
    · simpa [a, hx, hxT] using hB x hx
    · simpa [a, hx, hxT] using (norm_nonneg _).trans (hB x hx)
  by_cases hzT : z ∈ T
  · obtain ⟨N₁, A, M, Sh, S₁, hS₁, hS₁z, hA, hM, hMl, hSh, hShl, hloops, hfl⟩ := hparts hzT
    obtain ⟨S₂, hS₂, hzS₂, hS₂U⟩ := exists_compact_between (isCompact_singleton (x := z)) hU
      (singleton_subset_iff.2 hz)
    set S := S₁ ∩ S₂
    have hS : IsCompact S := hS₁.inter hS₂
    have hSz : S ∈ 𝓝 z :=
      inter_mem hS₁z (mem_interior_iff_mem_nhds.1 (hzS₂ (mem_singleton z)))
    obtain ⟨ρ, hρ, hρT⟩ := hinv S hS (inter_subset_right.trans hS₂U)
    obtain ⟨flat, hfam, hlim, hz0⟩ := exists_flat_of_parts he cls hzs b
      hL ends (η := fun i => cutFamilies T φ η (some i)) hS A M Sh
      (fun x hx => hA x hx.1) hM hMl hSh hShl
      (fun i hi => ((hfl i hi).mono (inter_subset_inter_left _ inter_subset_left)).indicator he
        hTm hρ hρT) hloops
    obtain ⟨B, hB⟩ := hab S hS
    refine hasFlatLimit_cons he cls b rfl seamHeights_ne_zero pointSeparations_ne_zero hS hSz
      hfam hlim (ham S hS.isClosed.measurableSet) hB
      (isFlatLimit_cutFamilies_none hR hφ hS hρ hρT) fun μ₁ _ ν _ => ?_
    filter_upwards [hz0 μ₁ ν] with x hx hxS using Or.inr (hx hxS)
  · obtain ⟨S, hS, hzS, hSU⟩ := exists_compact_between (isCompact_singleton (x := z))
      (hU.inter hT.isClosed.isOpen_compl) (singleton_subset_iff.2 ⟨hz, hzT⟩)
    obtain ⟨ρ, hρ, hρT⟩ := hinv S hS (hSU.trans inter_subset_left)
    obtain ⟨B, hB⟩ := hab S hS
    refine hasFlatLimit_cons he cls b rfl seamHeights_ne_zero pointSeparations_ne_zero hS
      (mem_interior_iff_mem_nhds.1 (hzS (mem_singleton z))) (flat := fun i => 0)
      (fun i _ => isFlatFamily_zero) (fun i _ C => ?_) (ham S hS.isClosed.measurableSet) hB
      (isFlatLimit_cutFamilies_none hR hφ hS hρ hρT) fun μ₁ _ ν _ => ?_
    · refine ⟨ρ, hρ, 0, tendsto_const_nhds, fun w hw hw1 σ _ u _ r hr => ?_⟩
      have hwT : radiusScale R r w ∉ T := by
        rw [radiusScale_apply]
        refine fun h => (hSU hw).2 ((hρT _ hw _ (by rw [map_smul, hR]) ?_).1 h)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
        exact (mul_le_of_le_one_right hr.1.le hw1).trans hr.2
      simp only [R] at hwT
      simp only [cutFamilies, indicator_of_notMem hwT, zero_smul]
      simp
      exact sub_eq_zero.2 rfl
    · refine Eventually.of_forall fun x hx => Or.inl ?_
      simp only [a, indicator_of_mem hx, indicator_of_notMem (hSU hx).2]
      exact zero_smul ℝ _

end QuantisationTheory.BVBFV.ClusterLimit

end
