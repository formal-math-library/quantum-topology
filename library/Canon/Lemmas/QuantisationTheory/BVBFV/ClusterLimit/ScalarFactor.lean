/-
A factor of degree zero in products with flat limits.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BasePart
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ChartLimit

/-!
# A scalar in front of flat limits

A function which tends to its values at the stratum may be put in front of factors with flat
limits: the product of the limits integrates to zero where that of the factors does or the
function vanishes.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.hasFlatLimit_cons`
* `QuantisationTheory.BVBFV.ClusterLimit.eq_of_stratumRel_eq`
-/

open MeasureTheory Module Filter Set Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Q : Type*} [Fintype V]
  {l : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ} {e : EuclideanSpace ℝ (Fin (n + 1))}

omit [FiniteDimensional ℝ E] in
/-- **A scalar in front.** -/
theorem hasFlatLimit_cons (he : l e = 1) (cls : V → Q)
    {z : (V → EuclideanSpace ℝ (Fin (n + 1))) × E}
    (b : Basis (Fin N) ℝ ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)) {ι : Type}
    {q : Option ι → ℕ} (hq : q none = 0) {L : List ι}
    {η : ∀ i, ℝ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →
      (((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}
    {J K : Type} [Fintype J] [Fintype K]
    {H : J → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →L[ℝ] ℝ}
    {D : K → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hH : ∀ j, H j ≠ 0) (hD : ∀ a, D a ≠ 0)
    {S : Set ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)} (hS : IsCompact S) (hSz : S ∈ 𝓝 z)
    {flat : ∀ i, ℝ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →
      (((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ) [⋀^Fin (q (some i))]→L[ℝ] ℝ}
    (hfam : ∀ i ∈ L, IsFlatFamily (stratumRel l e cls z) H D S (flat i))
    (hlim : ∀ i ∈ L, IsFlatLimit (stratumRel l e cls z) H D S (η (some i)) (flat i))
    {a : (V → EuclideanSpace ℝ (Fin (n + 1))) × E →
      ((V → EuclideanSpace ℝ (Fin (n + 1))) × E) [⋀^Fin (q none)]→L[ℝ] ℝ}
    (ha : ∀ v, Measurable fun x => a x v) {B : ℝ} (hB : ∀ x ∈ S, ‖a x‖ ≤ B)
    (halim : IsFlatLimit (stratumRel l e cls z) H D S (η none)
      (baseFamily (stratumRel l e cls z) a))
    (hzero : ∀ (μ₁ : Measure (LinearMap.ker (stratumRel l e cls z).toLinearMap))
      [μ₁.IsAddHaarMeasure]
      (ν : Measure (LinearMap.range (stratumRel l e cls z).toLinearMap)) [ν.IsAddHaarMeasure],
      ∀ᵐ x ∂μ₁, x.1 ∈ S → a x.1 = 0 ∨
        ∫ y, factorValue L (q ∘ some) flat b 1 (x.1 + y.1) ∂ν = 0) :
    HasFlatLimit l e cls b (none :: L.map some) q η z := by
  set R := stratumRel l e cls z
  let flat' : ∀ i, ℝ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →
      (((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ
    | none => baseFamily R a
    | some i => flat i
  refine ⟨J, K, inferInstance, inferInstance, H, D, S, flat', hH, hD, hS, hSz, fun i hi => ?_,
    fun i hi => ?_, fun μ₁ _ ν _ => ?_⟩
  · rcases i with - | i
    · exact isFlatFamily_baseFamily (stratumRel_stratumRel he) ha hB
    · exact hfam i (by simpa using hi)
  · rcases i with - | i
    · exact halim
    · exact hlim i (by simpa using hi)
  filter_upwards [hzero μ₁ ν] with x hx hxS
  have hx0 : R x.1 = 0 := x.2
  have hhead : ∀ {d : ℕ} (A : (((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ)
      [⋀^Fin d]→L[ℝ] ℝ), d = 0 → ∀ (l : List (HomForm (((V → EuclideanSpace ℝ (Fin (n + 1))) × E)
        × ℝ))) (u : Fin N → ((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ) (v : Fin d → _),
      wedgeValue (⟨d, A⟩ :: l) u = A v * wedgeValue l u := by
    rintro d A rfl l u v
    rw [wedgeValue_cons_scalar, Subsingleton.elim ![] v]
  have hval : ∀ y : LinearMap.range R.toLinearMap,
      factorValue (none :: L.map some) q flat' b 1 (x.1 + y.1) =
        a x.1 (fun i => Fin.elim0 (Fin.cast hq i)) *
          factorValue L (q ∘ some) flat b 1 (x.1 + y.1) := fun y => by
    obtain ⟨_, w, rfl⟩ := y
    have hsub : x.1 + R w - R (x.1 + R w) = x.1 := by
      simp [R, hx0, stratumRel_stratumRel he]
    simp only [factorValue, List.map_cons, List.map_map, ContinuousLinearMap.coe_coe]
    rw [hhead _ hq _ _ fun i => Fin.elim0 (Fin.cast hq i)]
    refine congrArg₂ (· * ·) ?_ rfl
    show baseFamily R a 1 (x.1 + R w) _ = _
    rw [baseFamily_apply, hsub]
    exact congrArg _ (funext fun i => Fin.elim0 (Fin.cast hq i))
  simp only [hval, integral_const_mul]
  rcases hx hxS with h | h
  · simp [h]
  · exact mul_eq_zero_of_right _ h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Relative parts move only the points on the seam. -/
theorem eq_of_stratumRel_eq {cls : V → Q} {z y : (V → EuclideanSpace ℝ (Fin (n + 1))) × E}
    (hy : stratumRel l e cls z y = y) :
    y.2 = 0 ∧ ∀ v, v ∉ seamSet l z → y.1 v = 0 := by
  rw [← hy]
  exact ⟨stratumRel_snd y, fun v hv => stratumRel_of_notMem y hv⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
