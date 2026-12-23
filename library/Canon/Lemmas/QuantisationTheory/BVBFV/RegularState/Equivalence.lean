/-
The two descriptions of regular states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Recovery
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteStates

/-!
# Regular states by logarithmic corners

A functional is regular, a combination of integrals of smooth forms on compactified configurations,
if and only if it and its derivation are combinations of integrals of forms with logarithmic
corners in which every point carries a field.

## Main results

* `QuantisationTheory.BVBFV.isRegularState_iff`
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

section DimensionZero

variable {m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {c : Fin k → WordKind ι} {oN : Manifold.Orientation (𝓡 0) N}

omit [T2Space N] in
/-- On finitely many points every form on configurations is smooth. -/
theorem isSmoothOnCompactification_of_dim_zero
    (γ : (Fin m → N) → PowerVector 0 m [⋀^Fin d]→L[ℝ] ℝ) : IsSmoothOnCompactification γ := by
  have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) N
  have : Finite N := finite_of_compact_of_discrete
  have := Fintype.ofFinite N
  intro D ε h₁ h₂ h₃
  rcases d with _ | d
  swap
  · refine ⟨0, contDiff_const, fun y _ w => ?_⟩
    exact (γ y).map_coord_zero (0 : Fin (d + 1)) (Subsingleton.elim (α := PowerVector 0 m) _ _)
  choose Θ hΘ hv using fun u : Fin m → N => isSmoothOnCompactification_indicator u D ε h₁ h₂ h₃
  refine ⟨fun x => ∑ u, γ u ![] • Θ u x, ContDiff.sum fun u _ => (hΘ u).const_smul _,
    fun y hy w => ?_⟩
  have h : blowupPullback ε (fun x => ∑ u, γ u ![] • Θ u x) y w =
      ∑ u, γ u ![] * blowupPullback ε (Θ u) y w := by
    simp only [blowupPullback, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [h, Finset.sum_eq_single_of_mem y (Finset.mem_univ y) fun u _ hu => ?_, ← hv y y hy w]
  · refine (congrArg (γ y) (Subsingleton.elim w ![])).trans (mul_one _).symm |>.trans ?_
    exact congrArg (_ * ·) (if_pos fun _ => rfl).symm
  · rw [← hv u y hy w]
    exact mul_eq_zero_of_right _ (if_neg fun h => hu (funext fun v => (h v).symm))

/-- On finitely many points a functional with logarithmic corners is regular. -/
theorem isConfigurationSum_of_dim_zero {Φ : FieldFunction 0 N aPart c} (h : IsLogSum oN c Φ) :
    IsConfigurationSum oN c Φ := by
  obtain ⟨ts, -, hv⟩ := h
  rw [funext₂ hv]
  clear hv
  induction ts with
  | nil => exact isConfigurationSum_zero oN c
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact IsConfigurationSum.add ⟨[⟨t.weight, t.points, t.place, t.degree, t.kernel,
      isSmoothOnCompactification_of_dim_zero _⟩], fun q β => (add_zero _).symm⟩ ih

end DimensionZero

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **A functional is regular if and only if it and its derivation have logarithmic corners.** -/
theorem isRegularState_iff (hA : IsClopen aPart)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} :
    IsRegularState oN F ↔ IsLogRegular oN F := by
  refine ⟨fun h r k c => ?_, fun h r k c => ?_⟩
  · obtain ⟨⟨e₀, he⟩, hs⟩ := h r k c
    refine ⟨e₀, fun e => ⟨fun hlt q β => ⟨he e hlt q β, ?_⟩,
      isLogSum_of_isConfigurationSum (hs e), ?_⟩⟩
    · rw [orderCoefficient_fieldDerivation, show orderCoefficient F r c e = fun _ _ => 0 from
        funext₂ (he e hlt)]
      simp [functionDerivation, replaceField]
    · rw [orderCoefficient_fieldDerivation]
      exact (isLogSum_of_isConfigurationSum
        (isConfigurationSum_functionDerivation hA (hs e))).const_mul _
  · obtain ⟨e₀, he⟩ := h r k c
    refine ⟨⟨e₀, fun e hlt q β => ((he e).1 hlt q β).1⟩, fun e => ?_⟩
    obtain ⟨-, h1, h2⟩ := he e
    rcases eq_or_ne n 0 with rfl | hn
    · exact isConfigurationSum_of_dim_zero h1
    refine isConfigurationSum_of_isLogSum hn hA h1 ?_
    set s : ℤˣ := ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable)).negOnePow
    have h3 := h2.const_mul ((s : ℤ) : ℂ)
    rw [orderCoefficient_fieldDerivation] at h3
    refine cast (congrArg _ (funext₂ fun q β => ?_)) h3
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]

end QuantisationTheory.BVBFV

end
