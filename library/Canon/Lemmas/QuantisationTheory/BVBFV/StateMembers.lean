/-
States made of others.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.MappedFields
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductState
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionRegular

/-!
# Members of the space of states

On a closed manifold products of states and the parts of a state on a union of components are
states.  The space of states does not depend on the orientation.

## Main results

* `QuantisationTheory.BVBFV.mul_mem_stateSpace`: **products of states are states**.
* `QuantisationTheory.BVBFV.stateSpace_neg`: both orientations have the same states.
* `QuantisationTheory.BVBFV.Union.comap_partMap_mem_stateSpace`: the part of a state.
-/

open Module Function Manifold
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}
  {F G : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}

/-- A regular functional has logarithmic corners on the fields. -/
theorem isRegularOnFields_of_isRegularState (hF : IsRegularState oN F) : IsRegularOnFields oN F :=
  fun k c => (hF [] k c).1.imp fun _ he e =>
    ⟨he e, isLogSum_of_isConfigurationSum ((hF [] k c).2 e)⟩

/-- **The product of two states is a state.** -/
theorem mul_mem_stateSpace (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (hG : G ∈ stateSpace ι aPart Empty Empty.elim oN) :
    _root_.BVBFV.mul F G ∈ stateSpace ι aPart Empty Empty.elim oN := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  obtain ⟨f₁, f₂⟩ := isLogRegular_iff.1 ((isRegularState_iff hA).1 hF₃)
  obtain ⟨g₁, g₂⟩ := isLogRegular_iff.1 ((isRegularState_iff hA).1 hG₃)
  refine ⟨mul_mem hF₁ hG₁, isLetterSymmetric_mul hF₁ hG₁ hF₂ hG₂,
    (isRegularState_iff hA).2 (isLogRegular_iff.2 ⟨f₁.mul hn g₁, ?_⟩)⟩
  rw [fieldDerivation_eq_derivation_differentialMap hA] at f₂ g₂ ⊢
  rw [derivation_mul]
  exact (f₂.mul hn g₁).add (f₁.twist.mul hn g₂)

/-- Regularity does not depend on the orientation. -/
theorem isConfigurationSum_neg {k : ℕ} {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    (h : IsConfigurationSum oN c Φ) : IsConfigurationSum (-oN) c Φ := by
  obtain ⟨ts, hv⟩ := h
  refine ⟨ts.map fun t => { t with weight := (-1 : ℂ) ^ t.points * t.weight }, fun q β => ?_⟩
  rw [hv, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, ConfigurationTerm.value, configurationIntegral_neg_orientation]
  have h1 : ((-1 : ℂ) ^ t.points) * (-1 : ℂ) ^ t.points = 1 := by rw [← mul_pow]; simp
  rw [show ({ t with weight := (-1 : ℂ) ^ t.points * t.weight } :
    ConfigurationTerm n N k).integrand = t.integrand from rfl]
  show _ = _ * t.weight * ((((t.parameterExponent c q).negOnePow : ℤˣ) : ℤ) : ℂ) * (_ * _)
  linear_combination (-(t.weight * (((t.parameterExponent c q).negOnePow : ℤˣ) : ℤ) *
    configurationIntegral (emptyOrientation n) oN
      (t.integrand (fun a => (c a).inDegree (q a)) β))) * h1

/-- **Both orientations have the same states.** -/
theorem stateSpace_neg {ρ : Type} {deg : ρ → ℕ} (oN : Manifold.Orientation (𝓡 n) N) :
    stateSpace ι aPart ρ deg (-oN) = stateSpace ι aPart ρ deg oN := by
  have h : ∀ (o : Manifold.Orientation (𝓡 n) N)
      (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ),
      IsRegularState o F → IsRegularState (-o) F := fun o F hF r k c =>
    ⟨(hF r k c).1, fun e => isConfigurationSum_neg ((hF r k c).2 e)⟩
  refine le_antisymm (fun F hF => ⟨hF.1, hF.2.1, ?_⟩) fun F hF => ⟨hF.1, hF.2.1, h oN F hF.2.2⟩
  simpa [Manifold.Orientation.neg_neg] using h (-oN) F hF.2.2

namespace Union

variable (s : TopologicalSpace.Clopens N)

/-- **The part of a state is a state.** -/
theorem comap_partMap_mem_stateSpace (hA : IsClopen aPart) {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) :
    comap (partMap s) F ∈ stateSpace ι aPart Empty Empty.elim oN := by
  have h : comap (partMap s) F =
      comap (mapFields fun b q => formPart s (bif b then aPart else aPartᶜ) q) F := funext fun l => by
    rw [comap_partMap, comap_mapFields]
    refine congrArg F (List.map_congr_left fun x _ => ?_)
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
    · exact r.elim
    · rfl
  rw [h]
  refine comap_mapFields_mem_stateSpace _ (fun b r q α => signedDerivative_formPart s ?_ r q α)
    hA hA (fun k c Φ => isLogSum_part s) hF
  cases b
  exacts [hA.compl.isClosed, hA.isClosed]

end Union

end QuantisationTheory.BVBFV

end
