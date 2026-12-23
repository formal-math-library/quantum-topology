/-
The series of the joined forms, read in a space with the coordinates of both pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedData
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessAverage
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Leaves
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateDegree
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph

/-!
# The series of the joined forms

The sum over graphs of the forms joined at the seam has constant one, no pair of residual
coordinates without vertices, and, read in a space of residual fields with the coordinates of both
pieces, boundedly many residual coordinates at each order and weight.

## Main results

* `QuantisationTheory.BVBFV.comap_pairCoordinates_apply`
* `QuantisationTheory.BVBFV.exists_vanishesBeyond_comap_pairCoordinates`
* `QuantisationTheory.BVBFV.coeff_zero_joinedState`
* `QuantisationTheory.BVBFV.hasDegree_comap_pairCoordinates`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} [Fintype ι] {U : ResidualSpace P} {σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
  {hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r)}

omit [Fintype ι] in
/-- Reading in the coordinates of the space renames the variables. -/
theorem comap_pairCoordinates_apply (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
    (l : List (U.gaugeData.variables ι).Point) :
    comap (pairCoordinates G c₁ c₂ U σ hσ) F l =
      F (l.map fun x => match x with
        | ⟨Sum.inl y, v⟩ => ⟨Sum.inl (y.1, y.2.1, σ y.2.2), v⟩
        | ⟨Sum.inr a, v⟩ => ⟨Sum.inr a, v⟩) := by
  induction l generalizing F with
  | nil => exact comap_nil _ _
  | cons x l ih =>
    refine Eq.trans ?_ (ih (insertion (match x with
      | ⟨Sum.inl y, v⟩ => ⟨Sum.inl (y.1, y.2.1, σ y.2.2), v⟩
      | ⟨Sum.inr a, v⟩ => ⟨Sum.inr a, v⟩) F))
    exact congrFun (insertion_comap_pairCoordinates G c₁ c₂ x F) l

variable {V : Interaction n P.M ι}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

omit [Fintype ι] in
/-- The series of the joined forms has constant one and no pair of residual coordinates without
vertices. -/
theorem coeff_zero_joinedState :
    PowerSeries.coeff 0 (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
        P.boundaryOrientation []) = 1 ∧
      ∀ y y', PowerSeries.coeff 0 (feynmanState V (joinedData c₁ c₂ G chi chiDual eta)
        P.orientation P.boundaryOrientation
        [residualEntry G c₁ c₂ (y : (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ),
          residualEntry G c₁ c₂ y']) = 0 :=
  ⟨coeff_zero_feynmanState_empty _ _,
    fun y y' => coeff_feynmanState_eq_zero_of_lt V (joinedData c₁ c₂ G chi chiDual eta) _ _ 0
      [y, y'] [] (lt_of_eq_of_lt (by simp) (Nat.succ_pos _))⟩

omit [Fintype ι] in
/-- **Read in the space, the series carries boundedly many residual coordinates** at each order
and weight. -/
theorem exists_vanishesBeyond_comap_pairCoordinates (K C : ℕ) :
    ∃ m, VanishesBeyond K C m (comap (pairCoordinates G c₁ c₂ U σ hσ)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
        P.boundaryOrientation)) := by
  refine ⟨K * (∑ t, V.arity t) + C + 1, fun res k hres hk hlen j hj => ?_⟩
  obtain ⟨r, hr, rfl⟩ := exists_eq_map_inl hres
  rw [map_zero]
  refine (congrArg (PowerSeries.coeff j) (comap_pairCoordinates_apply (hσ := hσ) _ _)).trans ?_
  rw [List.map_append, List.map_map]
  refine Eq.trans (congrArg (fun s => PowerSeries.coeff j (feynmanState V
    (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation (s ++ _))) ?_)
    (coeff_feynmanState_eq_zero_of_lt V (joinedData c₁ c₂ G chi chiDual eta) _ _ j
      (r.map fun y => ((y.1.1, y.1.2.1, σ y.1.2.2), y.2)) _ ?_)
  · rw [List.map_map]
    rfl
  · rw [List.length_map, hr]
    refine lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hj) (le_trans ?_
      (((sum_variableWeight k).symm ▸ Nat.le_add_left _ _ : _ ≤ (k.map variableWeight).sum).trans
        hk))) (by omega)
    refine le_of_eq (congrArg List.sum (List.map_map.trans (List.map_congr_left fun x _ => ?_)))
    obtain ⟨y | a, v⟩ := x <;> rfl

omit [Fintype ι] in
/-- Read in the space, the series has degree zero. -/
theorem hasDegree_comap_pairCoordinates :
    HasDegree 0 (comap (pairCoordinates G c₁ c₂ U σ hσ)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
        P.boundaryOrientation)) :=
  have hdeg : ∀ r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res,
      joinedDegree c₁ c₂ r ≤ n + 1 := fun r => by
    have h := U.deg_le (σ.symm r)
    rwa [hσ, Equiv.apply_symm_apply] at h
  hasDegree_comap _ (hasDegree_feynmanState (V := V) (G := joinedData c₁ c₂ G chi chiDual eta)
    P.orientation P.boundaryOrientation hdeg)

end QuantisationTheory.BVBFV
