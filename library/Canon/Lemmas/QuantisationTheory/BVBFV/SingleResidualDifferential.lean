/-
The differential on the residual coordinates of a space of residual fields.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleLeafSum

/-!
# The differential of the residual coordinates

In a space of residual fields the de Rham differential of a representative is a combination of
representatives, so the coordinate vector of one goes to those of the others, times the sign of
its parameter.  The state with the derivation by this linear field solves the master equation.

## Main definitions

* `QuantisationTheory.BVBFV.residualDifferential`: the linear field.

## Main results

* `QuantisationTheory.BVBFV.carriesDifferentialSum_residualDifferential`
* `QuantisationTheory.BVBFV.coeff_master_feynmanState_add_derivation_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- The linear field on the residual coordinates given by the differential of a space of residual
fields, with the signs of the parameters. -/
def residualDifferential (W : ResidualSpace P) (ι : Type) :
    GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) (-1) where
  components
    | Sum.inl (true, j, s) =>
        (Finset.univ.filter fun r : W.Res => W.deg r = W.deg s + 1).toList.map fun r =>
          ⟨Sum.inl (true, j, r), (((((W.gaugeData.variables ι).degree
            (Sum.inl (true, j, s))).negOnePow : ℤ) : ℝ) * W.differential s r) •
              LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inl (false, j, s) =>
        (Finset.univ.filter fun r : W.Res => W.deg r + 1 = W.deg s).toList.map fun r =>
          ⟨Sum.inl (false, j, r), (((((W.gaugeData.variables ι).degree
            (Sum.inl (false, j, s))).negOnePow : ℤ) : ℝ) *
              ((-1) ^ (n + 1 + W.deg r) * W.differential r s)) •
                LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inr _ => []
  degree_eq
    | Sum.inl (true, j, s), _, h => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      have hd := (Finset.mem_filter.1 (Finset.mem_toList.1 hr)).2
      show 1 - (W.deg r : ℤ) = 1 - (W.deg s : ℤ) + -1
      omega
    | Sum.inl (false, j, s), _, h => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      have hd := (Finset.mem_filter.1 (Finset.mem_toList.1 hr)).2
      show (W.deg r : ℤ) - 2 = (W.deg s : ℤ) - 2 + -1
      omega
    | Sum.inr _, _, h => absurd h List.not_mem_nil

/-- The forms of the images of an `A`-coordinate add up to its signed differential. -/
theorem sum_wedgeValue_residualDifferential_true (W : ResidualSpace P) (j : ι) (s : W.Res) (v : ℝ)
    (x : P.M) {q : ℕ} (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (((residualDifferential W ι).apply ⟨Sum.inl (true, j, s), v⟩).map fun z =>
        wedgeValue [residualForm (G := W.gaugeData) (l := [z]) 0 x] u).sum =
      ((((W.gaugeData.variables ι).degree (Sum.inl (true, j, s))).negOnePow : ℤ) : ℝ) *
        wedgeValue [(⟨W.deg s + 1, Manifold.extDeriv (𝓡∂ (n + 1))
          (fun y => v • (W.chi s).1 y) x⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u := by
  simp only [GradedMap.apply, residualDifferential, List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  by_cases hq : q = W.deg s + 1
  · subst hq
    refine Eq.trans ?_ (congrArg (_ * ·) ((wedgeValue_singleton_apply _ u).trans
      (congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg s + 1)]→L[ℝ] ℝ => f u)
        (congrFun (Manifold.extDeriv_smul v (W.chi s).1) x)))).symm
    refine Eq.trans ?_ (congrArg (fun t => _ * (v * t)) (W.extDeriv_chi s x u)).symm
    simp only [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans (Finset.sum_filter_of_ne fun r _ hne => ?_)
    · refine (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] [] (q := W.deg r) _
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg r)]→L[ℝ] ℝ from (W.chi r).1 x) u).trans ?_
      show (_ * v : ℝ) * _ = _
      simp only [List.nil_append]
      ring
    · by_contra h
      exact hne (by simp [W.differential_eq_zero s r h])
  · rw [wedgeValue_of_degree_ne _ (by simpa [degreeSum] using Ne.symm hq), mul_zero]
    refine Finset.sum_eq_zero fun r hr => wedgeValue_of_degree_ne _ ?_ u
    show W.deg r + 0 ≠ q
    have := (Finset.mem_filter.1 hr).2
    omega

/-- The forms of the images of a `B`-coordinate add up to its signed differential. -/
theorem sum_wedgeValue_residualDifferential_false (W : ResidualSpace P) (j : ι) (s : W.Res) (v : ℝ)
    (x : P.M) {q : ℕ} (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (((residualDifferential W ι).apply ⟨Sum.inl (false, j, s), v⟩).map fun z =>
        wedgeValue [residualForm (G := W.gaugeData) (l := [z]) 0 x] u).sum =
      ((((W.gaugeData.variables ι).degree (Sum.inl (false, j, s))).negOnePow : ℤ) : ℝ) *
        wedgeValue [(⟨n + 1 - W.deg s + 1, Manifold.extDeriv (𝓡∂ (n + 1))
          (fun y => v • (W.chiDual s).1 y) x⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u := by
  simp only [GradedMap.apply, residualDifferential, List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  by_cases hq : q = n + 1 - W.deg s + 1
  · subst hq
    refine Eq.trans ?_ (congrArg (_ * ·) ((wedgeValue_singleton_apply _ u).trans
      (congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg s + 1)]→L[ℝ] ℝ => f u)
        (congrFun (Manifold.extDeriv_smul v (W.chiDual s).1) x)))).symm
    refine Eq.trans ?_ (congrArg (fun t => _ * (v * t)) (W.extDeriv_chiDual s x u)).symm
    simp only [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans (Finset.sum_filter_of_ne fun r _ hne => ?_)
    · refine (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] [] (q := n + 1 - W.deg r) _
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ from (W.chiDual r).1 x) u).trans ?_
      show (_ * v : ℝ) * _ = _
      simp only [List.nil_append]
      ring
    · by_contra h
      exact hne (by simp [W.differential_eq_zero r s (Ne.symm h)])
  · rw [wedgeValue_of_degree_ne _ (by simpa [degreeSum] using Ne.symm hq), mul_zero]
    refine Finset.sum_eq_zero fun r hr => wedgeValue_of_degree_ne _ ?_ u
    show n + 1 - W.deg r + 0 ≠ q
    have := (Finset.mem_filter.1 hr).2
    have := W.deg_le s
    omega

/-- An image of a residual coordinate is a shifted leaf for it. -/
theorem shifted_of_mem_residualDifferential (W : ResidualSpace P) {b : Bool} {j : ι} {s : W.Res}
    {v : ℝ} {z : (W.gaugeData.variables ι).Point}
    (hz : z ∈ (residualDifferential W ι).apply ⟨Sum.inl (b, j, s), v⟩) :
    (∃ r, z.1 = Sum.inl (b, j, r)) ∧
      variableFormDegree W.gaugeData z.1 =
        variableFormDegree W.gaugeData (Sum.inl (b, j, s) : CompositeIndex ι W.Res) + 1 ∧
      (W.gaugeData.variables ι).degree z.1 =
        (W.gaugeData.variables ι).degree (Sum.inl (b, j, s)) - 1 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
  have hdeg := (residualDifferential W ι).degree_eq _ c hc
  cases b <;> obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc <;>
    have hd := (Finset.mem_filter.1 (Finset.mem_toList.1 hr)).2
  · refine ⟨⟨r, rfl⟩, ?_, hdeg⟩
    show n + 1 - W.deg r = n + 1 - W.deg s + 1
    have := W.deg_le s
    omega
  · exact ⟨⟨r, rfl⟩, hd, hdeg⟩

/-- The images of a residual coordinate share out the differential of its form. -/
theorem carriesDifferentialSum_residualDifferential (W : ResidualSpace P)
    (l : List (W.gaugeData.variables ι).Point) (a : Fin l.length) :
    CarriesDifferentialSum a ((residualDifferential W ι).apply (l.get a)) := by
  obtain ⟨x₀, hl⟩ : ∃ x₀, l.get a = x₀ := ⟨_, rfl⟩
  rcases x₀ with ⟨⟨b, j, s⟩ | c, v⟩
  swap
  · refine ⟨fun _ => by rw [hl]; rfl, fun hb => ?_⟩
    rw [hl] at hb
    exact absurd hb (Option.some_ne_none _)
  have hb : CompositeIndex.block? (l.get a).1 = none := by rw [hl]; rfl
  refine ⟨fun h => absurd hb h, fun _ => ⟨fun z hz => ?_, fun x w => ?_⟩⟩
  · rw [hl] at hz
    obtain ⟨⟨r, hr⟩, hf, hD⟩ := shifted_of_mem_residualDifferential W hz
    exact ⟨⟨b, j, s, r, by rw [hl], hr⟩, by rw [hl]; exact hf, by rw [hl]; exact hD⟩
  · rw [← wedgeValue_singleton_apply _ w]
    revert w
    suffices key : ∀ (q : ℕ) (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        (((residualDifferential W ι).apply (l.get a)).map fun z =>
          wedgeValue [residualForm (G := W.gaugeData) (l := [z]) 0 x] u).sum =
        ((((W.gaugeData.variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) *
          wedgeValue [(⟨variableFormDegree W.gaugeData (l.get a).1 + 1,
            (show EuclideanSpace ℝ (Fin (n + 1))
                [⋀^Fin (variableFormDegree W.gaugeData (l.get a).1 + 1)]→L[ℝ] ℝ from
              Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := W.gaugeData) a) x)⟩ :
            HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u from fun w => key _ w
    intro q u
    cases b
    · rw [sigma_extDeriv_residualFieldForm hb (q := n + 1 - W.deg s) (by rw [hl]; rfl)
        (fun y => (show ℝ from v) • (W.chiDual s).1 y)
        (fun y => by unfold residualForm; rw [hl]; rfl) x, hl]
      exact sum_wedgeValue_residualDifferential_false W j s v x u
    · rw [sigma_extDeriv_residualFieldForm hb (q := W.deg s) (by rw [hl]; rfl)
        (fun y => (show ℝ from v) • (W.chi s).1 y)
        (fun y => by unfold residualForm; rw [hl]; rfl) x, hl]
      exact sum_wedgeValue_residualDifferential_true W j s v x u

/-- **The master equation on a space of residual fields**, with the derivation by its
differential added. -/
theorem coeff_master_feynmanState_add_derivation_eq_zero [Fintype ι] [DecidableEq ι]
    {V : Interaction n P.M ι} (W : ResidualSpace P) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData) (K : ℕ)
    (l : List (W.gaugeData.variables ι).Point) :
    PowerSeries.coeff K (W.master V
        (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) l +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation (residualDifferential W ι)
          (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) l) = 0 :=
  coeff_masterOperator_add_derivation_eq_zero (isStokesGaugeData W) (isBoundaryAdapted W)
    hcme hV hhidden _ (carriesDifferentialSum_residualDifferential W) K l

end QuantisationTheory.BVBFV
