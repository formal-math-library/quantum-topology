/-
The exponent of a Gaussian factor of the pull-back of a state.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.GaussianStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LeafBound
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward

/-!
# The exponent of a Gaussian factor

If the pull-back of a state to the sum of a space with lines is the exponential of a quadratic
functional on the lines times a remaining factor, the quadratic functional is the pull-back of the
residual action.

## Main results

* `QuantisationTheory.BVBFV.difference_eq_zero_of_factor`
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Algebra

variable {m : ℕ} {de : Fin m → ℤ} {G : GradedSpace.{0}} {q : Matrix (Fin m) (Fin m) ℝ}

theorem twist_neg_seriesQuadratic (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (b : ℤ) :
    twist b (-seriesQuadratic de q G) = -seriesQuadratic de q G := funext fun k => by
  have h := congrFun (twist_seriesQuadratic de G q hq b) k
  simp only [twist, Pi.neg_apply, mul_neg] at h ⊢
  rw [h]

/-- The exponential of the negative exponent undoes that of the exponent. -/
theorem mul_exp_neg_mul_exp (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (g : List (G.prod (lineSpace de)).Point → StateRing) :
    mul (exp (-seriesQuadratic de q G)) (mul (exp (seriesQuadratic de q G)) g) = g := by
  rw [← mul_assoc', ← exp_add (twist_neg_seriesQuadratic hq) (twist_seriesQuadratic de G q hq),
    neg_add_cancel, exp_zero', one_mul']

/-- A series average eventually equals its truncations, coefficient by coefficient. -/
theorem eventually_coeff_truncatedExpectation
    {g : List (G.prod (lineSpace de)).Point → StateRing} {Ψ₀ : List G.Point → StateRing}
    (h : IsSeriesExpectation de q G g Ψ₀) (l : List G.Point) (K : ℕ) :
    ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ₀ l) =
      PowerSeries.coeff K (truncatedExpectation de q G N g l) := by
  obtain ⟨hfin, hval⟩ := h l K
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine Filter.eventually_atTop.2 ⟨B + 1, fun N hN => ?_⟩
  rw [hval, finsum_eq_finsetSum_of_support_subset _ (s := Finset.range N) fun j hj => ?_,
    truncatedExpectation, map_sum]
  · exact Finset.sum_congr rfl fun j _ => (PowerSeries.coeff_C_mul _ _ _).symm
  · have hne : j ≤ B := hB fun hc => hj (mul_eq_zero_of_right _ hc)
    exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))

end Algebra

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [hd : DecidableEq ι]
  {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

omit [Fintype ι] hd in
/-- A list of residual variables. -/
theorem exists_eq_map_inl {res : List (W.gaugeData.variables ι).Point}
    (h : ∀ x ∈ res, CompositeIndex.block? x.1 = none) :
    ∃ r : List ((Bool × ι × W.Res) × ℝ), r.length = res.length ∧
      res = r.map fun y => (⟨Sum.inl y.1, y.2⟩ : (W.gaugeData.variables ι).Point) := by
  induction res with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x res ih =>
    obtain ⟨r, hr, rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨y | a, v⟩ := x
    · exact ⟨(y, v) :: r, by rw [List.length_cons, List.length_cons, hr], rfl⟩
    · exact absurd (h _ List.mem_cons_self) (Option.some_ne_none _)

variable {m : ℕ} {de : Fin m → ℤ} {e : Fin m → Bool × ι × W.Res → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ}
  {g : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing}

omit hd in
/-- Lines go to residual variables. -/
theorem block_of_mem_apply_fibreMap (x : ((W'.gaugeData.variables ι).prod (lineSpace de)).Point)
    (hx : ∃ r, x = unitLine de _ r) (y : (W.gaugeData.variables ι).Point)
    (hy : y ∈ (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)).apply x) :
    CompositeIndex.block? y.1 = none := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
  rfl

variable
  (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
  (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
  (hg₂ : ∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)

include he hq hg₂ in
/-- **The quadratic part of the exponent on the lines is that of the residual action**, if the
remaining factor is one at order zero on residual variables. -/
theorem difference_eq_zero_of_factor {R : List (W.gaugeData.variables ι).Point → StateRing}
    (hR : ∀ res : List (W.gaugeData.variables ι).Point,
      (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
        PowerSeries.coeff 0 (R res) = if res = [] then 1 else 0)
    (hFR : comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
      (mul (exp W.residualAction) R) = mul (exp (seriesQuadratic de q _)) g) (r s : Fin m) :
    (-seriesQuadratic de q (W'.gaugeData.variables ι) +
      comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) W.residualAction)
        [unitLine de _ r, unitLine de _ s] = 0 := by
  set L := fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)
  set D := -seriesQuadratic de q (W'.gaugeData.variables ι) + comap L W.residualAction
  have hneg := twist_neg_seriesQuadratic (G := W'.gaugeData.variables ι) hq
  have hA : ∀ b, twist b (comap L (W.residualAction (ι := ι))) = comap L W.residualAction :=
    fun b => by rw [← comap_twist, twist_residualAction]
  have hg : g = mul (exp D) (comap L R) := by
    rw [← mul_exp_neg_mul_exp hq g, ← hFR, comap_mul, comap_exp L (twist_residualAction W),
      ← mul_assoc', ← exp_add hneg hA]
  have hDt : ∀ b, twist b D = D := fun b => funext fun k => by
    have h1 := congrFun (hneg b) k
    have h2 := congrFun (hA b) k
    simp only [twist, Pi.add_apply, D, mul_add] at h1 h2 ⊢
    rw [h1, h2]
  have hD2 : ∀ k, k.length ≠ 2 → D k = 0 := fun k hk => by
    simp only [D, Pi.add_apply, Pi.neg_apply, seriesQuadratic_eq_zero de _ q k hk,
      comap_eq_zero_of_length L (residualAction_eq_zero W) k hk, neg_zero, add_zero]
  have hexp1 : ∀ x, exp D [x] = 0 := fun x => by
    rw [exp_cons hDt, mul_nil, exp_nil, mul_one]
    exact hD2 [x] (by simp)
  have hexp2 : ∀ x y, exp D [x, y] = D [x, y] := fun x y => by
    rw [exp_cons hDt, mul_cons, mul_nil, mul_nil, exp_nil, mul_one,
      show insertion y (exp D) [] = exp D [y] from rfl, hexp1, mul_zero, add_zero]
    rfl
  have hX : ∀ a : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point, a ≠ [] →
      (∀ x ∈ a, ∃ t, x = unitLine de _ t) → PowerSeries.coeff 0 (comap L R a) = 0 := by
    intro a hne ha
    rw [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hlen, hres⟩ := marked_of_mem_choices (p := fun y => CompositeIndex.block? y.1 = none)
      L block_of_mem_apply_fibreMap ha hk
    exact (hR k hres).trans
      (if_neg fun hc => hne (List.length_eq_zero_iff.1 (by rw [← hlen, hc]; rfl)))
  have h0 : PowerSeries.coeff 0 (D [unitLine de _ r, unitLine de _ s]) = 0 := by
    have h := hg₂ r s
    rw [hg] at h
    simp only [mul, splits, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append, hexp1,
      hexp2, exp_nil, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, map_add,
      comap_nil, GradedSpace.listDegree, koszulSign_zero_right] at h
    rw [hX [unitLine de _ r, unitLine de _ s] (by simp) (by simp), add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul] at h
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [show PowerSeries.constantCoeff (R []) = 1 by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (hR [] (by simp)).trans (if_pos rfl), mul_one] at h
    exact h
  have hC : ∃ z, D [unitLine de _ r, unitLine de _ s] = PowerSeries.C z := by
    have hL : comap L W.residualAction [unitLine de _ r, unitLine de _ s] =
        actionCoeff ((1 : ℝ) * 1 * actionValue W (e r) (e s)) := by
      rw [comap_pair]
      simp only [L, GradedMap.apply, fibreMap, List.map_map, Function.comp_def,
        Finset.sum_map_toList]
      exact sum_residualAction (e r) (e s) (he r) (he s) 1 1
    have hDv : D [unitLine de _ r, unitLine de _ s] =
        -seriesQuadratic de q (W'.gaugeData.variables ι) [unitLine de _ r, unitLine de _ s] +
          actionCoeff ((1 : ℝ) * 1 * actionValue W (e r) (e s)) := congrArg (_ + ·) hL
    rw [hDv, actionCoeff_apply]
    simp only [seriesQuadratic, constantCoefficient, ← map_neg, ← map_add]
    exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := hC
  rw [hz, PowerSeries.coeff_C, if_pos rfl] at h0
  rw [hz, h0, map_zero]

end QuantisationTheory.BVBFV
