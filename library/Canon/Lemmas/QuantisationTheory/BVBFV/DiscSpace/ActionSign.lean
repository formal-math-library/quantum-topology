/-
Residual spaces with a differential in any dimension, and the sign of their action on the disc.
-/
import Canon.Lemmas.FieldTheory.BVBFV.DiscModel
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.AcyclicPair
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.InteriorForms
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence

/-!
# Residual spaces with a differential in every degree

A non-empty polarised manifold of dimension `d = n + 1` has, for every `p ≤ n`, a space of
residual fields with a differential one from a coordinate of degree `p` to one of degree `p + 1`:
the cohomological one with an acyclic pair added.  On the disc, where `d = 2`, this gives the
residual action in both degrees.

## Main results

* `QuantisationTheory.BVBFV.AcyclicPair.exists_differential_eq_one`: the spaces.
* `QuantisationTheory.BVBFV.AcyclicPair.exists_residualAction_disc`: for `p = 0` and for `p = 1`
  the action on the pair is `+ i/ħ` times the product of the values, as `(1 - p) (2 - p)` is even.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.AcyclicPair

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A non-empty polarised manifold has an interior point. -/
theorem exists_isInteriorPoint (x : P.M) : ∃ c : P.M, (𝓡∂ (n + 1)).IsInteriorPoint c := by
  set e := extChartAt (𝓡∂ (n + 1)) x
  obtain ⟨U, hU, hxU, hsub⟩ :=
    mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x)
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1
    ((𝓡∂ (n + 1)).range_subset_closure_interior
      (extChartAt_target_subset_range x (e.map_source (mem_extChartAt_source x)))) U hU hxU
  have hzt : z ∈ interior e.target := interior_maximal
    (fun y hy => hsub ⟨hy.1, interior_subset hy.2⟩) (hU.inter isOpen_interior) ⟨hzU, hz⟩
  refine ⟨e.symm z, (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace (n + 1)) x)
    (by rw [← extChartAt_source (𝓡∂ (n + 1)) x]; exact e.map_target (interior_subset hzt))).2 ?_⟩
  show e (e.symm z) ∈ interior e.target
  rw [e.right_inv (interior_subset hzt)]
  exact hzt

variable (W : ResidualSpace P)

/-- The pairing of a dual form with a combination is its coefficient. -/
theorem wedgeIntegral_chiDual_formA (r : W.Res) (a : W.Res → ℝ) :
    P.wedgeIntegral (W.chiDual r).1 (formA W (W.deg r) a).1 = a r := by
  classical
  show integralForm (W.deg r) (n + 1 - W.deg r) (W.chiDual r) (formA W (W.deg r) a) = a r
  rw [← show chiDualTerm W (n + 1 - W.deg r) r = W.chiDual r from dif_pos rfl]
  simp only [formA, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, smul_eq_mul]
  refine (Finset.sum_eq_single r (fun s _ hs => ?_) (by simp)).trans ?_
  · show a s * P.wedgeIntegral _ _ = 0
    rw [wedgeIntegral_chiTerm W (W.deg_le r) r s, if_neg fun h => hs h.1.symm, mul_zero]
  · show a r * P.wedgeIntegral _ _ = a r
    rw [wedgeIntegral_chiTerm W (W.deg_le r) r r, if_pos ⟨rfl, rfl⟩, mul_one]

/-- The pairing of a combination of dual forms with a form is its coefficient. -/
theorem wedgeIntegral_formB_chi (s : W.Res) (b : W.Res → ℝ) {q : ℕ} (hq : W.deg s = q) :
    P.wedgeIntegral (formB W (n + 1 - q) b).1 (W.chi s).1 = b s := by
  classical
  subst hq
  show integralForm (W.deg s) (n + 1 - W.deg s) (formB W (n + 1 - W.deg s) b) (W.chi s) = b s
  rw [← show chiTerm W (W.deg s) s = W.chi s from dif_pos rfl]
  simp only [formB, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine (Finset.sum_eq_single s (fun r _ hr => ?_) (by simp)).trans ?_
  · show b r * P.wedgeIntegral _ _ = 0
    rw [wedgeIntegral_chiTerm W (W.deg_le s) r s, if_neg fun h => hr h.1, mul_zero]
  · show b s * P.wedgeIntegral _ _ = b s
    rw [wedgeIntegral_chiTerm W (W.deg_le s) s s, if_pos ⟨rfl, rfl⟩, mul_one]

/-- With zero differential the dual forms of all coefficients are closed. -/
theorem formB_mem_ker (hD : ∀ r s, W.differential r s = 0) (q : ℕ) (b : W.Res → ℝ) :
    formB W q b ∈ LinearMap.ker
      (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q) := by
  simp only [formB, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.coe_proj, Function.eval]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  rw [chiDualTerm]
  split
  next h => subst h; exact LinearMap.mem_ker.2 (extDeriv_chiDual_of_zero W hD r)
  next => exact Submodule.zero_mem _

variable {W}

/-- **Pairs that pair non-trivially can be made orthogonal to a space with zero differential.** -/
theorem exists_adjusted (hD : ∀ r s, W.differential r s = 0) {p : ℕ} (hp : p ≤ n)
    (α : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (β : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - (p + 1)))
    (h : P.wedgeIntegral β.1 (Manifold.extDeriv (𝓡∂ (n + 1)) α.1) ≠ 0) :
    ∃ (α' : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
      (β' : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - (p + 1))),
      P.wedgeIntegral β'.1 (Manifold.extDeriv (𝓡∂ (n + 1)) α'.1) = 1 ∧
      (∀ r, W.deg r = p → P.wedgeIntegral (W.chiDual r).1 α'.1 = 0) ∧
      ∀ s, W.deg s = p + 1 → P.wedgeIntegral β'.1 (W.chi s).1 = 0 := by
  classical
  let a : W.Res → ℝ := fun r =>
    if W.deg r = p then P.wedgeIntegral (W.chiDual r).1 α.1 else 0
  let b : W.Res → ℝ := fun s =>
    if W.deg s = p + 1 then P.wedgeIntegral β.1 (W.chi s).1 else 0
  have ha : IsHomogeneous W p a := fun r hr => if_neg hr
  let dA := relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p
  set v := P.wedgeIntegral β.1 (Manifold.extDeriv (𝓡∂ (n + 1)) α.1) with hv
  refine ⟨α - formA W p a, v⁻¹ • (β - formB W (n + 1 - (p + 1)) b), ?_, fun r hr => ?_,
    fun s hs => ?_⟩
  · have hd : dA (α - formA W p a) = dA α := by
      rw [map_sub, LinearMap.mem_ker.1 (formA_mem_ker W hD ha), sub_zero]
    let dα : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p + 1) :=
      ⟨_, extDeriv_mem_relativeForms P.isClopen_aPart α⟩
    have hB : P.wedgeIntegral (formB W (n + 1 - (p + 1)) b).1 dα.1 = 0 := by
      have e := wedgeIntegral_extDeriv (show n + 1 - (p + 1) + p = n by omega)
        (formB W (n + 1 - (p + 1)) b) α
      rw [show Manifold.extDeriv (𝓡∂ (n + 1)) (formB W (n + 1 - (p + 1)) b).1 = 0 from
        LinearMap.mem_ker.1 (formB_mem_ker W hD _ b), wedgeIntegral_zero_left] at e
      exact (mul_eq_zero.1 (neg_eq_zero.1 e.symm)).resolve_left (by simp)
    show P.wedgeIntegral (v⁻¹ • (β - formB W (n + 1 - (p + 1)) b)).1 (dA (α - formA W p a)) = 1
    rw [hd]
    show integralForm (p + 1) (n + 1 - (p + 1)) (v⁻¹ • (β - formB W (n + 1 - (p + 1)) b)) dα = 1
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
    show v⁻¹ * (P.wedgeIntegral β.1 dα.1 - P.wedgeIntegral (formB W _ b).1 dα.1) = 1
    rw [hB, sub_zero]
    exact inv_mul_cancel₀ h
  · subst hr
    show integralForm (W.deg r) _ (W.chiDual r) (α - formA W (W.deg r) a) = 0
    rw [map_sub]
    show P.wedgeIntegral _ _ - P.wedgeIntegral _ _ = 0
    rw [wedgeIntegral_chiDual_formA W r a, show a r = _ from if_pos rfl, sub_self]
  · show integralForm (W.deg s) _ (v⁻¹ • (β - formB W (n + 1 - (p + 1)) b)) (W.chi s) = 0
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
    show v⁻¹ * (P.wedgeIntegral _ _ - P.wedgeIntegral _ _) = 0
    rw [wedgeIntegral_formB_chi W s b hs, show b s = _ from if_pos hs, sub_self, mul_zero]

/-- **Spaces with a differential in every degree**: on a non-empty polarised manifold of dimension
`n + 1`, for every `p ≤ n`. -/
theorem exists_differential_eq_one (x : P.M) {p : ℕ} (hp : p ≤ n) :
    ∃ (W : ResidualSpace P) (r s : W.Res),
      W.deg r = p ∧ W.deg s = p + 1 ∧ W.differential r s = 1 := by
  obtain ⟨c, hc⟩ := exists_isInteriorPoint x
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨bases⟩ := nonempty_residualBases gf
  obtain ⟨α, β, h⟩ := exists_wedgeIntegral_extDeriv_ne_zero P hc hp
  obtain ⟨α', β', h1, h2, h3⟩ :=
    exists_adjusted (W := ResidualSpace.ofBases bases) (fun _ _ => rfl) hp α β h
  exact exists_acyclicPair _ α' β' hp (fun _ _ => rfl) h1 h2 h3

variable (W) {ι : Type} [DecidableEq ι]

/-- The coefficient of the action on a pair with differential one. -/
theorem actionCoefficient_of_differential {r s : W.Res} (h : W.differential r s = 1) (i : ι) :
    W.actionCoefficient (false, i, s) (true, i, r) =
      (((1 - (W.deg r : ℤ)) * ((n : ℤ) + 1 - W.deg r)).negOnePow : ℤ) := by
  simp [ResidualSpace.actionCoefficient, h]

/-- **The action in dimension two**: for `p = 0` and `p = 1` the disc has a space with coordinates
of degrees `p`, `p + 1` on which `(i/ħ) ∫ ⟨b, da⟩` is `+ i u v/ħ` for `z⁺` before `z`. -/
theorem exists_residualAction_disc {p : ℕ} (hp : p ≤ 1) (i : ι) :
    ∃ (W : ResidualSpace DiscModel.disc) (r s : W.Res),
      W.deg r = p ∧ W.deg s = p + 1 ∧ W.differential r s = 1 ∧
      W.actionCoefficient (false, i, s) (true, i, r) = 1 ∧
      ∀ u v : ℝ, W.residualAction (ι := ι)
          [⟨Sum.inl (false, i, s), u⟩, ⟨Sum.inl (true, i, r), v⟩] =
        constantCoefficient (Complex.I * ((u * v : ℝ) : ℂ)) (-1) := by
  obtain ⟨W, r, s, hr, hs, hd⟩ := exists_differential_eq_one
    (P := DiscModel.disc) (BordismB.disc.outEnd (1 : Circle)) hp
  have he : W.actionCoefficient (false, i, s) (true, i, r) = 1 := by
    rw [actionCoefficient_of_differential W hd i, hr]
    interval_cases p <;> simp
  refine ⟨W, r, s, hr, hs, hd, he, fun u v => ?_⟩
  simp only [ResidualSpace.residualAction]
  rw [he, mul_one]

end QuantisationTheory.BVBFV.AcyclicPair

end
