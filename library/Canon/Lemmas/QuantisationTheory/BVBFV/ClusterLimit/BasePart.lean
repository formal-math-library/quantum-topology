/-
Families with a base part as their flat limit.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumParts

/-!
# Factors of the base

A form on configurations read at the stratum is a flat family and a base part.  It is the flat
limit of a continuous form, also after multiplication by a function which near the stratum does
not see the relative coordinates, and of every family which tends to it uniformly.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.baseFamily`: the form at the stratum.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.isFlatFamily_baseFamily`
* `QuantisationTheory.BVBFV.ClusterLimit.isFlatLimit_continuous`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Metric Function
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {J K : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
  {R : Z →L[ℝ] Z} {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {S : Set Z}

/-- The form `a` at the stratum, on the velocities along it. -/
def baseFamily (R : Z →L[ℝ] Z) (a : Z → Z [⋀^Fin k]→L[ℝ] ℝ) (_ : ℝ) (w : Z) :
    (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (a (w - R w)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ Z - R).comp (ContinuousLinearMap.fst ℝ Z ℝ))

theorem baseFamily_apply (a : Z → Z [⋀^Fin k]→L[ℝ] ℝ) (σ : ℝ) (w : Z) (u : Fin k → Z × ℝ) :
    baseFamily R a σ w u = a (w - R w) fun i => (u i).1 - R (u i).1 :=
  rfl

/-- **A base part.** -/
theorem isBasePart_baseFamily (hR : ∀ w, R (R w) = R w) (a : Z → Z [⋀^Fin k]→L[ℝ] ℝ) {x : Z}
    (hx : R x = 0) : IsBasePart R x (baseFamily R a 1) := fun y hy u => by
  simp [baseFamily_apply, hx, hy, hR]

/-- **A flat family.** -/
theorem isFlatFamily_baseFamily [MeasurableSpace Z] [BorelSpace Z] (hR : ∀ w, R (R w) = R w)
    {a : Z → Z [⋀^Fin k]→L[ℝ] ℝ} (hm : ∀ v, Measurable fun x => a x v) {B : ℝ}
    (hB : ∀ x ∈ S, ‖a x‖ ≤ B) : IsFlatFamily R H D S (baseFamily R a) where
  bound C := by
    refine ⟨|B| * ((1 + ‖R‖) * |C|) ^ k, by positivity, fun w hw _ σ _ u hu => ?_⟩
    rw [baseFamily_apply, ← Real.norm_eq_abs]
    refine ((a (w - R w)).le_opNorm _).trans (mul_le_mul ((hB _ hw).trans (le_abs_self _)) ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (abs_nonneg _))
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_).trans
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add le_rfl (R.le_opNorm _)).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_left ((hu i).1.trans (le_abs_self C)) (by positivity)
  homogeneous c _ w _ σ _ := ContinuousAlternatingMap.ext fun u => by
    simp [baseFamily_apply, radiusScale_apply, scaleVelocity, hR]
  measurable u := (hm fun i => (u i).1 - R (u i).1).comp
    (continuous_id.sub R.continuous).measurable

variable [FiniteDimensional ℝ Z]

/-- **The limit of a continuous form**, times a function `g` which near the stratum does not see
the relative coordinates. -/
theorem isFlatLimit_continuous (hR : ∀ w, R (R w) = R w) (hS : IsCompact S) {U : Set Z}
    (hU : IsOpen U) (hSU : S ⊆ U) {a : Z → Z [⋀^Fin k]→L[ℝ] ℝ} (ha : ContinuousOn a U)
    {g : Z → ℝ} {B : ℝ} (hgB : ∀ x ∈ S, |g x| ≤ B) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ x ∈ S, ∀ y, R y = y → ‖y‖ ≤ ρ → g (x + y) = g x) :
    IsFlatLimit R H D S
      (fun _ w => (g w • a w).compContinuousLinearMap (ContinuousLinearMap.fst ℝ Z ℝ))
      (baseFamily R (S.indicator fun x => g x • a x)) := fun C => by
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  set G : ℝ × (Z × Z) × (Fin k → Z) → ℝ := fun p =>
    a (p.2.1.1 + p.1 • p.2.1.2) fun i => p.2.2 i - R (p.2.2 i) + p.1 • R (p.2.2 i)
  set P : Set (ℝ × (Z × Z) × (Fin k → Z)) :=
    Icc 0 δ ×ˢ ((S ×ˢ closedBall 0 1) ×ˢ univ.pi fun _ => closedBall 0 C)
  have hmaps : MapsTo (fun p : ℝ × (Z × Z) × (Fin k → Z) => p.2.1.1 + p.1 • p.2.1.2) P U :=
    fun p hp => hδU (mem_cthickening_of_dist_le _ p.2.1.1 δ S hp.2.1.1 (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
      exact (mul_le_of_le_one_right hp.1.1 (mem_closedBall_zero_iff.1 hp.2.1.2)).trans hp.1.2))
  have hG : ContinuousOn G P := continuous_eval.comp_continuousOn
    ((ha.comp (Continuous.continuousOn (by fun_prop)) hmaps).prodMk
      (Continuous.continuousOn (by fun_prop)))
  obtain ⟨μ, hμ, -, hd⟩ := exists_modulus (isCompact_Icc.prod
    ((hS.prod (isCompact_closedBall 0 1)).prod (isCompact_univ_pi fun _ =>
      isCompact_closedBall 0 C))) hG
  refine ⟨min δ ρ, lt_min hδ hρ, fun r => |B| * μ r, by simpa using hμ.const_mul |B|,
    fun w hw hw1 σ _ u hu r hr => ?_⟩
  have hp : ((w - R w, R w), fun i => (u i).1) ∈
      (S ×ˢ closedBall (0 : Z) 1) ×ˢ univ.pi fun _ => closedBall (0 : Z) C :=
    ⟨⟨hw, mem_closedBall_zero_iff.2 hw1⟩, fun i _ => mem_closedBall_zero_iff.2 (hu i).1⟩
  have hgr : g (w - R w + r • R w) = g (w - R w) := hg _ hw _ (by rw [map_smul, hR]) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hw1).trans (hr.2.trans (min_le_right _ _)))
  have key := hd r (r, (w - R w, R w), fun i => (u i).1)
    ⟨⟨hr.1.le, hr.2.trans (min_le_left _ _)⟩, hp⟩ (0, (w - R w, R w), fun i => (u i).1)
    ⟨⟨le_rfl, hδ.le⟩, hp⟩ (by simp [Prod.dist_eq, abs_of_pos hr.1, hr.1.le])
  simp only [G, zero_smul, add_zero, Real.dist_eq] at key
  simp only [baseFamily_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    indicator_of_mem hw, Function.comp_def, scaleVelocity, radiusScale_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_prodMap',
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, hgr]
  rw [← mul_sub, abs_mul]
  exact mul_le_mul ((hgB _ hw).trans (le_abs_self _)) key (abs_nonneg _) (abs_nonneg _)

end QuantisationTheory.BVBFV.ClusterLimit

end
