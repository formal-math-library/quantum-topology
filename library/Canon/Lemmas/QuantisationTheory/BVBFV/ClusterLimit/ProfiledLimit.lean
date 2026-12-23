/-
Forms at profiled heights have base parts as limits.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.EdgeLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatParts
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Velocity

/-!
# Profiled heights near a stratum

A continuous form in configurations and finitely many values, read at the profiles of linear
heights which vanish on a stratum, tends at the radius of the stratum to the form at the value
zero on velocities without values: profiles and their rates are homogeneous, so they vanish with
the radius.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.profiledFamily`: the family.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_isFlatLimit_profiledFamily`
* `QuantisationTheory.BVBFV.ClusterLimit.hasFlatParts_profiledFamily`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Metric Function BVBFV
open scoped Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Limit

variable {n : ℕ} {J K : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
  {ι : Type*} [Fintype ι]
  {R : Z →L[ℝ] Z} {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {S : Set Z}

/-- The form `F` at the profiles of the heights `ℓ`, pulled back in configuration and width. -/
def profiledFamily (ℓ : ι → Z →L[ℝ] ℝ) (F : Z × (ι → ℝ) → (Z × (ι → ℝ)) [⋀^Fin k]→L[ℝ] ℝ)
    (h : ℝ) (w : Z) : (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (F (w, fun i => profile h (ℓ i w))).compContinuousLinearMap
    ((ContinuousLinearMap.fst ℝ Z ℝ).prod (ContinuousLinearMap.pi fun i =>
      homogeneityDefect (ℓ i w / h) • ContinuousLinearMap.snd ℝ Z ℝ +
        deriv unitProfile (ℓ i w / h) • (ℓ i).comp (ContinuousLinearMap.fst ℝ Z ℝ)))

omit [Fintype ι] in
theorem profiledFamily_apply (ℓ : ι → Z →L[ℝ] ℝ)
    (F : Z × (ι → ℝ) → (Z × (ι → ℝ)) [⋀^Fin k]→L[ℝ] ℝ) (h : ℝ) (w : Z) (u : Fin k → Z × ℝ) :
    profiledFamily ℓ F h w u = F (w, fun i => profile h (ℓ i w))
      fun j => ((u j).1, fun i => profileVelocity h (ℓ i w) (u j).2 (ℓ i (u j).1)) :=
  rfl

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

/-- **The limit of a profiled family**, for heights vanishing on the stratum. -/
theorem exists_isFlatLimit_profiledFamily (hR : ∀ w, R (R w) = R w) (hS : IsCompact S)
    {ℓ : ι → Z →L[ℝ] ℝ} (hℓ : ∀ i x, R x = 0 → ℓ i x = 0) {U : Set (Z × (ι → ℝ))}
    {F : Z × (ι → ℝ) → (Z × (ι → ℝ)) [⋀^Fin k]→L[ℝ] ℝ} (hF : ContinuousOn F U) {ρ : ℝ}
    (hρ : 0 < ρ) (hmove : ∀ x ∈ S, R x = 0 → ∀ y, R y = y → ‖y‖ ≤ ρ →
      ∀ τ : ι → ℝ, ‖τ‖ ≤ ρ → (x + y, τ) ∈ U) :
    ∃ a₀ : Z → Z [⋀^Fin k]→L[ℝ] ℝ, (∀ v, Measurable fun x => a₀ x v) ∧
      (∃ M, ∀ x ∈ S, ‖a₀ x‖ ≤ M) ∧
      IsFlatLimit R H D S (profiledFamily ℓ F) (baseFamily R a₀) := by
  classical
  set S₀ := S ∩ {x | R x = 0}
  have hS₀ : IsCompact S₀ := hS.inter_right (isClosed_eq R.continuous continuous_const)
  set g : Z → Z [⋀^Fin k]→L[ℝ] ℝ := fun x =>
    (F (x, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z (ι → ℝ))
  have hzero : MapsTo (fun x : Z => (x, (0 : ι → ℝ))) S₀ U := fun x hx => by
    simpa using hmove x hx.1 hx.2 0 (map_zero R) (by simpa using hρ.le) 0 (by simpa using hρ.le)
  have hg : ContinuousOn g S₀ :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      continuous_const).continuousOn.clm_apply
      (hF.comp (f := fun x : Z => (x, (0 : ι → ℝ))) (Continuous.continuousOn (by fun_prop)) hzero)
  refine ⟨S₀.indicator g, fun v => ?_, ?_, fun C => ?_⟩
  · have heq : (fun x => S₀.indicator g x v) = S₀.piecewise (fun x => g x v) 0 :=
      funext fun x => by by_cases hx : x ∈ S₀ <;> simp [hx]
    rw [heq]
    exact ((continuous_eval_const v).comp_continuousOn hg).measurable_piecewise
      continuousOn_const hS₀.measurableSet
  · obtain ⟨M, hM⟩ := hS₀.exists_bound_of_continuousOn hg
    refine ⟨|M|, fun x _ => ?_⟩
    by_cases hx : x ∈ S₀
    · rw [indicator_of_mem hx]
      exact (hM x hx).trans (le_abs_self M)
    · simp [hx]
  obtain ⟨Ch, hCh0, hCh⟩ := exists_abs_homogeneityDefect_le
  set L := ∑ i, ‖ℓ i‖
  set B := L + |unitProfile 0| + 1
  set B' := Ch * |C| + L * |C|
  set r₀ := min ρ (ρ / B)
  have hB0 : 0 < B := by positivity
  have hr₀ : 0 < r₀ := lt_min hρ (div_pos hρ hB0)
  set Q : Set Z := closedBall 0 1 ∩ {y | R y = y}
  have hQ : IsCompact Q :=
    (isCompact_closedBall 0 1).inter_right (isClosed_eq R.continuous continuous_id)
  set P : Set (ℝ × ((Z × Z) × (ι → ℝ)) × (Fin k → Z × (ι → ℝ))) :=
    Icc 0 r₀ ×ˢ (((S₀ ×ˢ Q) ×ˢ closedBall 0 B) ×ˢ
      univ.pi fun _ => closedBall 0 C ×ˢ closedBall 0 B')
  have hmaps : MapsTo (fun p : ℝ × ((Z × Z) × (ι → ℝ)) × (Fin k → Z × (ι → ℝ)) =>
      (p.2.1.1.1 + p.1 • p.2.1.1.2, p.1 • p.2.1.2)) P U := fun p hp => by
    refine hmove _ hp.2.1.1.1.1 hp.2.1.1.1.2 _ (by rw [map_smul, hp.2.1.1.2.2]) ?_ _ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
      exact (mul_le_of_le_one_right hp.1.1 (mem_closedBall_zero_iff.1 hp.2.1.1.2.1)).trans
        (hp.1.2.trans (min_le_left _ _))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
      exact (mul_le_mul (hp.1.2.trans (min_le_right _ _)) (mem_closedBall_zero_iff.1 hp.2.1.2)
        (norm_nonneg _) (div_nonneg hρ.le hB0.le)).trans_eq (div_mul_cancel₀ ρ hB0.ne')
  have hG : ContinuousOn (fun p : ℝ × ((Z × Z) × (ι → ℝ)) × (Fin k → Z × (ι → ℝ)) =>
      F (p.2.1.1.1 + p.1 • p.2.1.1.2, p.1 • p.2.1.2) fun j =>
        ((p.2.2 j).1 - R (p.2.2 j).1 + p.1 • R (p.2.2 j).1, p.1 • (p.2.2 j).2)) P :=
    continuous_eval.comp_continuousOn ((hF.comp (Continuous.continuousOn (by fun_prop))
      hmaps).prodMk (Continuous.continuousOn (by fun_prop)))
  obtain ⟨μ, hμ, -, hd⟩ := exists_modulus (isCompact_Icc.prod
    (((hS₀.prod hQ).prod (isCompact_closedBall 0 B)).prod (isCompact_univ_pi fun _ =>
      (isCompact_closedBall 0 C).prod (isCompact_closedBall 0 B')))) hG
  refine ⟨r₀, hr₀, μ, hμ, fun w hw hw1 σ hσ u hu r hr => ?_⟩
  have hRw : R (w - R w) = 0 := by rw [map_sub, hR, sub_self]
  have hℓw : ∀ i z, ℓ i (radiusScale R r z) = r * ℓ i z ∧ ℓ i (R z) = ℓ i z := fun i z => by
    have h0 : ℓ i (z - R z) = 0 := hℓ i _ (by rw [map_sub, hR, sub_self])
    rw [map_sub, sub_eq_zero] at h0
    exact ⟨by simp [radiusScale_apply, h0], h0.symm⟩
  have hℓ1 : ∀ i, ‖ℓ i‖ ≤ L := fun i =>
    Finset.single_le_sum (f := fun i => ‖ℓ i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  set d : ι → ℝ := fun i => profile σ (ℓ i w)
  set d' : Fin k → ι → ℝ := fun j i => profileVelocity σ (ℓ i w) (u j).2 (ℓ i (u j).1)
  have hd0 : ‖d‖ ≤ B := (pi_norm_le_iff_of_nonneg hB0.le).2 fun i => by
    have h1 : |ℓ i w| ≤ L := by
      rw [← (hℓw i w).2, ← Real.norm_eq_abs]
      exact (((ℓ i).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hw1)).trans (hℓ1 i)
    have h2 := (abs_le.1 (abs_profile_sub_abs_le hσ.1 (ℓ i w))).2
    have h3 : σ * unitProfile 0 ≤ |unitProfile 0| :=
      (le_abs_self _).trans ((abs_mul σ _).le.trans
        (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_pos hσ.1]; exact hσ.2)))
    rw [Real.norm_eq_abs, abs_of_pos (profile_pos hσ.1 _)]
    linarith
  have hd1 : ∀ j, ‖d' j‖ ≤ B' := fun j => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCh _) ((hu j).2.1.trans (le_abs_self C)) (abs_nonneg _) hCh0
    · rw [norm_mul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (abs_deriv_unitProfile_le _)).trans ?_
      exact ((ℓ i).le_opNorm _).trans (mul_le_mul (hℓ1 i) ((hu j).1.trans (le_abs_self C))
        (norm_nonneg _) (by positivity))
  have hp : (((w - R w, R w), d), fun j => ((u j).1, d' j)) ∈
      ((S₀ ×ˢ Q) ×ˢ closedBall (0 : ι → ℝ) B) ×ˢ
        univ.pi fun _ : Fin k => closedBall (0 : Z) C ×ˢ closedBall (0 : ι → ℝ) B' :=
    ⟨⟨⟨⟨hw, hRw⟩, mem_closedBall_zero_iff.2 hw1, hR w⟩, mem_closedBall_zero_iff.2 hd0⟩,
      fun j _ => ⟨mem_closedBall_zero_iff.2 (hu j).1, mem_closedBall_zero_iff.2 (hd1 j)⟩⟩
  have key := hd r (r, ((w - R w, R w), d), fun j => ((u j).1, d' j))
    ⟨⟨hr.1.le, hr.2⟩, hp⟩ (0, ((w - R w, R w), d), fun j => ((u j).1, d' j))
    ⟨⟨le_rfl, hr₀.le⟩, hp⟩ (by simp [Prod.dist_eq, abs_of_pos hr.1, hr.1.le])
  have hT : (fun i => profile (r * σ) (ℓ i (radiusScale R r w))) = r • d := funext fun i => by
    simp only [(hℓw i w).1, Pi.smul_apply, smul_eq_mul, d, profile, mul_div_mul_left _ _ hr.1.ne',
      mul_assoc]
  have hV : ∀ j, (fun i => profileVelocity (r * σ) (ℓ i (radiusScale R r w))
      (scaleVelocity R r (u j)).2 (ℓ i (scaleVelocity R r (u j)).1)) = r • d' j := fun j =>
    funext fun i => by
      show profileVelocity _ _ (r * (u j).2) (ℓ i (radiusScale R r (u j).1)) = _
      simp only [(hℓw i w).1, (hℓw i _).1, Pi.smul_apply, smul_eq_mul, d', profileVelocity,
        mul_div_mul_left _ _ hr.1.ne']
      ring
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, profiledFamily_apply]
  simp only [comp_apply, hT, hV]
  simpa [Real.dist_eq, baseFamily_apply, indicator_of_mem (show w - R w ∈ S₀ from ⟨hw, hRw⟩), g,
    scaleVelocity, radiusScale_apply, Function.comp_def] using key

end Limit

variable {n N q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Q ι : Type*} [Fintype V] [Fintype ι]
  {l : Coord (n + 2) →L[ℝ] ℝ} {e : Coord (n + 2)} {cls : V → Q}
  {z : (V → Coord (n + 2)) × E} {J K : Type} {H : J → (V → Coord (n + 2)) × E →L[ℝ] ℝ}
  {D : K → (V → Coord (n + 2)) × E →L[ℝ] Coord (n + 2)}
  {S : Set ((V → Coord (n + 2)) × E)}
  {A : (V → Coord (n + 2)) × E → V → Coord (n + 2) →L[ℝ] Coord N}
  {M : (V → Coord (n + 2)) × E → V → (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N}
  {Sh : (V → Coord (n + 2)) × E → V →
    Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2)}
  {ends : V × V}

/-- **A profiled family has flat parts**: its limit is one base part. -/
theorem hasFlatParts_profiledFamily (he : l e = 1) (hS : IsCompact S)
    {ℓ : ι → (V → Coord (n + 2)) × E →L[ℝ] ℝ}
    (hℓ : ∀ i x, stratumRel l e cls z x = 0 → ℓ i x = 0)
    {U : Set (((V → Coord (n + 2)) × E) × (ι → ℝ))}
    {F : ((V → Coord (n + 2)) × E) × (ι → ℝ) →
      (((V → Coord (n + 2)) × E) × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    (hF : ContinuousOn F U) {ρ : ℝ} (hρ : 0 < ρ)
    (hmove : ∀ x ∈ S, stratumRel l e cls z x = 0 → ∀ y, stratumRel l e cls z y = y → ‖y‖ ≤ ρ →
      ∀ τ : ι → ℝ, ‖τ‖ ≤ ρ → (x + y, τ) ∈ U) :
    HasFlatParts l e cls z H D S A M Sh ends (profiledFamily ℓ F) := by
  obtain ⟨a₀, hm, ⟨C, hC⟩, hlim⟩ :=
    exists_isFlatLimit_profiledFamily (stratumRel_stratumRel he) hS hℓ hF hρ hmove
  exact hasFlatParts_of_base (isFlatFamily_baseFamily (stratumRel_stratumRel he) hm hC) hlim
    fun x _ hx => isBasePart_baseFamily (stratumRel_stratumRel he) a₀ hx

end QuantisationTheory.BVBFV.ClusterLimit

end
