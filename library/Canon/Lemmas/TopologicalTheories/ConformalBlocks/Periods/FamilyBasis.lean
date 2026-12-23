/-
Unit periods in a family of spanning holomorphic forms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearRatio
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Variation

/-!
# Forms with unit periods in a family

If smooth families of forms, holomorphic for the structures of the times near `t`, span the
holomorphic forms at `t` and have smooth periods, then smooth combinations of them have unit
periods on a basis of a Lagrangian subgroup.

## Main results

* `FarTopology.ConformalBlocks.exists_unit_periods_of_spanning`.
-/

open Set Filter AlgebraicTopology BordismB
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The inverse of a smooth family of invertible matrices is smooth. -/
theorem contDiffAt_matrix_inv_apply {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hQ : ∀ i j, ContDiffAt ℝ ∞ (fun τ => Q τ i j) t) (h : (Q t).det ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun τ => (Q τ)⁻¹ i j) t := by
  have hdet : ∀ {M : ℝ → Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, ContDiffAt ℝ ∞ (fun τ => M τ i j) t) → ContDiffAt ℝ ∞ (fun τ => (M τ).det) t :=
    fun {M} hM => by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun k _ => hM _ _)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((hdet hQ).inv h).mul (hdet fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hQ a b

section Combination

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A combination with smooth coefficients of smooth families is a smooth family. -/
theorem IsSmoothFormFamilyAt.sum_smul {ι : Type*} (s : Finset ι) {r : ι → ℝ → ℂ}
    {θ : ι → ℝ → CovectorField X} {t : ℝ} (hr : ∀ k, ∀ᶠ τ in 𝓝 t, ContDiffAt ℝ ∞ (r k) τ)
    (hθ : ∀ k, IsSmoothFormFamilyAt (θ k) t) :
    IsSmoothFormFamilyAt (fun τ => ∑ k ∈ s, r k τ • θ k τ) t := by
  classical
  intro x
  choose U hU hs using fun k => hθ k x
  have hV : ∀ᶠ τ in 𝓝 t, ∀ k ∈ s, ContDiffAt ℝ ∞ (r k) τ :=
    (eventually_all_finset s).2 fun k _ => hr k
  refine ⟨(⋂ k ∈ s, U k) ∩ Prod.fst ⁻¹' {τ | ∀ k ∈ s, ContDiffAt ℝ ∞ (r k) τ},
    inter_mem ((biInter_finset_mem s).2 fun k _ => hU k)
      (continuous_fst.continuousAt.preimage_mem_nhds hV), ?_⟩
  refine (ContDiffOn.sum (s := s) (f := fun k (p : ℝ × EuclideanSpace ℝ (Fin 2)) => r k p.1 •
    (θ k p.1 ((extChartAt (𝓡 2) x).symm p.2)).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (extChartAt (𝓡 2) x).symm p.2))
    fun k hk => ?_).congr fun p _ => ?_
  · have hr' : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => r k p.1)
        ((⋂ k ∈ s, U k) ∩ Prod.fst ⁻¹' {τ | ∀ k ∈ s, ContDiffAt ℝ ∞ (r k) τ}) :=
      fun p hp => ((hp.2 k hk).comp p contDiffAt_fst).contDiffWithinAt
    exact hr'.smul ((hs k).mono fun p hp => mem_iInter₂.1 hp.1 k hk)
  · beta_reduce
    rw [Finset.sum_apply]
    exact map_sum (AddMonoidHom.mk'
      (fun A : TangentSpace (𝓡 2) ((extChartAt (𝓡 2) x).symm p.2) →L[ℝ] ℂ => A.comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (extChartAt (𝓡 2) x).symm p.2))
      fun A A' => ContinuousLinearMap.ext fun v => rfl) _ s

end Combination

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The integral of a combination of closed forms along a smooth loop. -/
theorem pathIntegral_sum_smul {ι : Type*} (s : Finset ι) (r : ι → ℂ)
    {ξ : ι → CovectorField S.carrier} (hξ : ∀ k, IsClosedField (ξ k)) {γ : ℝ → S.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    pathIntegral (∑ k ∈ s, r k • ξ k) γ = ∑ k ∈ s, r k * pathIntegral (ξ k) γ := by
  obtain ⟨h, hp⟩ := exists_closed_sum s r hξ
  rw [h.pathIntegral_eq_periods hγ, hp]
  exact Finset.sum_congr rfl fun k _ => by rw [(hξ k).pathIntegral_eq_periods hγ]

/-- **Unit periods from spanning families.** -/
theorem exists_unit_periods_of_spanning (C : ℝ → ComplexStructure S) {t : ℝ}
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hL : S.IsCupLagrangian L) {n : ℕ}
    {a : Fin n → singularCohomologyB ℤ S.carrier ℤ 1} (ha : LinearIndependent ℤ a)
    (hsa : Submodule.span ℤ (range a) = L) {γ : Fin n → ℝ → S.carrier}
    (hγ : ∀ i, IsDualLoop S (a i) (γ i)) {ι : Type*} [Fintype ι]
    {θ : ι → ℝ → CovectorField S.carrier} (hθ : ∀ k, IsSmoothFormFamilyAt (θ k) t)
    (hhol : ∀ k, ∀ᶠ τ in 𝓝 t,
      letI := (C τ).chartedSpace
      θ k τ ∈ holomorphicForms S.carrier)
    (hspan :
      letI := (C t).chartedSpace
      ∀ η ∈ holomorphicForms S.carrier, η ∈ Submodule.span ℂ (range fun k => θ k t))
    (hper : ∀ k i, ∀ᶠ τ in 𝓝 t, ContDiffAt ℝ ∞ (fun s => pathIntegral (θ k s) (γ i)) τ) :
    ∃ Ω : Fin n → ℝ → CovectorField S.carrier, (∀ j, IsSmoothFormFamilyAt (Ω j) t) ∧
      (∀ j, ∀ᶠ τ in 𝓝 t,
        letI := (C τ).chartedSpace
        Ω j τ ∈ holomorphicForms S.carrier) ∧
      ∀ i j, ∀ᶠ τ in 𝓝 t, pathIntegral (Ω j τ) (γ i) = if i = j then 1 else 0 := by
  classical
  have hclosed : ∀ᶠ τ in 𝓝 t, ∀ k, IsClosedField (θ k τ) := by
    filter_upwards [eventually_all.2 hhol] with τ hτ k
    let := (C τ).chartedSpace
    have := (C τ).isRiemannSurface
    exact isClosedField_of_mem_holomorphicForms (C τ).hasRegularCharts (C τ).contMDiffOn_chart
      (hτ k)
  -- constant coefficients giving unit periods at the time `t`
  have hex := (finrank_eq_and_exists_periods_eq (C t) hL ha hsa).2
  choose η hη hc hp using fun j => hex fun i => if i = j then 1 else 0
  choose M hM using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan (η j) (hη j))
  let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun τ =>
    Matrix.of fun i j => ∑ k, M j k * pathIntegral (θ k τ) (γ i)
  have hQt : Q t = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.one_apply, ← hp j i, ← (hc j).pathIntegral_eq_periodMap (hγ i), ← hM j,
      pathIntegral_sum_smul _ _ (fun k => hclosed.self_of_nhds k) (hγ i).1]
    rfl
  have hgood : ∀ᶠ τ in 𝓝 t, (∀ k i, ContDiffAt ℝ ∞ (fun s => pathIntegral (θ k s) (γ i)) τ) :=
    eventually_all.2 fun k => eventually_all.2 (hper k)
  have hQs : ∀ᶠ τ in 𝓝 t, ∀ i j, ContDiffAt ℝ ∞ (fun s => Q s i j) τ := by
    filter_upwards [hgood] with τ hτ i j
    exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (hτ k i)
  have hdet : ∀ᶠ τ in 𝓝 t, (Q τ).det ≠ 0 := by
    have hcont : ContinuousAt Q t := continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (hQs.self_of_nhds i j).continuousAt
    exact ((continuous_id.matrix_det).continuousAt.comp hcont).eventually_ne (by simp [hQt])
  let r : Fin n → ι → ℝ → ℂ := fun j k τ => ∑ l, M l k * (Q τ)⁻¹ l j
  refine ⟨fun j τ => ∑ k, r j k τ • θ k τ, fun j => IsSmoothFormFamilyAt.sum_smul _ (fun k => ?_) hθ,
    fun j => ?_, fun i j => ?_⟩
  · filter_upwards [hQs, hdet] with τ hτ hd
    exact ContDiffAt.sum fun l _ => contDiffAt_const.mul (contDiffAt_matrix_inv_apply hτ hd l j)
  · filter_upwards [eventually_all.2 hhol] with τ hτ
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hτ k)
  · filter_upwards [hclosed, hdet] with τ hτ hd
    rw [pathIntegral_sum_smul _ _ hτ (hγ i).1, ← Matrix.one_apply,
      ← Matrix.mul_nonsing_inv (Q τ) (isUnit_iff_ne_zero.2 hd), Matrix.mul_apply]
    simp only [r, Q, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

end FarTopology.ConformalBlocks

end
