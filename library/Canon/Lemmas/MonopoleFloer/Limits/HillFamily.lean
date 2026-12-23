/-
Perturbations with hills are uniformly tame.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.Lemmas.MonopoleFloer.Limits.HillTame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum

/-!
# Perturbations with hills

Perturbations that tend to a tame one, with hills whose radii tend to zero, are tame all at once in
order one.

## Main results

* `MonopoleFloer.TendsToPerturbation.exists_fieldNorm_radialTerm_le`: the hills are small.
* `MonopoleFloer.TendsToPerturbation.isTameFamily`: they form a tame family.
* `MonopoleFloer.exists_isLinearlyBounded`: a bound for their values.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Manifold Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : Field Y → Field Y}

section Hill

variable {Q : TameFamily he u E} {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
  (h : TendsToPerturbation Q k q ε δ q')
include h

/-- A subsequence of the perturbations. -/
theorem TendsToPerturbation.comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendsToPerturbation Q k q (fun n => ε (φ n)) (fun n => δ (φ n)) fun n => q' (φ n) :=
  ⟨h.contDiff, h.eq_zero, h.tendsto_parameter.comp hφ, fun _ => h.pos _, h.tendsto_radius.comp hφ,
    fun _ => h.eq_add _⟩

/-- The profile of the hills is bounded. -/
theorem TendsToPerturbation.exists_abs_le : ∃ K, ∀ x, 0 ≤ x → |k x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.contDiff.continuous.continuousOn
  refine ⟨K, fun x hx => ?_⟩
  rcases le_total x 1 with h1 | h1
  · exact hK x ⟨hx, h1⟩
  · rw [h.eq_zero x h1, abs_zero]
    exact (norm_nonneg _).trans (hK 0 (by simp))

/-- Hills are as small as their radii. -/
theorem TendsToPerturbation.exists_fieldNorm_radialTerm_le :
    ∃ K, ∀ n x, fieldNorm e 0 (radialTerm e (fun x => k (x / δ n ^ 2)) x) ≤ K * δ n := by
  obtain ⟨K, hK⟩ := h.exists_abs_le
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 le_rfl)
  refine ⟨K, fun n x => ?_⟩
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  have hδ := h.pos n
  rw [fieldNorm_radialTerm]
  rcases le_total N (δ n ^ 2) with h1 | h1
  · exact mul_le_mul (hK _ (by positivity)) ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hδ.le))
      (Real.sqrt_nonneg _) hK0
  · rw [h.eq_zero _ ((one_le_div (by positivity)).2 h1), abs_zero, zero_mul]
    positivity

end Hill

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) [CompleteSpace E]
  (hq : IsTame he u q)
include hu hu0 hq

/-- **Perturbations with hills are uniformly tame.** -/
theorem TendsToPerturbation.isTameFamily {Q : TameFamily he u E} {k : ℝ → ℝ} {ε : ℕ → E}
    {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q') :
    (IsTameFamily he u 1 fun n _ => q' n) ∧ ∀ n, IsTame he u (q' n) := by
  have h1 : q' = fun n => q + Q.map (ε n) + radialTerm e fun x => k (x / δ n ^ 2) :=
    funext h.eq_add
  subst h1
  refine ⟨((isTameFamily_const he hu hu0 hq).add hu hu0
    (Q.isTameFamily hu hu0 h.tendsto_parameter)).add hu hu0 (isTameFamily_radialTerm he
      h.contDiff h.eq_zero h.pos h.tendsto_radius hu hu0), fun n => ?_⟩
  exact isTame_add hu hu0 (isTame_add hu hu0 hq (Q.isTame _)) (isTame_radialTerm hu hu0
    (h.contDiff.comp (contDiff_id.div_const _)) (R := δ n ^ 2) fun x hx =>
      h.eq_zero _ ((one_le_div (pow_pos (h.pos n) 2)).2 hx))

omit hu hu0 in
variable (E) in
/-- **A bound for the values** of the perturbations, which only depends on their limit. -/
theorem exists_isLinearlyBounded : ∃ B, ∀ (Q : TameFamily he u E) (k : ℝ → ℝ) (ε : ℕ → E)
    (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' →
      ∀ᶠ n in atTop, IsLinearlyBounded e B (q' n) := by
  obtain ⟨B, hB⟩ := hq.linear_bound
  refine ⟨B + 1 + 1, fun Q k ε δ q' h => ?_⟩
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  obtain ⟨K, hK⟩ := h.exists_fieldNorm_radialTerm_le
  have h1 : Tendsto (fun n => C * ‖ε n‖) atTop (𝓝 0) := by
    simpa using h.tendsto_parameter.norm.const_mul C
  have h2 : Tendsto (fun n => K * δ n) atTop (𝓝 0) := by simpa using h.tendsto_radius.const_mul K
  filter_upwards [h1.eventually_le_const one_pos, h2.eventually_le_const one_pos] with n hn hn' x hx
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e
  have h3 := isSmoothField_apply hq.smooth hx
  have h4 := isSmoothField_apply (Q.isTame (ε n)).smooth hx
  have h5 : IsSmoothField (radialTerm e (fun x => k (x / δ n ^ 2)) x) :=
    isSmoothField_apply (isSmoothMap_radialTerm he (κ := fun x => k (x / δ n ^ 2))
      (h.contDiff.comp (contDiff_id.div_const _))) hx
  rw [h.eq_add]
  refine (fieldNorm_add_le he 0 ⟨h3.1.add h4.1, h3.2.add h4.2⟩ h5).trans ?_
  refine (add_le_add ((fieldNorm_add_le he 0 h3 h4).trans (add_le_add (hB x hx) (hC (ε n) x hx)))
    (hK n x)).trans ?_
  have h7 := mul_le_mul_of_nonneg_right hn (add_nonneg (Real.sqrt_nonneg N) zero_le_one)
  rw [add_mul, add_mul, one_mul]
  refine add_le_add (add_le_add le_rfl (by linarith)) (hn'.trans ?_)
  exact le_add_of_nonneg_left (Real.sqrt_nonneg N)

end MonopoleFloer
