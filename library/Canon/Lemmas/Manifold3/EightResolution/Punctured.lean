/-
The complement of the spheres in the resolution, and the projection along the flow.
-/
import Canon.Lemmas.Manifold3.EightResolution.Stage
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The resolution outside its spheres

At the last stage the function `ρ = ‖x‖⁴ + ‖y‖⁶ + ‖z‖¹⁰` vanishes exactly on the eight spheres,
because on the free end of every arm one of `x`, `y`, `z` has no factor `a`.  For the same reason
the sublevel `ρ ≤ 1` is compact.  Outside the spheres every flow line meets the level `ρ = 1`
once; `Manifold3.EightResolution.Stage.project` moves a point there along its flow line, and
`Manifold3.EightResolution.Stage.retract` moves the points with `ρ ≥ 1` there and fixes the
others.

## Main results

* `Manifold3.EightResolution.Stage.rho_pos_iff`, `Stage.isCompact_sublevel`,
  `Stage.contMDiffAt_project`, `Stage.retract_mem`, `Stage.isConnected_punctured`,
  `Stage.isConnected_level`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- On the free end of every full arm some coordinate has no factor `a`, a positive power of
`b`, and a unit bounded below near the axis. -/
theorem exists_axis_coordinate (i : Fin 3) :
    ∃ j, fstExp i (bound i) j = 0 ∧ 0 < sndExp i (bound i) j ∧
      ∀ τ : ℂ, ‖τ‖ ≤ 1 / 2 → (1 / 2 : ℝ) ^ 16 ≤ ‖unit i j τ‖ := by
  have key : ∀ (τ : ℂ) (k : ℕ) (z : ℂ), k ≤ 16 → ‖τ‖ ≤ 1 / 2 → 1 ≤ ‖z‖ + ‖τ‖ →
      (1 / 2 : ℝ) ^ 16 ≤ ‖z ^ k‖ := by
    intro τ k z hk hτ hz
    rw [norm_pow]
    calc (1 / 2 : ℝ) ^ 16 ≤ (1 / 2) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ ≤ ‖z‖ ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
  fin_cases i
  · refine ⟨2, rfl, by decide, fun τ hτ => key τ _ _ (by decide) hτ ?_⟩
    have := norm_sub_le τ (τ - 1)
    simp only [sub_sub_cancel, norm_one] at this
    linarith
  · refine ⟨0, rfl, by decide, fun τ hτ => key τ _ _ (by decide) hτ ?_⟩
    have := norm_sub_le (τ + 1) τ
    simp only [add_sub_cancel_left, norm_one] at this
    linarith
  · refine ⟨1, rfl, by decide, fun τ hτ => key τ _ _ (by decide) hτ ?_⟩
    have := norm_add_le (1 - τ) τ
    simp only [sub_add_cancel, norm_one] at this
    linarith

namespace Stage

variable (S : Stage)

/-- A point of the central free piece. -/
def freePoint (p : ℂ × ℂ) : S.carrier := S.sphere none (Ruled.inr p)

/-- On the central free piece `ρ` is positive. -/
theorem rho_freePoint_pos {p : ℂ × ℂ} (hp : p ∈ centralFree) : 0 < S.rho (S.freePoint p) := by
  have h : 0 < ‖S.val (S.freePoint p) 0‖ := by
    rw [norm_pos_iff, freePoint, S.val_free]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.1) (pow_ne_zero _ hp.2.1))
      (pow_ne_zero _ (sub_ne_zero.2 hp.2.2))
  unfold rho
  positivity

/-- On the spheres `ρ` vanishes. -/
theorem rho_core {n : Node} (hn : IsNode S.m n) {x : S.carrier} (hx : x ∈ S.core n) :
    S.rho x = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  simp [rho, S.val_sphere n hn y hy]

/-- A positive value of one coordinate makes `ρ` positive. -/
theorem rho_pos_of_val_ne_zero {x : S.carrier} {j : Fin 3} (h : S.val x j ≠ 0) : 0 < S.rho x := by
  have h' : 0 < ‖S.val x j‖ := norm_pos_iff.2 h
  unfold rho
  fin_cases j <;> simp only at h' <;> positivity

/-- The coordinate `ρ` is smooth. -/
theorem contMDiff_rho : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ S.rho := by
  have h : ∀ (j : Fin 3) (k : ℕ), ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞
      (fun x => (‖S.val x j‖ ^ 2) ^ k) := fun j k =>
    (contDiff_norm_sq ℝ |>.pow k).contMDiff.comp (S.contMDiff_val j)
  refine ((((h 0 2).add (h 1 3)).add (h 2 5))).congr fun x => ?_
  simp only [rho, Pi.add_apply, ← pow_mul]

/-- The time after which a point reaches the level `ρ = 1`. -/
def levelTime (x : S.carrier) : ℝ := -Real.log (S.rho x) / 60

/-- Moving a point along the flow to the level `ρ = 1`. -/
def project (x : S.carrier) : S.carrier := S.flow (S.levelTime x) x

/-- The projection lands in the level. -/
theorem rho_project {x : S.carrier} (h : 0 < S.rho x) : S.rho (S.project x) = 1 := by
  rw [project, rho_flow, levelTime, mul_div_cancel₀ _ (by norm_num : (60 : ℝ) ≠ 0), Real.exp_neg,
    Real.exp_log h, inv_mul_cancel₀ h.ne']

/-- The projection fixes the level. -/
theorem project_of_rho_eq_one {x : S.carrier} (h : S.rho x = 1) : S.project x = x := by
  simp [project, levelTime, h, S.flow_zero]

/-- The projection is invariant under the flow. -/
theorem project_flow (u : ℝ) {x : S.carrier} (h : 0 < S.rho x) :
    S.project (S.flow u x) = S.project x := by
  rw [project, project, ← S.flow_add, levelTime, levelTime, rho_flow,
    Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp]
  congr 1
  ring

/-- The projection is smooth where `ρ` is positive. -/
theorem contMDiffAt_project {x : S.carrier} (h : 0 < S.rho x) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ S.project x := by
  have h1 : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ S.levelTime x := by
    have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => -Real.log r / 60) (S.rho x) :=
      ((Real.contDiffAt_log.2 h.ne').neg).div_const 60
    exact h2.contMDiffAt.comp x (S.contMDiff_rho x)
  exact ContMDiffAt.comp (g := fun p : ℝ × S.carrier => S.flow p.1 p.2) x (S.contMDiff_flow _)
    (h1.prodMk contMDiffAt_id)

/-- The retraction to the sublevel `ρ ≤ 1`. -/
def retract (x : S.carrier) : S.carrier := S.flow (-Real.log (max (S.rho x) 1) / 60) x

/-- The retraction is continuous. -/
theorem continuous_retract : Continuous S.retract := by
  refine S.continuous_flow.comp (Continuous.prodMk ?_ continuous_id)
  exact ((Continuous.log (S.continuous_rho.max continuous_const)
    fun x => (zero_lt_one.trans_le (le_max_right _ _)).ne').neg).div_const 60

/-- The retraction fixes the sublevel. -/
theorem retract_of_le {x : S.carrier} (h : S.rho x ≤ 1) : S.retract x = x := by
  simp [retract, max_eq_right h, S.flow_zero]

/-- The retraction lands in the sublevel. -/
theorem retract_mem (x : S.carrier) : S.rho (S.retract x) ≤ 1 := by
  rcases le_total (S.rho x) 1 with h | h
  · rwa [S.retract_of_le h]
  · have e : S.retract x = S.project x := by
      rw [retract, project, levelTime, max_eq_left h]
    rw [e, S.rho_project (one_pos.trans_le h)]

/-- Near the axis of an arm, off both axes, lie points of the central free piece. -/
theorem exists_arm_eq_freePoint (i : Fin 3) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hτ : ‖transverse (S.m i) (a, b)‖ < 1 / 2) :
    ∃ p ∈ centralFree, S.arm i (a, b) = S.freePoint p := by
  refine ⟨_, ?_, S.arm_eq i a b ha hb⟩
  have hτ0 : transverse (S.m i) (a, b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  have hβ : a ^ (-(S.m i : ℤ)) * b ^ (1 - (S.m i : ℤ)) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ ha) (zpow_ne_zero _ hb)
  generalize transverse (S.m i) (a, b) = τ at hτ0 hτ
  generalize a ^ (-(S.m i : ℤ)) * b ^ (1 - (S.m i : ℤ)) = β at hβ
  have hne : τ ≠ 1 ∧ τ + 1 ≠ 0 := by
    constructor
    · rintro rfl
      simp at hτ
      norm_num at hτ
    · intro h
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at hτ
      norm_num at hτ
  fin_cases i
  · exact ⟨hβ, hτ0, hne.1⟩
  · exact ⟨hβ, hne.2, fun h => hτ0 (by simpa [basePoint] using h)⟩
  · refine ⟨mul_ne_zero hβ (pow_ne_zero 2 hτ0), inv_ne_zero hτ0, fun h => hne.1 ?_⟩
    simpa [basePoint, blowup] using h

variable {S}

/-- On the axis of a full arm `ρ` is positive away from `b = 0`. -/
theorem rho_axis_pos (hS : S.m = bound) (i : Fin 3) {b : ℂ} (hb : b ≠ 0) :
    0 < S.rho (S.arm i (0, b)) := by
  obtain ⟨j, h0, -, hu⟩ := exists_axis_coordinate i
  refine S.rho_pos_of_val_ne_zero (j := j) ?_
  rw [S.val_arm, hS, h0, pow_zero, one_mul]
  refine mul_ne_zero (pow_ne_zero _ hb) fun h => ?_
  have h2 := hu (transverse (bound i) (0, b)) (by simp [transverse])
  rw [h, norm_zero] at h2
  exact absurd h2 (not_le.2 (by positivity))

/-- Outside the spheres are the central free piece and the axes of the arms. -/
theorem rho_pos_iff (hS : S.m = bound) {x : S.carrier} :
    0 < S.rho x ↔ (∃ p ∈ centralFree, x = S.freePoint p) ∨ ∃ i, ∃ b ≠ 0, x = S.arm i (0, b) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases S.cover x with ⟨n, hn, hx⟩ | h' | h'
    · exact absurd (S.rho_core hn hx) h.ne'
    · exact Or.inl h'
    · exact Or.inr h'
  · rintro (⟨p, hp, rfl⟩ | ⟨i, b, hb, rfl⟩)
    · exact S.rho_freePoint_pos hp
    · exact rho_axis_pos hS i hb

/-- Near the axis of a full arm `ρ` is positive away from `b = 0`. -/
theorem rho_arm_pos (hS : S.m = bound) (i : Fin 3) {a b : ℂ} (hb : b ≠ 0)
    (hτ : ‖transverse (S.m i) (a, b)‖ < 1 / 2) : 0 < S.rho (S.arm i (a, b)) := by
  by_cases ha : a = 0
  · rw [ha]
    exact rho_axis_pos hS i hb
  · obtain ⟨p, hp, e⟩ := S.exists_arm_eq_freePoint i ha hb hτ
    rw [e]
    exact S.rho_freePoint_pos hp

/-- The sublevel `ρ ≤ 1` is compact. -/
theorem isCompact_sublevel (hS : S.m = bound) : IsCompact {x | S.rho x ≤ 1} := by
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact
  set C : ℝ := 2 ^ 16
  have hbox : IsCompact (⋃ i, (fun p : ℂ × ℂ => S.arm i p) ''
      (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 C)) :=
    isCompact_iUnion fun i => ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_closedBall (0 : ℂ) C)).image
        ((S.isOpenEmbedding_arm i).continuous.comp Plane.continuous_mk)
  refine (hK.union hbox).of_isClosed_subset (isClosed_le S.continuous_rho continuous_const) ?_
  intro x hx
  rcases hcov x hx with h | ⟨i, p, hτ, hb, rfl⟩
  · exact Or.inl h
  refine Or.inr (mem_iUnion.2 ⟨i, p, ⟨?_, ?_⟩, rfl⟩)
  · rw [mem_closedBall_zero_iff]
    by_contra h
    have h1 : 1 < ‖p.1‖ ^ (S.m i + 1) := one_lt_pow₀ (not_le.1 h) (by omega)
    have h2 : 1 ≤ ‖p.2‖ ^ S.m i := one_le_pow₀ hb
    rw [transverse, norm_mul, norm_pow, norm_pow] at hτ
    nlinarith
  · rw [mem_closedBall_zero_iff]
    obtain ⟨j, h0, h1, hu⟩ := exists_axis_coordinate i
    have hv : ‖S.val (S.arm i p) j‖ ≤ 1 := by
      by_contra h
      have h' : ∀ k, k ≠ 0 → 1 < ‖S.val (S.arm i p) j‖ ^ k := fun k hk =>
        one_lt_pow₀ (not_le.1 h) hk
      have h4 := pow_nonneg (norm_nonneg (S.val (S.arm i p) 0)) 4
      have h6 := pow_nonneg (norm_nonneg (S.val (S.arm i p) 1)) 6
      have h10 := pow_nonneg (norm_nonneg (S.val (S.arm i p) 2)) 10
      have hx' : S.rho (S.arm i p) ≤ 1 := hx
      unfold rho at hx'
      fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at h'
      · linarith [h' 4 (by norm_num)]
      · linarith [h' 6 (by norm_num)]
      · linarith [h' 10 (by norm_num)]
    rw [S.val_arm, hS, h0, pow_zero, one_mul, norm_mul, norm_pow] at hv
    rw [hS] at hτ
    have h3 : ‖p.2‖ * (1 / 2) ^ 16 ≤
        ‖p.2‖ ^ sndExp i (bound i) j * ‖unit i j (transverse (bound i) p)‖ :=
      mul_le_mul (le_self_pow₀ hb (by omega)) (hu _ (hτ.trans (by norm_num))) (by positivity)
        (by positivity)
    simp only [C]
    nlinarith

/-- The complement of finitely many points of the complex line is connected. -/
theorem isConnected_compl_of_countable {s : Set ℂ} (hs : s.Countable) : IsConnected sᶜ :=
  hs.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)

/-- The central free set of `ℂ²` is connected. -/
theorem isConnected_centralFree : IsConnected centralFree := by
  have h : centralFree = ({0}ᶜ : Set ℂ) ×ˢ ({0, 1}ᶜ : Set ℂ) := by
    ext p
    simp [centralFree, not_or]
  rw [h]
  exact (isConnected_compl_of_countable (countable_singleton 0)).prod
    (isConnected_compl_of_countable (Set.toFinite _).countable)

/-- The complement of the spheres is connected. -/
theorem isConnected_punctured (hS : S.m = bound) : IsConnected {x | 0 < S.rho x} := by
  have hfree : IsConnected (S.freePoint '' centralFree) :=
    isConnected_centralFree.image _ ((S.isOpenEmbedding_sphere none).continuous.comp
      Ruled.isOpenEmbedding_inr.continuous).continuousOn
  refine hfree.subset_closure ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact S.rho_freePoint_pos hp
  · intro x hx
    rcases (rho_pos_iff hS).1 hx with ⟨p, hp, rfl⟩ | ⟨i, b, hb, rfl⟩
    · exact subset_closure ⟨p, hp, rfl⟩
    -- an axis point is a limit of free points
    have hc : Continuous fun a : ℂ => S.arm i (a, b) :=
      ((S.isOpenEmbedding_arm i).continuous.comp Plane.continuous_mk).comp (by fun_prop)
    refine map_mem_closure (f := fun a : ℂ => S.arm i (a, b)) hc
      (s := {a : ℂ | a ≠ 0} ∩ {a : ℂ | ‖transverse (S.m i) (a, b)‖ < 1 / 2}) ?_ ?_
    · have h1 : (0 : ℂ) ∈ closure {a : ℂ | a ≠ 0} :=
        (dense_compl_singleton (0 : ℂ)).closure_eq ▸ mem_univ 0
      have h2 : IsOpen {a : ℂ | ‖transverse (S.m i) (a, b)‖ < 1 / 2} := by
        refine isOpen_lt ?_ continuous_const
        unfold transverse
        fun_prop
      rw [inter_comm]
      exact h2.inter_closure ⟨by simp [transverse], h1⟩
    · rintro a ⟨ha, hτ⟩
      obtain ⟨p, hp, e⟩ := S.exists_arm_eq_freePoint i ha hb hτ
      exact ⟨p, hp, e.symm⟩

/-- The level `ρ = 1` is connected. -/
theorem isConnected_level (hS : S.m = bound) : IsConnected {x | S.rho x = 1} := by
  have e : {x | S.rho x = 1} = S.project '' {x | 0 < S.rho x} := by
    ext x
    refine ⟨fun h => ⟨x, ?_, S.project_of_rho_eq_one h⟩, ?_⟩
    · rw [mem_ofPred_eq] at h ⊢
      rw [h]
      exact one_pos
    · rintro ⟨y, hy, rfl⟩
      exact S.rho_project hy
  rw [e]
  exact (isConnected_punctured hS).image _ fun x hx =>
    (S.contMDiffAt_project hx).continuousAt.continuousWithinAt

end Stage

end EightResolution

end Manifold3
