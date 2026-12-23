import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Integral curves of bounded Lipschitz fields

A bounded Lipschitz vector field on a Banach space has an integral curve through every point that
lives for all times. It is unique, smooth for a smooth field, and periodic as soon as it returns.
-/

open Set Metric
open scoped NNReal ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E} {K L : ℝ≥0}
  {γ δ : ℝ → E}

/-- Two integral curves of a Lipschitz field that agree at one time agree. -/
theorem integralCurve_unique (hV : LipschitzWith K V) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hδ : ∀ t, HasDerivAt δ (V (δ t)) t) {t₀ : ℝ} (h : γ t₀ = δ t₀) : γ = δ :=
  ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (fun _ => hV.lipschitzOnWith)
    (fun t => ⟨hγ t, mem_univ _⟩) (fun t => ⟨hδ t, mem_univ _⟩) h

/-- A bounded Lipschitz field has an integral curve through each point for all times. -/
theorem exists_integralCurve [CompleteSpace E] (hV : LipschitzWith K V) (hL : ∀ x, ‖V x‖ ≤ L)
    (x : E) : ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  have hex : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Ioo (-(n : ℝ) - 1) (n + 1), HasDerivAt α (V (α t)) t := fun n => by
    have h0 : (0 : ℝ) ∈ Icc (-(n : ℝ) - 1) (n + 1) := ⟨by linarith, by linarith⟩
    have hpl : IsPicardLindelof (fun _ => V) (⟨0, h0⟩ : Icc (-(n : ℝ) - 1) (n + 1)) x
        (L * (n + 1)) 0 L K :=
      { lipschitzOnWith := fun _ _ => hV.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ y _ => hL y
        mul_max_le := by
          simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
            NNReal.coe_zero, sub_zero, zero_sub, neg_sub]
          gcongr
          exact max_le le_rfl (by linarith) }
    obtain ⟨α, h1, h2⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h1, fun t ht =>
      (h2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α hα0 hα using hex
  have heq : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Ioo (-(m : ℝ) - 1) (m + 1)) := fun m n hmn => by
    have hsub : Ioo (-(m : ℝ) - 1) (m + 1) ⊆ Ioo (-(n : ℝ) - 1) (n + 1) :=
      Ioo_subset_Ioo (by simpa using hmn) (by simpa using hmn)
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ)
      (fun _ _ => hV.lipschitzOnWith) (t₀ := 0) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨hα m t ht, mem_univ _⟩) (fun t ht => ⟨hα n t (hsub ht), mem_univ _⟩)
      (by rw [hα0, hα0])
  let idx : ℝ → ℕ := fun t => ⌈|t|⌉₊
  refine ⟨fun t => α (idx t) t, hα0 _, fun t => ?_⟩
  have hmem : ∀ {s : ℝ} {n : ℕ}, |s| ≤ n → s ∈ Ioo (-(n : ℝ) - 1) (n + 1) := fun {s n} h => by
    constructor <;> linarith [neg_abs_le s, le_abs_self s]
  refine HasDerivAt.congr_of_eventuallyEq
    (hα (idx t) t (hmem (Nat.le_ceil _))) ?_
  filter_upwards [Ioo_mem_nhds (hmem (Nat.le_ceil |t|)).1 (hmem (Nat.le_ceil |t|)).2] with s hs
  rcases le_total (idx s) (idx t) with h | h
  · exact heq _ _ h (hmem (Nat.le_ceil _))
  · exact (heq _ _ h hs).symm

/-- Integral curves of a smooth field are smooth. -/
theorem contDiff_integralCurve (hV : ContDiff ℝ ∞ V) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) :
    ContDiff ℝ ∞ γ := by
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hγ t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (hγ t).deriv]
    exact (contDiff_infty.1 hV n).comp ih

/-- An integral curve that takes a value twice is periodic. -/
theorem periodic_integralCurve (hV : LipschitzWith K V) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    {a b : ℝ} (h : γ a = γ b) : Function.Periodic γ (b - a) :=
  congrFun (integralCurve_unique hV (δ := γ) (fun t => (hγ _).comp_add_const t (b - a)) hγ
    (t₀ := a) (by rw [add_sub_cancel, h]))

end Canon
