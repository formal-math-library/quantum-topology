import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Parametrisations of a simple closed curve

Two continuous maps of period one on the line that run once through the same simple closed curve
differ by a map of the line that moves with the period, in one of the two directions.

## Main statements

* `NormalCurves.exists_reparametrisation`: the change of parameter.
-/

open Set Function

namespace NormalCurves

variable {X : Type*} {c c' : ℝ → X}

/-- A map of period one that is injective on the period takes a value once on the circle. -/
theorem coe_eq_coe_of_eq (hp : Periodic c 1) (hi : InjOn c (Ico 0 1)) {s t : ℝ} (h : c s = c t) :
    (s : AddCircle (1 : ℝ)) = t := by
  have e : ∀ s, c (Int.fract s) = c s := fun s => by
    have := hp.sub_int_mul_eq (x := s) ⌊s⌋
    rwa [mul_one] at this
  have hf := hi ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    ((e s).trans (h.trans (e t).symm))
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨⌊s⌋ - ⌊t⌋, by
    rw [zsmul_eq_mul, mul_one, Int.cast_sub]
    linarith [Int.floor_add_fract s, Int.floor_add_fract t]⟩

variable [TopologicalSpace X] [T2Space X]

/-- A curve through the points of a simple closed curve lifts to its parameter. -/
theorem exists_parameter (hc : Continuous c) (hp : Periodic c 1) (hi : InjOn c (Ico 0 1))
    (hc' : Continuous c') (hr : range c' ⊆ range c) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ t, c' t = c (φ t) := by
  let b : AddCircle (1 : ℝ) → X := hp.lift
  have hb : Continuous b := continuous_coinduced_dom.2 hc
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hinj : Injective b := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with | H s =>
    induction y using QuotientAddGroup.induction_on with | H t =>
    exact coe_eq_coe_of_eq hp hi h
  have he := (hb.isClosedEmbedding hinj).isEmbedding
  choose ψ hψ using fun t => show ∃ x, b x = c' t from
    let ⟨s, hs⟩ := hr ⟨t, rfl⟩
    ⟨s, hs⟩
  have hψc : Continuous ψ := he.continuous_iff.2 ((funext hψ : b ∘ ψ = c') ▸ hc')
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (ψ 0)
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨ψ, hψc⟩ 0 s hs
  exact ⟨φ, φ.continuous, fun t => (hψ t).symm.trans (congrArg b (congrFun hφ t).symm)⟩

/-- **Two parametrisations of a simple closed curve differ by a change of the parameter that moves
with the period, in one of the two directions.** -/
theorem exists_reparametrisation (hc : Continuous c) (hp : Periodic c 1) (hi : InjOn c (Ico 0 1))
    (hc' : Continuous c') (hp' : Periodic c' 1) (hi' : InjOn c' (Ico 0 1))
    (hr : range c' = range c) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ t, c' t = c (φ t)) ∧
      ((∀ t, φ (t + 1) = φ t + 1) ∨ ∀ t, φ (t + 1) = φ t - 1) := by
  have step : ∀ {b b' : ℝ → X} (_ : Periodic b 1) (_ : InjOn b (Ico 0 1)) (_ : Periodic b' 1)
      {φ : ℝ → ℝ} (_ : Continuous φ) (_ : ∀ t, b' t = b (φ t)),
      ∃ d : ℤ, ∀ t, φ (t + 1) = φ t + d := by
    intro b b' hb hbi hb' φ hφ h
    have e : ∀ t, ((φ (t + 1) - φ t : ℝ) : AddCircle (1 : ℝ)) = 0 := fun t => by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact coe_eq_coe_of_eq hb hbi (by rw [← h, ← h, hb'])
    obtain ⟨d, hd⟩ := (AddCircle.coe_eq_zero_iff _).1 (e 0)
    refine ⟨d, fun t => ?_⟩
    have := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
      (g := fun t => φ (t + 1) - φ t) (by fun_prop) (fun a a' => (e a).trans (e a').symm) t 0
    simp only [zsmul_eq_mul, mul_one] at hd
    linarith
  obtain ⟨φ, hφ, h⟩ := exists_parameter hc hp hi hc' hr.le
  obtain ⟨φ', hφ', h'⟩ := exists_parameter hc' hp' hi' hc hr.ge
  obtain ⟨d, hd⟩ := step hp hi hp' hφ h
  obtain ⟨d', hd'⟩ := step hp' hi' hp hφ' h'
  have hn : ∀ (n : ℤ) t, φ (t + n) = φ t + n * d := fun n t => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show t + ((n : ℤ) + 1 : ℤ) = t + (n : ℤ) + 1 by push_cast; ring, hd, ih]
      push_cast
      ring
    | pred n ih =>
      have := hd (t + (-(n : ℤ) - 1 : ℤ))
      rw [show t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) by push_cast; ring, ih] at this
      push_cast at this ⊢
      linarith
  have e : ∀ t, ((φ (φ' t) - t : ℝ) : AddCircle (1 : ℝ)) = 0 := fun t => by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact coe_eq_coe_of_eq hp hi (by rw [← h, ← h'])
  have hm := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
    (g := fun t => φ (φ' t) - t) (by fun_prop) (fun a a' => (e a).trans (e a').symm) 1 0
  have hdd : d' * d = 1 := by
    have h1 := hd' 0
    rw [zero_add] at h1
    simp only [h1, hn] at hm
    exact_mod_cast (by linarith : (d' : ℝ) * d = 1)
  refine ⟨φ, hφ, h, (Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm d d').trans hdd)).imp ?_ ?_⟩
  · rintro rfl t
    simpa using hd t
  · rintro rfl t
    simpa [sub_eq_add_neg] using hd t

end NormalCurves
