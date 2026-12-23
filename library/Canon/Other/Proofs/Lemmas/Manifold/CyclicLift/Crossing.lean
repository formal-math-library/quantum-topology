import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A crossing makes the degree on loops surjective

A path crossing a fibre of a map to the circle once, closed up in the connected complement of the
fibre, is a loop of degree one. A regular point of a fibre has such a crossing.

## Main results

* `Canon.surjective_circleDegreeHom_of_crossing`
* `Canon.exists_crossing_of_mfderiv_ne_zero`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval

namespace Canon

variable {N : Type*} [TopologicalSpace N]

/-- Every path has some turn. -/
theorem exists_hasTurn (f : C(N, Circle)) {a b : N} (γ : Path a b) : ∃ r, HasTurn f γ r := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (f a)
  obtain ⟨L, hL, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (f.comp γ.toContinuousMap) s (by simp [hs])
  exact ⟨(L 1 - L 0) / (2 * Real.pi), L 0, L 1, ⟨L, rfl, rfl⟩, congrFun hL, by field_simp⟩

/-- If the fibre over one has connected complement and is crossed once by a path, the degree on
loops is onto the integers. -/
theorem surjective_circleDegreeHom_of_crossing [LocallyPathConnectedSpace N] [PathConnectedSpace N]
    (g : C(N, Circle)) (hns : IsConnected {x | g x ≠ 1}) {a b : N} (γ : Path a b) (M : C(I, ℝ))
    (hM : ∀ s, Circle.exp (M s) = g (γ s)) (h0 : M 0 ∈ Ioo (-(2 * Real.pi)) 0)
    (h1 : M 1 ∈ Ioo 0 (2 * Real.pi)) (x₀ : N) :
    Function.Surjective (circleDegreeHom g x₀) := by
  have hne : ∀ t : ℝ, |t| < 2 * Real.pi → t ≠ 0 → Circle.exp t ≠ 1 := fun t ht ht0 h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
    have hk0 : k = 0 := by
      have ha := abs_lt.1 ht
      have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      norm_cast at h1 h2
      omega
    exact ht0 (by simpa [hk0] using hk)
  have hb : g b ≠ 1 := by
    rw [← γ.target, ← hM]
    exact hne _ (abs_lt.2 ⟨by linarith [h1.1, h1.2, Real.pi_pos], h1.2⟩) h1.1.ne'
  have ha : g a ≠ 1 := by
    rw [← γ.source, ← hM]
    exact hne _ (abs_lt.2 ⟨h0.1, by linarith [h0.1, h0.2, Real.pi_pos]⟩) h0.2.ne
  obtain ⟨P, hP⟩ : JoinedIn {x | g x ≠ 1} b a :=
    ((isOpen_ne.preimage g.continuous).isConnected_iff_isPathConnected.1 hns).joinedIn _ hb _ ha
  obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (g.comp P.toContinuousMap) (M 1) (by simp [hM])
  have hL' : ∀ s, Circle.exp (L s) = g (P s) := congrFun hL
  have havoid : ∀ s, L s ≠ 0 ∧ L s ≠ 2 * Real.pi := fun s =>
    ⟨fun h => hP s (by rw [← hL', h, Circle.exp_zero]),
      fun h => hP s (by rw [← hL', h, Circle.exp_two_pi])⟩
  have hlo : 0 < L 1 := not_le.1 fun h => by
    obtain ⟨s, hs⟩ := intermediate_value_univ 1 0 L.continuous
      (show (0 : ℝ) ∈ Icc (L 1) (L 0) from ⟨h, hL0 ▸ h1.1.le⟩)
    exact (havoid s).1 hs
  have hup : L 1 < 2 * Real.pi := not_le.1 fun h => by
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 L.continuous
      (show 2 * Real.pi ∈ Icc (L 0) (L 1) from ⟨hL0 ▸ h1.2.le, h⟩)
    exact (havoid s).2 hs
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (L 1) = Circle.exp (M 0) by rw [hL', hM, P.target, γ.source])
  have hk1 : k = 1 := by
    have h1 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos, h0.1]
    have h2 : (0 : ℝ) < k := by nlinarith [Real.pi_pos, h0.2]
    norm_cast at h1 h2
    omega
  have hd : HasTurn g (P.trans γ) ((L 1 - L 0) / (2 * Real.pi) + (M 1 - M 0) / (2 * Real.pi)) :=
    HasTurn.trans ⟨L 0, L 1, ⟨L, rfl, rfl⟩, hL', by field_simp⟩
      ⟨M 0, M 1, ⟨M, rfl, rfl⟩, hM, by field_simp⟩
  let q := PathConnectedSpace.somePath x₀ b
  obtain ⟨d, hq⟩ := exists_hasTurn g q
  have hloop := hq.trans (hd.trans hq.symm)
  rw [show d + ((L 1 - L 0) / (2 * Real.pi) + (M 1 - M 0) / (2 * Real.pi) + -d) = ((1 : ℤ) : ℝ) by
    rw [hk, hk1, hL0]; field_simp; push_cast; ring] at hloop
  refine fun n => ⟨FundamentalGroup.fromPath (.mk (q.trans ((P.trans γ).trans q.symm))) ^ n.toAdd,
    ?_⟩
  rw [map_zpow, hloop.circleDegreeHom_eq, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- A regular point of the fibre over one has a crossing. -/
theorem exists_crossing_of_mfderiv_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LocallyPathConnectedSpace N] [ChartedSpace E N] (g : C(N, Circle)) {x : N} (hx : g x = 1)
    (hr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => (g y : ℂ).im) x ≠ 0) :
    ∃ (a b : N) (γ : Path a b) (M : C(I, ℝ)), (∀ s, Circle.exp (M s) = g (γ s)) ∧
      M 0 ∈ Ioo (-(2 * Real.pi)) 0 ∧ M 1 ∈ Ioo 0 (2 * Real.pi) := by
  set V := {y | 0 < (g y : ℂ).re}
  have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  set W := pathComponentIn V x
  have hxV : x ∈ V := by simp [V, hx]
  have hW : W ∈ 𝓝 x := pathComponentIn_mem_nhds (hV.mem_nhds hxV)
  obtain ⟨a, haW, ha⟩ : ∃ y ∈ W, (g y : ℂ).im < 0 := by
    by_contra! h
    exact hr (IsLocalMin.mfderiv_eq_zero (by
      filter_upwards [hW] with y hy
      simpa [hx] using h y hy))
  obtain ⟨b, hbW, hb⟩ : ∃ y ∈ W, 0 < (g y : ℂ).im := by
    by_contra! h
    refine hr ?_
    have hmin : IsLocalMin (fun y => -(g y : ℂ).im) x := by
      filter_upwards [hW] with y hy
      simpa [hx] using h y hy
    have := hmin.mfderiv_eq_zero (E := E)
    rw [show (fun y => -(g y : ℂ).im) = -fun y => (g y : ℂ).im from rfl, mfderiv_neg] at this
    exact neg_eq_zero.1 this
  obtain ⟨γ, hγ⟩ : JoinedIn V a b := (haW : JoinedIn V x a).symm.trans hbW
  refine ⟨a, b, γ, ⟨fun s => (g (γ s) : ℂ).arg, continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg (.inl (hγ s))).comp
      (f := fun s => (g (γ s) : ℂ)) (by fun_prop)⟩, fun s => Circle.exp_arg _, ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, γ.source]
    exact ⟨by linarith [Complex.neg_pi_lt_arg (g a : ℂ), Real.pi_pos],
      Complex.arg_neg_iff.2 ha⟩
  · simp only [ContinuousMap.coe_mk, γ.target]
    refine ⟨?_, by linarith [Complex.arg_le_pi (g b : ℂ), Real.pi_pos]⟩
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hb.le) fun h =>
      hb.ne' (Complex.arg_eq_zero_iff.1 h.symm).2

end Canon

end
