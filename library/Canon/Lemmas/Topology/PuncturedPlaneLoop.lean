/-
Loops in the punctured complex plane: the standard circle is not null-homotopic.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Order.ProjIcc

/-!
# The circle is not null-homotopic in the punctured plane

The main result is `Complex.not_exists_circle_contraction`: there is no continuous family of
periodic loops in `ℂ \ {0}` that starts at the loop `t ↦ r * exp (2 π i t)` and ends at a constant
loop. The proof lifts the family through the covering map `Complex.exp`.
-/

open scoped Real

namespace Complex

/-- A continuous function on a preconnected space all of whose values are integer multiples of
`2 π i` is constant. -/
theorem eq_of_continuous_of_forall_exists_int_mul {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {g : X → ℂ} (hg : Continuous g)
    (hint : ∀ t, ∃ n : ℤ, g t = n * (2 * π * Complex.I)) (a b : X) : g a = g b := by
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hd : IsDiscrete (Set.range ((↑) : ℤ → ℂ)) :=
    Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range
  have hc : Continuous fun t => g t / (2 * π * Complex.I) := hg.div_const _
  have hm : Set.MapsTo (fun t => g t / (2 * π * Complex.I)) Set.univ
      (Set.range ((↑) : ℤ → ℂ)) := by
    intro t _
    obtain ⟨n, hn⟩ := hint t
    exact ⟨n, by simp [hn, h2pi]⟩
  have h' : g a / (2 * π * Complex.I) = g b / (2 * π * Complex.I) :=
    isPreconnected_univ.constant_of_mapsTo hd hc.continuousOn hm (Set.mem_univ a) (Set.mem_univ b)
  field_simp at h'
  exact h'

/-- There is no family of loops `t ↦ H (s, t)` of period one in the punctured plane, continuous in
`(s, t)`, which is the circle `t ↦ r * exp (2 π i t)` at `s = 0` and a constant loop at `s = 1`. -/
theorem not_exists_circle_contraction (r : ℂ) (H : ℝ × ℝ → ℂ) (hH : Continuous H)
    (hne : ∀ p, H p ≠ 0) (hper : ∀ s t, H (s, t + 1) = H (s, t))
    (hstart : ∀ t : ℝ, H (0, t) = r * Complex.exp (2 * π * Complex.I * t))
    (hend : ∀ t : ℝ, H (1, t) = H (1, 0)) : False := by
  -- lift `H` through `exp`
  have hbase : Complex.exp (Complex.log (H (0, 0))) = (⟨H, hH⟩ : C(ℝ × ℝ, ℂ)) (0, 0) :=
    Complex.exp_log (hne _)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨H, hH⟩ : C(ℝ × ℝ, ℂ))
      (a₀ := ((0 : ℝ), (0 : ℝ))) (e₀ := Complex.log (H (0, 0))) hbase
      (fun a => by simpa using hne a)
  have hF' : ∀ p, Complex.exp (F p) = H p := fun p => congrFun hF p
  -- the increment of the lift along each loop is an integer multiple of `2 π i`, hence constant
  have hD : Continuous fun s : ℝ => F (s, 1) - F (s, 0) := by fun_prop
  have hDint : ∀ s : ℝ, ∃ n : ℤ, F (s, 1) - F (s, 0) = n * (2 * π * Complex.I) := by
    intro s
    have : Complex.exp (F (s, 1)) = Complex.exp (F (s, 0)) := by
      rw [hF', hF']
      simpa using hper s 0
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp this
    exact ⟨n, by rw [hn]; exact add_sub_cancel_left _ _⟩
  have hD01 := eq_of_continuous_of_forall_exists_int_mul hD hDint 0 1
  -- at `s = 1` the loop is constant, so the increment vanishes
  have hE : Continuous fun t : ℝ => F (1, t) - F (1, 0) := by fun_prop
  have hEint : ∀ t : ℝ, ∃ n : ℤ, F (1, t) - F (1, 0) = n * (2 * π * Complex.I) := by
    intro t
    have : Complex.exp (F (1, t)) = Complex.exp (F (1, 0)) := by
      rw [hF', hF', hend]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp this
    exact ⟨n, by rw [hn]; exact add_sub_cancel_left _ _⟩
  have hE1 := eq_of_continuous_of_forall_exists_int_mul hE hEint 1 0
  simp only [sub_self] at hE1
  -- at `s = 0` the loop is the circle, so the increment is `2 π i`
  have hG : Continuous fun t : ℝ => F (0, t) - 2 * π * Complex.I * t - F (0, 0) := by
    fun_prop
  have hGint : ∀ t : ℝ, ∃ n : ℤ,
      F (0, t) - 2 * π * Complex.I * t - F (0, 0) = n * (2 * π * Complex.I) := by
    intro t
    have h1 : Complex.exp (F (0, t) - 2 * π * Complex.I * t) = Complex.exp (F (0, 0)) := by
      rw [Complex.exp_sub, hF', hF', hstart t, hstart 0]
      have hexp : Complex.exp (2 * π * Complex.I * t) ≠ 0 := Complex.exp_ne_zero _
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      field_simp
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
    exact ⟨n, by rw [hn]; exact add_sub_cancel_left _ _⟩
  have hG1 := eq_of_continuous_of_forall_exists_int_mul hG hGint 1 0
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, sub_zero, sub_self]
    at hG1
  -- contradiction
  have : (2 * π * Complex.I : ℂ) = 0 := by
    have h3 : F (0, 1) - F (0, 0) = 2 * π * Complex.I := by linear_combination hG1
    rw [← h3, hD01, hE1]
  exact Complex.two_pi_I_ne_zero this

/-- The same for families parametrised by `s ∈ [0, 1]` only: `H` need only be continuous and
non-vanishing on the strip `[0, 1] × ℝ`. -/
theorem not_exists_circle_contraction_of_continuousOn (r : ℂ) (H : ℝ × ℝ → ℂ)
    (hH : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t, H (s, t) ≠ 0)
    (hper : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t, H (s, t + 1) = H (s, t))
    (hstart : ∀ t : ℝ, H (0, t) = r * Complex.exp (2 * π * Complex.I * t))
    (hend : ∀ t : ℝ, H (1, t) = H (1, 0)) : False := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let c : ℝ → ℝ := fun s => (Set.projIcc (0 : ℝ) 1 h01 s : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcmem : ∀ s, c s ∈ Set.Icc (0 : ℝ) 1 := fun s => (Set.projIcc (0 : ℝ) 1 h01 s).2
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 1 := by simp [c]
  refine not_exists_circle_contraction r (fun p => H (c p.1, p.2)) ?_ ?_ ?_ ?_ ?_
  · refine hH.comp_continuous (by fun_prop) fun p => ?_
    exact ⟨hcmem p.1, Set.mem_univ _⟩
  · exact fun p => hne _ (hcmem p.1) _
  · exact fun s t => hper _ (hcmem s) t
  · intro t
    simp only [hc0]
    exact hstart t
  · intro t
    simp only [hc1]
    exact hend t

end Complex
