/-
A smooth closed curve through a cyclic chain of charts.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A smooth closed curve through a cyclic chain of charts

Let `e j`, for `j` an integer, be smooth charts of a manifold `M` onto the whole of a vector
space `V` with smooth inverses, thought of as attached to the intervals `[j / m, (j + 1) / m]` of
the line, and let `J j : ℝ → M` be curves, thought of as germs at the junction parameters
`j / m`: the curve `J j` is smooth near `[(j - 1) / m, (j + 1) / m]` and runs in the domains of
`e (j - 1)` and of `e j` there.  Assume that the charts and the germs are periodic:
`e (j + m) = e j` and `J (j + m) (t + 1) = J j t`.

Then there is a smooth closed curve `c : ℝ → M` of period one which agrees with `J j` near
`j / m` and which on `[j / m, (j + 1) / m]` passes from `J j` to `J (j + 1)` inside the chart
`e j`; so it maps a neighbourhood of that interval into the domain of `e j`, and it agrees with
`J j` on the whole interval if `J (j + 1)` does (`Skein.Homotopy.exists_start_loop`).

For constant germs this is a closed curve made of segments of the charts, stationary near the
junctions.  A germ may also be a given smooth curve, which is then kept.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A smooth closed curve through a cyclic chain of charts.**  Let `e j` be smooth charts onto
the whole of `V` with smooth inverses and `J j` curves in `M`, both periodic (`e (j + m) = e j`,
`J (j + m) (t + 1) = J j t`), such that `J j` is smooth at the parameters `t` with
`j - 1 < m t < j + 1` and runs in the domain of `e j` for `j - 1/4 ≤ m t ≤ j + 1` and in the
domain of `e (j - 1)` for `j - 1 ≤ m t ≤ j + 1/4`.  Then there is a smooth curve `c` of period
one which maps every parameter `t` with `j - 1/4 ≤ m t ≤ j + 5/4` into the domain of `e j`,
agrees with `J j` where `|m t - j| < 1/3`, and agrees with `J j` at the parameters with
`j ≤ m t < j + 1` at which `J (j + 1)` agrees with `J j`. -/
theorem exists_start_loop {m : ℕ} (hm : 0 < m) {e : ℤ → OpenPartialHomeomorph M V}
    (hem : ∀ j, e (j + m) = e j) (het : ∀ j, (e j).target = univ)
    (he : ∀ j, ContMDiffOn I 𝓘(ℝ, V) ∞ (e j) (e j).source)
    (hes : ∀ j, ContMDiff 𝓘(ℝ, V) I ∞ (e j).symm) {J : ℤ → ℝ → M}
    (hJm : ∀ j t, J (j + m) (t + 1) = J j t)
    (hJ : ∀ (j : ℤ) (t : ℝ), (j : ℝ) - 1 < m * t → (m : ℝ) * t < j + 1 →
      ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (J j) t)
    (hJ₁ : ∀ (j : ℤ) (t : ℝ), (j : ℝ) - 1 / 4 ≤ m * t → (m : ℝ) * t ≤ j + 1 →
      J j t ∈ (e j).source)
    (hJ₂ : ∀ (j : ℤ) (t : ℝ), (j : ℝ) ≤ m * t → (m : ℝ) * t ≤ j + 5 / 4 →
      J (j + 1) t ∈ (e j).source) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ (∀ t, c (t + 1) = c t) ∧
      (∀ j : ℤ, ∀ t ∈ Icc (((j : ℝ) - 1 / 4) / m) (((j : ℝ) + 5 / 4) / m), c t ∈ (e j).source) ∧
      (∀ (j : ℤ) (t : ℝ), |(m : ℝ) * t - j| < 1 / 3 → c t = J j t) ∧
      ∀ (j : ℤ) (t : ℝ), (j : ℝ) ≤ m * t → (m : ℝ) * t < j + 1 → J (j + 1) t = J j t →
        c t = J j t := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- the transition function, constant near the ends of the unit interval
  set σ : ℝ → ℝ := fun x => Real.smoothTransition (3 * x - 1) with hσdef
  have hσ0 : ∀ x, x ≤ 1 / 3 → σ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ x, 2 / 3 ≤ x → σ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  -- the passage from one germ to the next in the chart
  set blend : ℤ → ℝ → M := fun j t =>
    (e j).symm (e j (J j t) + σ (m * t - j) • (e j (J (j + 1) t) - e j (J j t))) with hblend
  have hblendm : ∀ j t, blend (j + m) (t + 1) = blend j t := fun j t => by
    simp only [hblend]
    rw [hem j, hJm j t, show j + (m : ℤ) + 1 = j + 1 + m by ring, hJm (j + 1) t,
      show (m : ℝ) * (t + 1) - ((j + (m : ℤ) : ℤ) : ℝ) = m * t - j by push_cast; ring]
  have hblendsrc : ∀ j t, blend j t ∈ (e j).source := fun j t =>
    (e j).map_target (het j ▸ mem_univ _)
  set c : ℝ → M := fun t => blend ⌊(m : ℝ) * t⌋ t with hcdef
  -- the curve on the `n`-th interval
  have hF1 : ∀ (n : ℤ) (t : ℝ), (n : ℝ) ≤ m * t → (m : ℝ) * t < n + 1 → c t = blend n t := by
    intro n t h1 h2
    have hfl : ⌊(m : ℝ) * t⌋ = n := Int.floor_eq_iff.2 ⟨h1, h2⟩
    simp only [hcdef, hfl]
  -- the curve near the `n`-th junction
  have hF2 : ∀ (n : ℤ) (t : ℝ), |(m : ℝ) * t - n| < 1 / 3 → c t = J n t := by
    intro n t ht
    rw [abs_lt] at ht
    rcases le_or_gt (n : ℝ) (m * t) with h | h
    · rw [hF1 n t h (by linarith)]
      simp only [hblend]
      rw [hσ0 _ (by linarith), zero_smul, add_zero]
      exact (e n).left_inv (hJ₁ n t (by linarith) (by linarith))
    · have h1 : ((n - 1 : ℤ) : ℝ) ≤ m * t := by push_cast; linarith
      have h2 : (m : ℝ) * t < ((n - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
      rw [hF1 (n - 1) t h1 h2]
      simp only [hblend]
      rw [hσ1 _ (by push_cast; linarith), one_smul, add_sub_cancel, sub_add_cancel]
      have h3 := hJ₂ (n - 1) t h1 (by push_cast; linarith)
      rw [sub_add_cancel] at h3
      exact (e (n - 1)).left_inv h3
  refine ⟨c, ?_, ?_, ?_, hF2, ?_⟩
  · -- smoothness
    intro t₀
    by_cases hfr : Int.fract ((m : ℝ) * t₀) = 0
    · have hx : (m : ℝ) * t₀ = ⌊(m : ℝ) * t₀⌋ := by
        have := Int.self_sub_floor ((m : ℝ) * t₀)
        linarith
      have hopen : IsOpen {t : ℝ | |(m : ℝ) * t - ⌊(m : ℝ) * t₀⌋| < 1 / 3} :=
        isOpen_lt (by fun_prop) continuous_const
      have hmem : t₀ ∈ {t : ℝ | |(m : ℝ) * t - ⌊(m : ℝ) * t₀⌋| < 1 / 3} := by
        rw [mem_ofPred_eq, ← hx, sub_self, abs_zero]
        norm_num
      have heq : c =ᶠ[𝓝 t₀] J ⌊(m : ℝ) * t₀⌋ := by
        filter_upwards [hopen.mem_nhds hmem] with t ht
        exact hF2 _ t ht
      exact (hJ _ t₀ (by linarith) (by linarith)).congr_of_eventuallyEq heq
    · set n : ℤ := ⌊(m : ℝ) * t₀⌋ with hn
      have h1 : (n : ℝ) < m * t₀ := by
        have h2 := Int.fract_nonneg ((m : ℝ) * t₀)
        have h3 : 0 < Int.fract ((m : ℝ) * t₀) := lt_of_le_of_ne h2 (Ne.symm hfr)
        have h4 := Int.self_sub_floor ((m : ℝ) * t₀)
        linarith
      have h2 : (m : ℝ) * t₀ < n + 1 := Int.lt_floor_add_one _
      have hopen : IsOpen {t : ℝ | (n : ℝ) < m * t ∧ (m : ℝ) * t < n + 1} :=
        (isOpen_lt (f := fun _ : ℝ => (n : ℝ)) (g := fun t : ℝ => (m : ℝ) * t) continuous_const
          (by fun_prop)).inter
          (isOpen_lt (f := fun t : ℝ => (m : ℝ) * t) (g := fun _ : ℝ => (n : ℝ) + 1)
            (by fun_prop) continuous_const)
      have heq : c =ᶠ[𝓝 t₀] (e n).symm ∘ fun t : ℝ =>
          e n (J n t) + σ (m * t - n) • (e n (J (n + 1) t) - e n (J n t)) := by
        filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with t ht
        exact hF1 n t ht.1.le ht.2
      -- the two germs read in the chart
      have hc1 : ContDiffAt ℝ ∞ (e n ∘ J n) t₀ :=
        contMDiffAt_iff_contDiffAt.1 (((he n).contMDiffAt ((e n).open_source.mem_nhds
          (hJ₁ n t₀ (by linarith) (by linarith)))).comp t₀ (hJ n t₀ (by linarith) (by linarith)))
      have hc2 : ContDiffAt ℝ ∞ (e n ∘ J (n + 1)) t₀ :=
        contMDiffAt_iff_contDiffAt.1 (((he n).contMDiffAt ((e n).open_source.mem_nhds
          (hJ₂ n t₀ h1.le (by linarith)))).comp t₀
          (hJ (n + 1) t₀ (by push_cast; linarith) (by push_cast; linarith)))
      have hin : ContDiffAt ℝ ∞ (fun t : ℝ =>
          e n (J n t) + σ (m * t - n) • (e n (J (n + 1) t) - e n (J n t))) t₀ :=
        hc1.add ((hσ.contDiffAt.comp t₀ (by fun_prop)).smul (hc2.sub hc1))
      exact (((hes n).contMDiffAt).comp t₀ hin.contMDiffAt).congr_of_eventuallyEq heq
  · -- period one
    intro t
    have h1 : (m : ℝ) * (t + 1) = m * t + (m : ℤ) := by push_cast; ring
    simp only [hcdef]
    rw [h1, Int.floor_add_intCast, hblendm]
  · -- the neighbourhoods of the intervals
    intro j t ht
    have h1 : (j : ℝ) - 1 / 4 ≤ m * t := by
      have := (div_le_iff₀ hm0).1 ht.1
      linarith
    have h2 : (m : ℝ) * t ≤ j + 5 / 4 := by
      have := (le_div_iff₀ hm0).1 ht.2
      linarith
    rcases lt_or_ge ((m : ℝ) * t) j with h | h
    · rw [hF2 j t (by rw [abs_lt]; constructor <;> linarith)]
      exact hJ₁ j t h1 (by linarith)
    · rcases lt_or_ge ((m : ℝ) * t) (j + 1) with h' | h'
      · rw [hF1 j t h h']
        exact hblendsrc j _
      · rw [hF2 (j + 1) t (by rw [abs_lt]; push_cast; constructor <;> linarith)]
        exact hJ₂ j t h h2
  · -- where consecutive germs agree
    intro j t h1 h2 heq
    rw [hF1 j t h1 h2]
    simp only [hblend]
    rw [heq, sub_self, smul_zero, add_zero]
    exact (e j).left_inv (hJ₁ j t (by linarith) (by linarith))

end Skein.Homotopy
