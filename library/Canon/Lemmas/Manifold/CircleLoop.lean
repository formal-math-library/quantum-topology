/-
Closed paths that are constant near their ends, as maps of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Closed paths as loops

A smooth map `K` of `ℝ × Q` whose slices at parameters at most `1 / 3` and at least `2 / 3` are
one map of `Q` is, on `[0, 1] × Q`, the pullback of a smooth map of `Circle × Q` by the
parametrisation `t ↦ exp (π (2 t - 1) i)` of the circle.

## Main results

* `Circle.exists_contMDiff_of_flat_ends`: this factorisation.
* `Real.exists_flat_ends`: a smooth change of parameter that is `0` up to `1 / 3` and `1` from
  `2 / 3` on.
-/

open scoped Manifold ContDiff Real
open Set

noncomputable section

/-- There is a smooth function of one variable that is `0` up to `1 / 3` and `1` from `2 / 3`
on. -/
theorem Real.exists_flat_ends :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t ≤ 1 / 3, φ t = 0) ∧ ∀ t, 2 / 3 ≤ t → φ t = 1 :=
  ⟨fun t => Real.smoothTransition (3 * t - 1),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    fun _ ht => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun _ ht => Real.smoothTransition.one_of_one_le (by linarith)⟩

namespace Circle

/-- The parametrisation `t ↦ exp (π (2 t - 1) i)` of the circle is smooth. -/
theorem contMDiff_exp_affine :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (π * (2 * t - 1)) :=
  contMDiff_circleExp.comp
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- A closed path that is constant near its ends is a loop: some change of parameter `ψ` from
the circle makes it a smooth map of `Circle × Q`, near every point `ψ` may be replaced by a smooth
function, and on `[0, 1]` it undoes the parametrisation of the circle. -/
theorem exists_contMDiff_of_flat_ends {K : ℝ × Q → N}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod IQ) IN ∞ K) {F : Q → N}
    (h₀ : ∀ t ≤ 1 / 3, ∀ q, K (t, q) = F q) (h₁ : ∀ t, 2 / 3 ≤ t → ∀ q, K (t, q) = F q) :
    ∃ ψ : Circle → ℝ, ContMDiff ((𝓡 1).prod IQ) IN ∞ (fun p : Circle × Q => K (ψ p.1, p.2)) ∧
      (∀ z, ∃ ψ' : Circle → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ' z ∧
        ∀ᶠ z' in nhds z, ∀ q, K (ψ z', q) = K (ψ' z', q)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, K (ψ (Circle.exp (π * (2 * t - 1))), q) = K (t, q) := by
  have := finrank_real_complex_fact'
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have key : ∀ z : Circle, ∃ ψ' : Circle → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ' z ∧
      ∀ᶠ z' : Circle in nhds z, ∀ q,
        K (Complex.arg (z' : ℂ) / (2 * π) + 1 / 2, q) = K (ψ' z', q) := by
    intro z
    by_cases hp : (z : ℂ).re < 0
    · refine ⟨fun _ => 0, contMDiffAt_const, ?_⟩
      filter_upwards [(isOpen_lt (Complex.continuous_re.comp hc.continuous)
        continuous_const).mem_nhds hp] with z' hr q
      rw [h₀ 0 (by norm_num) q]
      have h2 : π / 2 < |Complex.arg (z' : ℂ)| := by
        by_contra h
        exact absurd (Complex.abs_arg_le_pi_div_two_iff.1 (not_lt.1 h)) (not_le.2 hr)
      rcases lt_abs.1 h2 with h | h
      · refine h₁ _ ?_ q
        have : 1 / 4 ≤ Complex.arg (z' : ℂ) / (2 * π) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      · refine h₀ _ ?_ q
        have : Complex.arg (z' : ℂ) / (2 * π) ≤ -(1 / 4) := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
    · have hs : (z : ℂ) ∈ Complex.slitPlane := by
        rcases lt_or_eq_of_le (not_lt.1 hp) with h | h
        · exact Or.inl h
        · refine Or.inr fun h0 => ?_
          exact (Circle.coe_ne_zero z) (Complex.ext h.symm h0)
      have ha : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.arg w / (2 * π) + 1 / 2) (z : ℂ) := by
        have hlog : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log w).im) (z : ℂ) :=
          (Complex.imCLM.contDiff.contDiffAt).comp _
            ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
        simp only [Complex.log_im] at hlog
        exact (hlog.div_const _).add contDiffAt_const
      exact ⟨_, ha.contMDiffAt.comp z hc.contMDiffAt, Filter.Eventually.of_forall fun _ _ => rfl⟩
  refine ⟨fun z => Complex.arg (z : ℂ) / (2 * π) + 1 / 2, fun p : Circle × Q => ?_, key, fun t ht q => ?_⟩
  · obtain ⟨ψ', hψ', hev⟩ := key p.1
    refine (hK.contMDiffAt.comp p
      ((hψ'.comp p contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.tendsto p).eventually hev] with r hr
    exact hr r.2
  · rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have : Complex.arg (Circle.exp (π * (2 * 0 - 1)) : ℂ) = π := by
        rw [show π * (2 * 0 - 1) = -π by ring]
        simp [Circle.coe_exp]
      simp only [this]
      rw [h₀ 0 (by norm_num) q, h₁ _ ?_ q]
      have : π / (2 * π) = 1 / 2 := by field_simp
      rw [this]
      norm_num
    · have : Complex.arg (Circle.exp (π * (2 * t - 1)) : ℂ) = π * (2 * t - 1) :=
        Circle.arg_exp (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, ht.2])
      simp only [this]
      refine congrArg (fun s => K (s, q)) ?_
      field_simp
      ring

end Circle
