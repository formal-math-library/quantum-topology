/-
The crossing flip: a smooth map of Euclidean 3-space which changes a crossing in a coordinate
ball.
-/
import Canon.Skein.DecoratedSingularLink
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The crossing flip

The map `(x, y, z) ↦ (x, y, u z)` of the standard ball of `ℝ³` presses the two bands of the
standard crossing into the plane `z = 0` as `u` goes from `1` to `0`, and at `u = -1` it carries
the standard crossing to the crossing with the other strand on top.  Cut off near the boundary of
the ball, it is the identity there, and so it can be carried into any coordinate ball `φ` of
`ℝ³` and extended by the identity.

## Main definitions and results

* `Skein.crossingFlip u`: the map `(x, y, z) ↦ (x, y, z (1 - (1 - u) χ))` of `ℝ³`, where `χ` is
  a smooth cutoff equal to `1` where all coordinates have size at most `3/2` and to `0` where
  one has size at least `2`.
* `Skein.exists_crossingFlip`: for a coordinate ball `φ` of `ℝ³` there is a family of maps of
  `ℝ³`, smooth in all variables, which are the identity outside the ball and the crossing flips
  inside.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- A smooth cutoff: equal to `1` for `|x| ≤ 3/2` and to `0` for `2 ≤ |x|`, with values in
`[0, 1]`. -/
def flipCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition ((4 - x * x) * (4 / 7))

/-- The factor of the crossing flip: `1 - (1 - u) χ`, where `χ` is the product of the cutoffs of
the three coordinates. -/
def flipFactor (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - (1 - u) * (flipCutoff (p 0) * flipCutoff (p 1) * flipCutoff (p 2))

/-- The crossing flip with parameter `u`: the map `(x, y, z) ↦ (x, y, z (1 - (1 - u) χ))`. -/
def crossingFlip (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, p 2 * flipFactor u p]

/-- The cutoff of the crossing flip vanishes at the numbers of size at least `2`. -/
theorem flipAux_flipCutoff_eq_zero {x : ℝ} (h : 2 ≤ |x|) : flipCutoff x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  nlinarith [abs_mul_abs_self x, abs_nonneg x]

/-- The crossing flip fixes the points one of whose coordinates has size at least `2`. -/
theorem flipAux_crossingFlip_eq_self (u : ℝ) {p : EuclideanSpace ℝ (Fin 3)} {k : Fin 3}
    (h : 2 ≤ |p k|) : crossingFlip u p = p := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  have hf : flipFactor u p = 1 := by
    unfold flipFactor
    rcases hk with rfl | rfl | rfl <;> rw [flipAux_flipCutoff_eq_zero h] <;> ring
  unfold crossingFlip
  rw [hf, mul_one]
  ext i
  fin_cases i <;> rfl

/-- The crossing flip is smooth in the parameter and the point together. -/
theorem flipAux_contDiff_crossingFlip :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => crossingFlip q.1 q.2 := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 k :=
    fun k => (contDiff_euclidean.1 contDiff_id k).comp contDiff_snd
  have hχ : ∀ k : Fin 3,
      ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => flipCutoff (q.2 k) := fun k =>
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((hc k).mul (hc k))).mul contDiff_const)
  have hf : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => flipFactor q.1 q.2 :=
    contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul (((hχ 0).mul (hχ 1)).mul (hχ 2)))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact (hc 2).mul hf

/-- The closed cubes about the origin of `ℝ³` are compact. -/
theorem flipAux_isCompact_cube (r : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ r} := by
  have h : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ r} =
      (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-r) r) := by
    ext p
    constructor
    · intro h k _
      exact abs_le.mp (h k)
    · intro h k
      exact abs_le.mpr (h k (mem_univ k))
  rw [h]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- The open cube of half-width `3` about the origin of `ℝ³` is open. -/
theorem flipAux_isOpen_cube : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 3} := by
  have h : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 3} = ⋂ k, {p | |p k| < 3} := by
    ext p
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k).continuous) continuous_const

/-- **The crossing flip in a coordinate ball.**  For a coordinate ball `φ` of `ℝ³` there is a
family `Ψ u` of maps of `ℝ³`, smooth in `(u, x)`, such that `Ψ u` is the identity outside the
image of the standard ball and `Ψ u (φ p) = φ (crossingFlip u p)` for `p` in the standard
ball. -/
theorem exists_crossingFlip {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsCoordinateBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ) :
    ∃ Ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Ψ q.1 q.2) ∧
      (∀ u, ∀ x ∉ φ '' standardBall, Ψ u x = x) ∧
      ∀ u, ∀ p ∈ standardBall, Ψ u (φ p) = φ (crossingFlip u p) := by
  classical
  have hφs : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hφ.1
  have hinj : InjOn φ standardBall := hφ.2.2
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 2} ⊆ standardBall :=
    fun p hp k => (hp k).trans (by norm_num)
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u x =>
    if h : x ∈ φ '' standardBall then φ (crossingFlip u h.choose) else x
  have hΨout : ∀ u, ∀ x ∉ φ '' standardBall, Ψ u x = x := fun u x hx => dif_neg hx
  have hΨin : ∀ u, ∀ p ∈ standardBall, Ψ u (φ p) = φ (crossingFlip u p) := by
    intro u p hp
    have h : φ p ∈ φ '' standardBall := mem_image_of_mem φ hp
    have h1 : Ψ u (φ p) = φ (crossingFlip u h.choose) := dif_pos h
    rw [h1, hinj h.choose_spec.1 hp h.choose_spec.2]
  -- away from the image of the smaller cube the maps are the identity
  have hΨfix : ∀ u, ∀ x ∉ φ '' {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 2}, Ψ u x = x := by
    intro u x hx
    by_cases h : x ∈ φ '' standardBall
    · obtain ⟨p, hp, rfl⟩ := h
      have hp2 : ¬ ∀ k, |p k| ≤ 2 := fun h2 => hx (mem_image_of_mem φ h2)
      obtain ⟨k, hk⟩ := not_forall.1 hp2
      rw [hΨin u p hp, flipAux_crossingFlip_eq_self u (not_le.1 hk).le]
    · exact hΨout u x h
  have hcl : IsClosed (φ '' {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 2}) :=
    ((flipAux_isCompact_cube 2).image hφs.continuous).isClosed
  refine ⟨Ψ, ?_, hΨout, hΨin⟩
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u₀, x₀⟩
  by_cases hx₀ : x₀ ∈ φ '' {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 2}
  · -- near the image of the smaller cube, through a local inverse of `φ`
    obtain ⟨p₀, hp₀, rfl⟩ := hx₀
    have hφ₀ : ContDiffAt ℝ ∞ φ p₀ := hφs.contDiffAt
    have hbij : Function.Bijective (fderiv ℝ φ p₀) := by
      have h := hφ.2.1 p₀
      rwa [mfderiv_eq_fderiv] at h
    let φ' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ φ p₀) (LinearMap.ker_eq_bot.2 hbij.1)
        (LinearMap.range_eq_top.2 hbij.2)
    have hφ'd : HasFDerivAt φ (φ' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p₀ :=
      (hφs.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hg : ContDiffAt ℝ ∞ (hφ₀.localInverse hφ'd hn) (φ p₀) := hφ₀.to_localInverse hφ'd hn
    have hg₀ : hφ₀.localInverse hφ'd hn (φ p₀) = p₀ := hφ₀.localInverse_apply_image hφ'd hn
    have hright : ∀ᶠ x in 𝓝 (φ p₀), φ (hφ₀.localInverse hφ'd hn x) = x :=
      (hφ₀.hasStrictFDerivAt' hφ'd hn).eventually_right_inverse
    have hgB : ∀ᶠ x in 𝓝 (φ p₀), hφ₀.localInverse hφ'd hn x ∈ standardBall := by
      have hmem : hφ₀.localInverse hφ'd hn (φ p₀) ∈
          {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 3} := by
        rw [hg₀]
        intro k
        exact (hp₀ k).trans_lt (by norm_num)
      filter_upwards [hg.continuousAt.preimage_mem_nhds (flipAux_isOpen_cube.mem_nhds hmem)]
        with x hx k using (hx k).le
    have hev : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Ψ q.1 q.2) =ᶠ[𝓝 (u₀, φ p₀)]
        fun q => φ (crossingFlip q.1 (hφ₀.localInverse hφ'd hn q.2)) := by
      filter_upwards [(continuous_snd.tendsto (u₀, φ p₀)).eventually (hright.and hgB)] with q hq
      have h := hΨin q.1 _ hq.2
      rwa [hq.1] at h
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h2 : ContDiffAt ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (q.1, hφ₀.localInverse hφ'd hn q.2))
        (u₀, φ p₀) :=
      contDiffAt_fst.prodMk (hg.comp (u₀, φ p₀) contDiffAt_snd)
    exact hφs.contDiffAt.comp (u₀, φ p₀)
      (flipAux_contDiff_crossingFlip.contDiffAt.comp (u₀, φ p₀) h2)
  · -- away from it the family is the second projection
    have hev : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Ψ q.1 q.2) =ᶠ[𝓝 (u₀, x₀)]
        fun q => q.2 := by
      filter_upwards [(continuous_snd.tendsto (u₀, x₀)).eventually
        (hcl.isOpen_compl.mem_nhds hx₀)] with q hq using hΨfix q.1 q.2 hq
    exact contDiffAt_snd.congr_of_eventuallyEq hev

end Skein
