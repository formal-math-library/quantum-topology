/-
Functions that belong to a bifold in any coordinates of a facet.
-/
import Canon.Lemmas.WebFoams.Facet.Adapted
import Canon.Lemmas.WebFoams.Facet.Division
import Canon.Lemmas.WebFoams.Facet.Quadratic

/-!
# Functions along a facet in any coordinates

A function that is the square of the distance from a facet, up to a positive factor, in some
coordinates is a positive quadratic form across the facet in all coordinates.

## Main results

* `WebFoams.exists_plane_part`: changes of coordinates that keep the place where two of them vanish.
* `WebFoams.isQuadraticAt_comp`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- A change of coordinates which keeps the place where the first two vanish. -/
theorem exists_plane_part {g : Coord (n + 2) → Coord (n + 2)}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) 𝓘(ℝ, Coord (n + 2)) ∞ g 0)
    (h0 : ∀ᶠ v in 𝓝 0, v 0 = 0 → v 1 = 0 → g v 0 = 0 ∧ g v 1 = 0) :
    ∃ a b a' b' : Coord (n + 2) → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ a' ∧
      ContDiff ℝ ∞ b' ∧ a 0 * b' 0 - b 0 * a' 0 ≠ 0 ∧
        ∀ᶠ v in 𝓝 0, g v 0 = v 0 * a v + v 1 * b v ∧ g v 1 = v 0 * a' v + v 1 * b' v := by
  have hs : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ g v :=
    (eventually_isLocalDiffeomorphAt hg).mono fun v h => h.contMDiffAt.contDiffAt
  have hk (k : Fin (n + 2)) : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (fun v => g v k) v :=
    hs.mono fun v h => contDiffAt_euclidean.1 h k
  obtain ⟨a, b, ha, hb, h⟩ := exists_eq_mul_add_mul (hk 0) (h0.mono fun v h h1 h2 => (h h1 h2).1)
  obtain ⟨a', b', ha', hb', h'⟩ := exists_eq_mul_add_mul (hk 1)
    (h0.mono fun v h h1 h2 => (h h1 h2).2)
  refine ⟨a, b, a', b', ha, hb, ha', hb', ?_, h.and h'⟩
  have hd {k : Fin (n + 2)} {a b : Coord (n + 2) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
      (h : ∀ᶠ v in 𝓝 0, g v k = v 0 * a v + v 1 * b v) (v : Coord (n + 2)) :
      fderiv ℝ g 0 v k = v 0 * a 0 + v 1 * b 0 := by
    have y (i : Fin (n + 2)) : HasFDerivAt (fun v : Coord (n + 2) => v i)
        (EuclideanSpace.proj i : Coord (n + 2) →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj i : Coord (n + 2) →L[ℝ] ℝ).hasFDerivAt
    have h1 := (((y 0).mul (ha.differentiable (by simp) 0).hasFDerivAt).add
      ((y 1).mul (hb.differentiable (by simp) 0).hasFDerivAt)).congr_of_eventuallyEq h
    have h2 : HasFDerivAt (fun v => g v k)
        ((EuclideanSpace.proj k : Coord (n + 2) →L[ℝ] ℝ).comp (fderiv ℝ g 0)) 0 :=
      (EuclideanSpace.proj k : Coord (n + 2) →L[ℝ] ℝ).hasFDerivAt.comp 0
        (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h3 := DFunLike.congr_fun (h2.unique h1) v
    simpa [mul_comm] using h3
  have hi : Function.Surjective (fderiv ℝ g 0) := by
    rw [← mfderiv_eq_fderiv]
    exact (hg.mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨v, hv⟩ := hi (EuclideanSpace.single 0 1)
  obtain ⟨w, hw⟩ := hi (EuclideanSpace.single 1 1)
  have v0 := hd ha hb h v
  have v1 := hd ha' hb' h' v
  have w0 := hd ha hb h w
  have w1 := hd ha' hb' h' w
  rw [hv] at v0 v1
  rw [hw] at w0 w1
  simp at v0 v1 w0 w1
  intro e
  have : (a 0 * b' 0 - b 0 * a' 0) * (v 0 * w 1 - v 1 * w 0) = 1 := by
    linear_combination -(w 0 * a' 0 + w 1 * b' 0) * v0 - w1 + (w 0 * a 0 + w 1 * b 0) * v1
  rw [e, zero_mul] at this
  exact zero_ne_one this

/-- In all coordinates of a facet a function that belongs to the bifold is a positive quadratic form
across the facet. -/
theorem isQuadraticAt_comp {ψ ψ' : Coord (n + 2) → M} {P : Coord (n + 2) → ℝ} {Q : M → ℝ}
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ 0)
    (hP : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ P v) (hP0 : 0 < P 0)
    (hS : ∀ᶠ v in 𝓝 0, ψ v ∈ S → v 0 = 0 ∧ v 1 = 0) (hQ : ∀ᶠ v in 𝓝 0, Q (ψ v) = planeSq v * P v)
    (hψ' : IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ' 0) (h0 : ψ' 0 = ψ 0)
    (hS' : ∀ᶠ v in 𝓝 0, v 0 = 0 → v 1 = 0 → ψ' v ∈ S) : IsQuadraticAt (Q ∘ ψ') := by
  set χ := hψ.localInverse
  let g : Coord (n + 2) → Coord (n + 2) := χ ∘ ψ'
  have hχ : IsLocalDiffeomorphAt I 𝓘(ℝ, Coord (n + 2)) ∞ χ (ψ' 0) :=
    h0 ▸ hψ.localInverse_isLocalDiffeomorphAt
  have hg : IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) 𝓘(ℝ, Coord (n + 2)) ∞ g 0 :=
    hψ'.comp _ _ hχ
  have hg0 : g 0 = 0 :=
    (congrArg χ h0).trans (hψ.localInverse_left_inv hψ.localInverse_mem_target)
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt, hg0] using hg.contMDiffAt.continuousAt
  have he : ∀ᶠ v in 𝓝 0, ψ (g v) = ψ' v :=
    hψ'.contMDiffAt.continuousAt.eventually (h0 ▸ hψ.localInverse_eventuallyEq_right)
  obtain ⟨a, b, a', b', ha, hb, ha', hb', hd, h⟩ := exists_plane_part hg (by
    filter_upwards [hS', he, hgt.eventually hS] with v h1 h2 h3 h4 h5
    exact h3 (h2 ▸ h1 h4 h5))
  have hs : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (fun v => P (g v)) v := by
    filter_upwards [hgt.eventually hP, eventually_isLocalDiffeomorphAt hg] with v h1 h2
    exact h1.comp v h2.contMDiffAt.contDiffAt
  refine ⟨fun v => (a v ^ 2 + a' v ^ 2) * P (g v), fun v => 2 * (a v * b v + a' v * b' v) * P (g v),
    fun v => (b v ^ 2 + b' v ^ 2) * P (g v), hs.mono fun v h => ?_, ?_, ?_, ?_⟩
  · exact ⟨((ha.contDiffAt.pow 2).add (ha'.contDiffAt.pow 2)).mul h,
      (contDiffAt_const.mul ((ha.contDiffAt.mul hb.contDiffAt).add
        (ha'.contDiffAt.mul hb'.contDiffAt))).mul h,
      ((hb.contDiffAt.pow 2).add (hb'.contDiffAt.pow 2)).mul h⟩
  · beta_reduce
    rw [hg0]
    refine mul_pos ?_ hP0
    by_contra! h1
    have h2 : a 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (a 0)])
    have h3 : a' 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (a' 0)])
    exact hd (by rw [h2, h3]; ring)
  · beta_reduce
    rw [hg0]
    have h1 : 0 < (a 0 * b' 0 - b 0 * a' 0) ^ 2 * P 0 ^ 2 := by positivity
    nlinarith
  · filter_upwards [h, he, hgt.eventually hQ] with v h1 h2 h3
    rw [Function.comp_apply, ← h2, h3, planeSq, h1.1, h1.2]
    ring

end WebFoams
