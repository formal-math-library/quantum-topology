/-
Smooth fields that follow moving pieces of a vector space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fields along moving pieces

A piece of a vector space moves; it is the image of a smooth immersion that depends on time.  Near
one of its points there is a smooth field that depends on time and has the velocity of the piece as
value.  Near a point in which a piece meets another one, transversally to a direction in the first
one, there is a field that follows the second piece and moves the first one along this direction.

## Main results

* `Manifold.exists_field_along`: the field along one piece.
* `Manifold.exists_field_along_of_transversal`: the field along two pieces.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace Manifold

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {e : ℝ × X → E} {d : ℝ × Y → E} {s : ℝ} {x : X} {y : Y}

/-- A family of immersions has smooth local left inverses. -/
theorem exists_leftInverse_of_immersion (he : ContDiff ℝ ∞ e)
    (h : Injective fun v : X => fderiv ℝ e (s, x) (0, v)) : ∃ g : ℝ × E → X,
      (∀ᶠ q in 𝓝 (s, e (s, x)), ContDiffAt ℝ ∞ g q) ∧ ∀ᶠ q in 𝓝 (s, x), g (q.1, e q) = q.2 := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  let L : X →ₗ[ℝ] E := (fderiv ℝ e (s, x)).toLinearMap ∘ₗ LinearMap.inr ℝ ℝ X
  obtain ⟨A, hA⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  have hA' : ∀ v, A (fderiv ℝ e (s, x) (0, v)) = v := fun v => LinearMap.congr_fun hA v
  let B : E →L[ℝ] X := A.toContinuousLinearMap
  let f : ℝ × X → ℝ × X := fun q => (q.1, B (e q))
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (B.contDiff.comp he)
  have hd : ∀ v, fderiv ℝ f (s, x) v = (v.1, A (fderiv ℝ e (s, x) v)) := fun v => by
    have h1 : HasFDerivAt f _ (s, x) := hasFDerivAt_fst.prodMk
      (B.hasFDerivAt.comp (s, x) (he.differentiable (by simp) (s, x)).hasFDerivAt)
    rw [h1.fderiv]
    rfl
  have hi : Injective (fderiv ℝ f (s, x)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hv
    rw [hd] at hv
    obtain rfl : a = 0 := congrArg Prod.fst hv
    exact Prod.ext rfl ((hA' v).symm.trans (congrArg Prod.snd hv))
  let M : (ℝ × X) ≃L[ℝ] ℝ × X :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f (s, x)).toLinearMap hi).toContinuousLinearEquiv
  have hM : HasFDerivAt f (M : (ℝ × X) →L[ℝ] ℝ × X) (s, x) :=
    (hf.differentiable (by simp) (s, x)).hasFDerivAt
  let P := hf.contDiffAt.toOpenPartialHomeomorph f hM (by simp)
  have hP : (s, x) ∈ P.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hM (by simp)
  have hn : ∀ᶠ q in 𝓝 (s, x), fderiv ℝ f q ∈
      range ((↑) : ((ℝ × X) ≃L[ℝ] ℝ × X) → (ℝ × X) →L[ℝ] ℝ × X) := by
    refine (hf.continuous_fderiv (by simp)).continuousAt.eventually (p := fun L => L ∈ range _) ?_
    rw [hM.fderiv]
    exact ContinuousLinearEquiv.nhds M
  have hs : ∀ᶠ q in 𝓝 (f (s, x)), ContDiffAt ℝ ∞ P.symm q := by
    have h1 := P.continuousAt_symm (P.map_source hP)
    rw [ContinuousAt, P.left_inv hP] at h1
    filter_upwards [h1.eventually hn, P.open_target.mem_nhds (P.map_source hP)] with q hq hqP
    obtain ⟨N, hN⟩ := hq
    exact P.contDiffAt_symm hqP (f₀' := N)
      (hN ▸ (hf.differentiable (by simp) _).hasFDerivAt) hf.contDiffAt
  have hc : Continuous fun q : ℝ × E => (q.1, B q.2) := by fun_prop
  refine ⟨fun q => (P.symm (q.1, B q.2)).2, ?_, ?_⟩
  · filter_upwards [hc.continuousAt.eventually hs] with q hq
    exact contDiffAt_snd.comp q (ContDiffAt.comp q hq
      (contDiffAt_fst.prodMk (B.contDiff.contDiffAt.comp _ contDiffAt_snd)))
  · filter_upwards [P.eventually_left_inverse hP] with q hq
    exact congrArg Prod.snd hq

/-- **The field along a moving piece.** -/
theorem exists_field_along (he : ContDiff ℝ ∞ e)
    (h : Injective fun v : X => fderiv ℝ e (s, x) (0, v)) :
    ∃ g : ℝ × E → E, (∀ᶠ q in 𝓝 (s, e (s, x)), ContDiffAt ℝ ∞ g q) ∧
      ∀ᶠ q in 𝓝 (s, x), g (q.1, e q) = fderiv ℝ e q (1, 0) := by
  obtain ⟨g, hg, hge⟩ := exists_leftInverse_of_immersion he h
  have he' : ContDiff ℝ ∞ (fderiv ℝ e) := he.fderiv_right (by simp)
  refine ⟨fun q => fderiv ℝ e (q.1, g q) (1, 0), ?_, ?_⟩
  · filter_upwards [hg] with q hq
    exact (he'.contDiffAt.comp q (contDiffAt_fst.prodMk hq)).clm_apply contDiffAt_const
  · filter_upwards [hge] with q hq
    rw [hq]

/-- **The field along two moving pieces.**  The first one moves in the direction `j` of its
parameters, which is transversal to the second one. -/
theorem exists_field_along_of_transversal (he : ContDiff ℝ ∞ e) (hd : ContDiff ℝ ∞ d)
    (hx : Injective fun v : X => fderiv ℝ e (s, x) (0, v))
    (hy : Injective fun v : Y => fderiv ℝ d (s, y) (0, v)) (hxy : e (s, x) = d (s, y)) {j : X}
    (h : Bijective fun c : ℝ × Y => c.1 • fderiv ℝ e (s, x) (0, j) + fderiv ℝ d (s, y) (0, c.2)) :
    ∃ g : ℝ × E → E, (∀ᶠ q in 𝓝 (s, e (s, x)), ContDiffAt ℝ ∞ g q) ∧
      (∀ᶠ q in 𝓝 (s, x), ∃ a : ℝ, g (q.1, e q) = fderiv ℝ e q (1, a • j)) ∧
      ∀ᶠ q in 𝓝 (s, y), ∃ b : Y, g (q.1, d q) = fderiv ℝ d q (1, b) := by
  obtain ⟨g₁, hg₁, hge⟩ := exists_leftInverse_of_immersion he hx
  obtain ⟨g₂, hg₂, hgd⟩ := exists_leftInverse_of_immersion hd hy
  rw [← hxy] at hg₂
  have he' : ContDiff ℝ ∞ (fderiv ℝ e) := he.fderiv_right (by simp)
  have hd' : ContDiff ℝ ∞ (fderiv ℝ d) := hd.fderiv_right (by simp)
  let M : ℝ × E → (ℝ × Y →L[ℝ] E) := fun q =>
    (ContinuousLinearMap.fst ℝ ℝ Y).smulRight (fderiv ℝ e (q.1, g₁ q) (0, j)) +
      (fderiv ℝ d (q.1, g₂ q)).comp
        ((ContinuousLinearMap.inr ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ Y))
  have hs : ∀ᶠ q in 𝓝 (s, e (s, x)), ContDiffAt ℝ ∞ (fun q => fderiv ℝ e (q.1, g₁ q)) q ∧
      ContDiffAt ℝ ∞ (fun q => fderiv ℝ d (q.1, g₂ q)) q ∧ ContDiffAt ℝ ∞ M q := by
    filter_upwards [hg₁, hg₂] with q h₁ h₂
    have h1 := he'.contDiffAt.comp q (contDiffAt_fst.prodMk h₁)
    have h2 := hd'.contDiffAt.comp q (contDiffAt_fst.prodMk h₂)
    exact ⟨h1, h2, (contDiffAt_const.smulRight (h1.clm_apply contDiffAt_const)).add
      (h2.clm_comp contDiffAt_const)⟩
  have hMb : Bijective (M (s, e (s, x))) := by
    have h3 := hge.self_of_nhds
    have h4 := hgd.self_of_nhds
    rw [← hxy] at h4
    convert h using 2 with c
    simp [M, h3, h4]
  let L : (ℝ × Y) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (M (s, e (s, x))).toLinearMap hMb).toContinuousLinearEquiv
  have hML : ∀ᶠ q in 𝓝 (s, e (s, x)), ∃ N : (ℝ × Y) ≃L[ℝ] E, (N : (ℝ × Y) →L[ℝ] E) = M q :=
    hs.self_of_nhds.2.2.continuousAt.eventually (p := fun A => A ∈ range _)
      (ContinuousLinearEquiv.nhds L)
  let ξ : ℝ × E → E := fun q => fderiv ℝ d (q.1, g₂ q) (1, 0) - fderiv ℝ e (q.1, g₁ q) (1, 0)
  let c : ℝ × E → ℝ × Y := fun q => (M q).inverse (ξ q)
  have hcM : ∀ᶠ q in 𝓝 (s, e (s, x)), M q (c q) = ξ q := by
    filter_upwards [hML] with q ⟨N, hN⟩
    simp only [c, ← hN, ContinuousLinearMap.inverse_equiv]
    exact N.apply_symm_apply _
  refine ⟨fun q => fderiv ℝ e (q.1, g₁ q) (1, (c q).1 • j), ?_, ?_, ?_⟩
  · filter_upwards [hs, hML] with q ⟨h1, h2, h3⟩ ⟨N, hN⟩
    have hc : ContDiffAt ℝ ∞ c q :=
      (ContDiffAt.comp q (g := ContinuousLinearMap.inverse) (hN ▸ contDiffAt_map_inverse N)
        h3).clm_apply ((h2.clm_apply contDiffAt_const).sub (h1.clm_apply contDiffAt_const))
    exact h1.clm_apply (contDiffAt_const.prodMk (hc.fst.smul contDiffAt_const))
  · filter_upwards [hge] with q hq
    exact ⟨(c (q.1, e q)).1, by rw [hq]⟩
  · have h3 : Tendsto (fun q : ℝ × Y => (q.1, d q)) (𝓝 (s, y)) (𝓝 (s, e (s, x))) := by
      rw [hxy]
      exact (continuous_fst.prodMk hd.continuous).tendsto (s, y)
    filter_upwards [hgd, h3.eventually hcM] with q hq hq'
    refine ⟨-(c (q.1, d q)).2, ?_⟩
    have h4 : ((1 : ℝ), (c (q.1, d q)).1 • j) = (1, 0) + (c (q.1, d q)).1 • (0, j) := by simp
    have h5 : ((1 : ℝ), -(c (q.1, d q)).2) = (1, 0) - (0, (c (q.1, d q)).2) := by simp
    have h6 : (c (q.1, d q)).1 • fderiv ℝ e (q.1, g₁ (q.1, d q)) (0, j) +
        fderiv ℝ d q (0, (c (q.1, d q)).2) =
          fderiv ℝ d q (1, 0) - fderiv ℝ e (q.1, g₁ (q.1, d q)) (1, 0) := by
      refine Eq.trans ?_ (hq'.trans ?_)
      · simp [M, hq]
      · simp [ξ, hq]
    rw [h4, h5, map_add, map_smul, map_sub, eq_sub_iff_add_eq, add_assoc, h6]
    abel

end Manifold
