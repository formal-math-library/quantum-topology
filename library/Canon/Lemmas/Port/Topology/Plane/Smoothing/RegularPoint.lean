import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
/-!
# Regular points

A point is regular for a map when the map is smooth there with bijective differential. Such maps
compose, and have local inverses of the same kind.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Port

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : F → G} {x : E}

/-- The map is smooth at the point with bijective differential. -/
structure IsRegularAt (f : E → F) (x : E) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ f x
  bijective : Bijective (fderiv ℝ f x)

namespace IsRegularAt

/-- A map is continuous at a regular point. -/
lemma continuousAt (h : IsRegularAt f x) : ContinuousAt f x := h.contDiffAt.continuousAt

/-- A map is differentiable at a regular point. -/
lemma differentiableAt (h : IsRegularAt f x) : DifferentiableAt ℝ f x :=
  h.contDiffAt.differentiableAt (by simp)

/-- A smooth map with bijective derivative is regular. -/
lemma of_hasFDerivAt {A : E →L[ℝ] F} (hf : ContDiffAt ℝ ∞ f x) (hA : HasFDerivAt f A x)
    (hb : Bijective A) : IsRegularAt f x :=
  ⟨hf, hA.fderiv ▸ hb⟩

/-- In equal dimensions an injective derivative suffices for regularity. -/
lemma of_injective [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) (hf : ContDiffAt ℝ ∞ f x)
    (hi : Injective (fderiv ℝ f x)) : IsRegularAt f x :=
  ⟨hf, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (fderiv ℝ f x).toLinearMap)).1 hi⟩

/-- Regularity depends only on the germ. -/
lemma congr_of_eventuallyEq {f' : E → F} (h : IsRegularAt f x) (he : f' =ᶠ[𝓝 x] f) :
    IsRegularAt f' x :=
  ⟨h.contDiffAt.congr_of_eventuallyEq he, (he.fderiv_eq (𝕜 := ℝ)).symm ▸ h.bijective⟩

/-- The identity is regular. -/
protected lemma id : IsRegularAt (id : E → E) x :=
  ⟨contDiffAt_id, by rw [fderiv_id]; exact bijective_id⟩

/-- A composite of regular maps is regular. -/
lemma comp (hg : IsRegularAt g (f x)) (hf : IsRegularAt f x) : IsRegularAt (g ∘ f) x :=
  ⟨hg.contDiffAt.comp x hf.contDiffAt, by
    rw [fderiv_comp x hg.differentiableAt hf.differentiableAt]
    exact hg.bijective.comp hf.bijective⟩

/-- A regular point has a local inverse, regular at the image. -/
lemma exists_inverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : IsRegularAt f x) :
    ∃ ψ : F → E, IsRegularAt ψ (f x) ∧ ψ (f x) = x ∧ (∀ᶠ y in 𝓝 x, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f x), f (ψ z) = z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap h.bijective).toContinuousLinearEquiv
  have hA : HasFDerivAt f (A : E →L[ℝ] F) x := h.differentiableAt.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := h.contDiffAt.hasStrictFDerivAt' hA hn
  refine ⟨h.contDiffAt.localInverse hA hn,
    .of_hasFDerivAt (h.contDiffAt.to_localInverse hA hn) hs.to_localInverse.hasFDerivAt
      A.symm.bijective, h.contDiffAt.localInverse_apply_image hA hn, hs.eventually_left_inverse,
    hs.eventually_right_inverse⟩

/-- A holomorphic map with nonzero derivative is regular. -/
lemma of_complex {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℂ ∞ f x) (hd : deriv f x ≠ 0) :
    IsRegularAt f x := by
  refine .of_hasFDerivAt (hf.restrict_scalars ℝ)
    (hf.differentiableAt (by simp)).hasDerivAt.complexToReal_fderiv ?_
  have e : ⇑(deriv f x • (1 : ℂ →L[ℝ] ℂ)) = fun v => deriv f x * v := by ext v; simp
  rw [e]
  exact (Equiv.mulLeft₀ _ hd).bijective

/-- The exponential is everywhere regular. -/
lemma exp (u : ℂ) : IsRegularAt Complex.exp u :=
  of_complex Complex.contDiff_exp.contDiffAt
    (by rw [(Complex.hasDerivAt_exp u).deriv]; exact Complex.exp_ne_zero u)

/-- Complex conjugation is everywhere regular. -/
lemma conj (u : ℂ) : IsRegularAt (starRingEnd ℂ) u :=
  .of_hasFDerivAt Complex.conjCLE.contDiff.contDiffAt Complex.conjCLE.hasFDerivAt
    Complex.conjCLE.bijective

end IsRegularAt

/-- The inverse of an injective map is regular at the image of a regular point where the map is
continuous and open. -/
lemma IsRegularAt.invFunOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty E] {s : Set E}
    (h : IsRegularAt f x) (hs : s ∈ 𝓝 x) (hi : InjOn f s) :
    IsRegularAt (Function.invFunOn f s) (f x) := by
  obtain ⟨ψ, hψ, hψx, -, hr⟩ := h.exists_inverse
  refine hψ.congr_of_eventuallyEq ?_
  filter_upwards [hr, hψ.continuousAt.eventually_mem (by rwa [hψx])] with z hz hm
  conv_lhs => rw [← hz]
  exact hi.leftInvOn_invFunOn hm

end Port
