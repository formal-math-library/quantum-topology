/-
Smooth bijections of a Banach space with invertible derivative are diffeomorphisms, also in
families.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Diffeomorphisms from smooth bijections

* `PlaneIsotopy.contDiff_symm_of_bijective`: the inverse of a smooth bijection of a real Banach
  space onto itself whose derivative is invertible at every point is smooth.
* `PlaneIsotopy.exists_isotopy_of_bijective`: a smooth family `h t` of such bijections gives a
  diffeomorphism `(t, x) ↦ (t, h t x)` of the product of the line with the space.
-/

open scoped Manifold ContDiff Topology

namespace PlaneIsotopy

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The inverse of a smooth bijection with invertible derivative is smooth. -/
theorem contDiff_symm_of_bijective [CompleteSpace E'] {f : E' → E'} (hf : ContDiff ℝ ∞ f)
    (hbij : Function.Bijective f)
    (hder : ∀ x, ∃ f' : E' ≃L[ℝ] E', HasFDerivAt f (f' : E' →L[ℝ] E') x) :
    ContDiff ℝ ∞ (Equiv.ofBijective f hbij).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x, rfl⟩ := hbij.2 y
  obtain ⟨f', hf'⟩ := hder x
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : ContDiffAt ℝ ∞ (hf.contDiffAt.localInverse hf' hn) (f x) :=
    hf.contDiffAt.to_localInverse hf' hn
  refine h1.congr_of_eventuallyEq ?_
  have h2 := (hf.contDiffAt.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  filter_upwards [h2] with y hy
  apply hbij.1
  have h3 : f ((Equiv.ofBijective f hbij).symm y) = y :=
    Equiv.ofBijective_apply_symm_apply f hbij y
  rw [h3]
  exact hy.symm

/-- The derivative of `(t, x) ↦ (t, h t x)` is invertible as soon as the derivative of each
`h t` is. -/
theorem exists_equiv_hasFDerivAt_prodMk_fst {h : ℝ → E' → E'}
    (hh : ContDiff ℝ ∞ (fun q : ℝ × E' => h q.1 q.2))
    (hder : ∀ t x, ∃ f' : E' ≃L[ℝ] E', HasFDerivAt (h t) (f' : E' →L[ℝ] E') x) (q : ℝ × E') :
    ∃ F' : (ℝ × E') ≃L[ℝ] (ℝ × E'),
      HasFDerivAt (fun q : ℝ × E' => (q.1, h q.1 q.2)) (F' : ℝ × E' →L[ℝ] ℝ × E') q := by
  obtain ⟨t, x⟩ := q
  obtain ⟨f', hf'⟩ := hder t x
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨D, hD⟩ : ∃ D : ℝ × E' →L[ℝ] E',
      HasFDerivAt (fun q : ℝ × E' => h q.1 q.2) D (t, x) :=
    ⟨_, (hh.differentiable hn (t, x)).hasFDerivAt⟩
  -- the derivative in the direction of the space is the derivative of `h t`
  have h1 : HasFDerivAt (fun y : E' => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E') x :=
    hasFDerivAt_prodMk_right t x
  have h2 : HasFDerivAt (h t) (D.comp (ContinuousLinearMap.inr ℝ ℝ E')) x :=
    hD.comp x h1
  have h3 : D.comp (ContinuousLinearMap.inr ℝ ℝ E') = (f' : E' →L[ℝ] E') := h2.unique hf'
  have h4 : ∀ (v : ℝ) (w : E'), D (v, w) = D (v, 0) + f' w := by
    intro v w
    have h5 : D (0, w) = f' w := congrArg (fun φ : E' →L[ℝ] E' => φ w) h3
    have h6 : ((v, w) : ℝ × E') = (v, 0) + (0, w) := by simp
    rw [h6, map_add, h5]
  let g₁ : ℝ × E' →L[ℝ] ℝ × E' := (ContinuousLinearMap.fst ℝ ℝ E').prod D
  let g₂ : ℝ × E' →L[ℝ] ℝ × E' := (ContinuousLinearMap.fst ℝ ℝ E').prod
    ((f'.symm : E' →L[ℝ] E').comp (ContinuousLinearMap.snd ℝ ℝ E' -
      D.comp ((ContinuousLinearMap.fst ℝ ℝ E').prod 0)))
  have hl : Function.LeftInverse g₂ g₁ := by
    rintro ⟨v, w⟩
    show ((v, f'.symm (D (v, w) - D (v, 0))) : ℝ × E') = (v, w)
    rw [h4 v w, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hr : Function.RightInverse g₂ g₁ := by
    rintro ⟨v, u⟩
    show ((v, D (v, f'.symm (u - D (v, 0)))) : ℝ × E') = (v, u)
    rw [h4 v, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  refine ⟨ContinuousLinearEquiv.equivOfInverse g₁ g₂ hl hr, ?_⟩
  exact (hasFDerivAt_fst).prodMk hD

/-- A smooth family `h t` of bijections of a real Banach space, each with invertible derivative
at every point, gives a diffeomorphism `(t, x) ↦ (t, h t x)` of the product of the line with the
space. -/
theorem exists_isotopy_of_bijective [CompleteSpace E'] {h : ℝ → E' → E'}
    (hh : ContDiff ℝ ∞ (fun q : ℝ × E' => h q.1 q.2)) (hbij : ∀ t, Function.Bijective (h t))
    (hder : ∀ t x, ∃ f' : E' ≃L[ℝ] E', HasFDerivAt (h t) (f' : E' →L[ℝ] E') x) :
    ∃ G : (ℝ × E') ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, E'), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')⟯ (ℝ × E'),
      ∀ t x, G (t, x) = (t, h t x) := by
  have hF : ContDiff ℝ ∞ (fun q : ℝ × E' => (q.1, h q.1 q.2)) := contDiff_fst.prodMk hh
  have hFbij : Function.Bijective (fun q : ℝ × E' => (q.1, h q.1 q.2)) := by
    constructor
    · rintro ⟨t, x⟩ ⟨s, y⟩ hq
      have h1 : t = s := congrArg Prod.fst hq
      subst h1
      have h2 : h t x = h t y := congrArg Prod.snd hq
      rw [(hbij t).1 h2]
    · rintro ⟨t, y⟩
      obtain ⟨x, hx⟩ := (hbij t).2 y
      exact ⟨(t, x), by simp [hx]⟩
  have hinv := contDiff_symm_of_bijective hF hFbij (exists_equiv_hasFDerivAt_prodMk_fst hh hder)
  refine ⟨⟨Equiv.ofBijective _ hFbij, ?_, ?_⟩, fun t x => rfl⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hinv.contMDiff

end PlaneIsotopy
