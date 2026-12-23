/-
Smooth curves defined on a closed interval.
-/
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Curves defined on a closed interval

A closed interval `Icc a b` of the line is a manifold with boundary modelled on the half-line.
A smooth curve `γ : ℝ → E` of a normed space restricts to a smooth map of `Icc a b`, and where
the velocity of `γ` is non-zero the differential of the restriction is injective, end points
included. A map into a model space has injective differential where its composite with the
model embedding has.

## Main results

* `Manifold.injective_mfderiv_subtypeVal_Icc`: the differential of the inclusion of `Icc a b`
  into the line is injective.
* `Manifold.mem_interior_Icc_iff`: the interior points of `Icc a b` are the points other than
  its ends.
* `Manifold.contMDiff_comp_subtypeVal_Icc`, `Manifold.injective_mfderiv_comp_subtypeVal_Icc`:
  the restriction of a curve of a normed space to `Icc a b`.
* `Manifold.injective_mfderiv_of_model_comp`: a map into a model space has injective
  differential where its composite with the model embedding has.
-/

open Set Fact.Manifold
open scoped Manifold ContDiff

namespace Manifold

variable {a b : ℝ} [h : Fact (a < b)]

/-- The differential of the inclusion of a closed interval into the line is injective at every
point, end points included: the projection of the line onto the interval is a left inverse. -/
theorem injective_mfderiv_subtypeVal_Icc (z : Icc a b) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z) := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z :=
    (contMDiff_subtypeVal_Icc (n := 1) z).mdifferentiableAt one_ne_zero
  have hproj : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) (projIcc a b h.out.le) (Icc a b) (z : ℝ) :=
    (contMDiffOn_projIcc (n := 1) _ z.2).mdifferentiableWithinAt one_ne_zero
  have hcomp : mfderivWithin (𝓡∂ 1) (𝓡∂ 1) (projIcc a b h.out.le ∘ Subtype.val) univ z =
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc a b h.out.le) (Icc a b) (z : ℝ)).comp
        (mfderivWithin (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) univ z) :=
    mfderivWithin_comp z hproj hval.mdifferentiableWithinAt (fun w _ => w.2)
      (uniqueMDiffWithinAt_univ _)
  have hid : (projIcc a b h.out.le ∘ Subtype.val) = (id : Icc a b → Icc a b) :=
    funext fun w => projIcc_val h.out.le w
  rw [hid, mfderivWithin_univ, mfderivWithin_univ, mfderiv_id] at hcomp
  intro v w hvw
  have h1 : v = mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc a b h.out.le) (Icc a b) (z : ℝ)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z v) :=
    congrArg (fun L : TangentSpace (𝓡∂ 1) z →L[ℝ] TangentSpace (𝓡∂ 1) z => L v) hcomp
  have h2 : w = mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc a b h.out.le) (Icc a b) (z : ℝ)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z w) :=
    congrArg (fun L : TangentSpace (𝓡∂ 1) z →L[ℝ] TangentSpace (𝓡∂ 1) z => L w) hcomp
  exact h1.trans ((congrArg _ hvw).trans h2.symm)

/-- The interior points of a closed interval, as a manifold with boundary, are the points other
than its two ends. -/
theorem mem_interior_Icc_iff (t : Icc a b) :
    t ∈ (𝓡∂ 1).interior (Icc a b) ↔ a < t ∧ (t : ℝ) < b := by
  rw [← not_iff_not, ← mem_compl_iff, (𝓡∂ 1).compl_interior, boundary_Icc]
  have h0 : t = ⊥ ↔ (t : ℝ) = a := Subtype.ext_iff
  have h1 : t = ⊤ ↔ (t : ℝ) = b := Subtype.ext_iff
  rw [mem_insert_iff, mem_singleton_iff, h0, h1]
  constructor
  · rintro (h2 | h2) ⟨h3, h4⟩ <;> linarith
  · intro h2
    by_contra hne
    push Not at hne
    exact h2 ⟨lt_of_le_of_ne t.2.1 (Ne.symm hne.1), lt_of_le_of_ne t.2.2 hne.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth curve of a normed space restricts to a smooth map of a closed interval. -/
theorem contMDiff_comp_subtypeVal_Icc {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) ∞ (fun t : Icc a b => γ t) :=
  hγ.contMDiff.comp contMDiff_subtypeVal_Icc

/-- The restriction to a closed interval of a curve of a normed space has injective differential
at every point where the velocity of the curve is not zero, end points included. -/
theorem injective_mfderiv_comp_subtypeVal_Icc {γ : ℝ → E} (z : Icc a b)
    (hγ : DifferentiableAt ℝ γ z) (hd : deriv γ z ≠ 0) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (fun t : Icc a b => γ t) z) := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z :=
    (contMDiff_subtypeVal_Icc (n := 1) z).mdifferentiableAt one_ne_zero
  have hcomp : mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (γ ∘ Subtype.val) z =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ (z : ℝ)).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc a b → ℝ) z) :=
    mfderiv_comp z hγ.mdifferentiableAt hval
  have hfun : (fun t : Icc a b => γ t) = γ ∘ Subtype.val := rfl
  rw [hfun, hcomp, mfderiv_eq_fderiv]
  intro v w hvw
  refine injective_mfderiv_subtypeVal_Icc z ?_
  have key : ∀ s t : ℝ, fderiv ℝ γ (z : ℝ) s = fderiv ℝ γ (z : ℝ) t → s = t := fun s t hst => by
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at hst
    exact smul_left_injective ℝ hd hst
  exact key _ _ hvw

/-- A map into a model space `H` has injective differential at a point where its composite with
the model embedding `I : H → E` has. -/
theorem injective_mfderiv_of_model_comp {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f : M → H} {p : M}
    (hf : MDifferentiableAt J I f p)
    (hp : Function.Injective (mfderiv J 𝓘(ℝ, E) (fun q => I (f q)) p)) :
    Function.Injective (mfderiv J I f p) := by
  have hI : MDifferentiableAt I 𝓘(ℝ, E) I (f p) :=
    (ModelWithCorners.contMDiff (I := I) (n := 1) _).mdifferentiableAt one_ne_zero
  have hcomp : mfderiv J 𝓘(ℝ, E) (I ∘ f) p =
      (mfderiv I 𝓘(ℝ, E) I (f p)).comp (mfderiv J I f p) :=
    mfderiv_comp p hI hf
  intro v w hvw
  refine hp ?_
  change mfderiv J 𝓘(ℝ, E) (I ∘ f) p v = mfderiv J 𝓘(ℝ, E) (I ∘ f) p w
  rw [hcomp]
  exact congrArg (mfderiv I 𝓘(ℝ, E) I (f p)) hvw

end Manifold
