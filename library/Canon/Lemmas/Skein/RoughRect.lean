/-
A rectangle in the thickened half-plane that is only once continuously differentiable.
-/
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# A rough rectangle in the thickened half-plane

The vertical rectangle over the arc `t ↦ (t (1 - t), t)` of the closed half-plane, with the
vertical parameter `s` replaced by `s + s |s|`, is once continuously differentiable, injective and
immersed, and meets the boundary exactly in its two ends; it is not smooth along its middle line.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The arc `t ↦ (t (1 - t), t)` of the half-plane times the rough height `s + s |s|`. -/
def roughRect (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (⟨!₂[max (p.1 * (1 - p.1)) 0, p.1], le_max_right _ _⟩, p.2 + p.2 * |p.2|)

/-- The height of the rough rectangle has derivative `1 + 2 |s|`. -/
theorem hasDerivAt_roughRect_height (s : ℝ) :
    HasDerivAt (fun x : ℝ => x + x * |x|) (1 + 2 * |s|) s :=
  (hasDerivAt_id s).add (Real.hasDerivAt_mul_abs s)

/-- The height of the rough rectangle increases with the parameter. -/
theorem strictMono_roughRect_height : StrictMono fun x : ℝ => x + x * |x| :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_roughRect_height s).deriv]
    positivity

/-- The rough rectangle is injective. -/
theorem injective_roughRect : Function.Injective roughRect := fun _ _ h =>
  Prod.ext (congrArg (fun y : EuclideanHalfSpace 2 × ℝ => y.1.val 1) h)
    (strictMono_roughRect_height.injective (congrArg Prod.snd h))

/-- The rough rectangle is once continuously differentiable. -/
theorem contMDiffOn_one_roughRect :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 1 roughRect
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 (fun p => (roughRect p).1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    refine Manifold.contMDiffOn_of_model_comp ?_
    have h : ContDiff ℝ 1
        (fun p : ℝ × ℝ => (!₂[p.1 * (1 - p.1), p.1] : EuclideanSpace ℝ (Fin 2))) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simp; fun_prop
      · simp; fun_prop
    refine h.contMDiff.contMDiffOn.congr fun p hp => ?_
    change (!₂[max (p.1 * (1 - p.1)) 0, p.1] : EuclideanSpace ℝ (Fin 2)) = _
    rw [max_eq_left (mul_nonneg hp.1.1 (by linarith [hp.1.2]))]
  exact h1.prodMk
    (contDiff_snd.add (Real.contDiff_one_mul_abs.comp contDiff_snd)).contMDiff.contMDiffOn

/-- The differential of the rough rectangle along the rectangle is injective. -/
theorem injective_mfderivWithin_roughRect {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) roughRect
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp
  have hπ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : EuclideanHalfSpace 2 × ℝ => (y.1.val 1, y.2)) (roughRect p) :=
    ((Manifold.mdifferentiableAt_halfSpace_coord 1 _).comp (roughRect p)
      mdifferentiableAt_fst).prodMk_space mdifferentiableAt_snd
  have h1 := mfderiv_comp_mfderivWithin (x := p) hπ
    (contMDiffOn_one_roughRect.mdifferentiableOn one_ne_zero p hp) hu.uniqueMDiffWithinAt
  have hd : HasFDerivWithinAt
      ((fun y : EuclideanHalfSpace 2 × ℝ => (y.1.val 1, y.2)) ∘ roughRect)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 + 2 * |p.2|) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
      ((hasDerivAt_roughRect_height p.2).comp_hasFDerivAt (h₂ := fun x : ℝ => x + x * |x|) p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))).hasFDerivWithinAt
  rw [mfderivWithin_eq_fderivWithin, hd.fderivWithin hu] at h1
  intro v w hvw
  have h2 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 + 2 * |p.2|) • ContinuousLinearMap.snd ℝ ℝ ℝ)) v =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 + 2 * |p.2|) • ContinuousLinearMap.snd ℝ ℝ ℝ)) w := by
    rw [h1]
    exact congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : EuclideanHalfSpace 2 × ℝ => (y.1.val 1, y.2)) (roughRect p)) hvw
  obtain ⟨e1, e2⟩ := Prod.mk.inj h2
  have e2' : (1 + 2 * |p.2|) * v.2 = (1 + 2 * |p.2|) * w.2 := e2
  exact Prod.ext e1 (mul_left_cancel₀ (by positivity) e2')

/-- The rough rectangle meets the boundary of the thickened half-plane exactly in its two ends. -/
theorem roughRect_mem_boundary_iff {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    roughRect p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔
      p.1 = 0 ∨ p.1 = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  have key : (roughRect p).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ p.1 = 0 ∨ p.1 = 1 := by
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff]
    change max (p.1 * (1 - p.1)) 0 = 0 ↔ _
    rw [max_eq_left (mul_nonneg hp.1.1 (by linarith [hp.1.2])), mul_eq_zero, sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  exact ⟨fun h => key.1 h.1, fun h => ⟨key.2 h, mem_univ _⟩⟩

/-- The rough rectangle is not smooth. -/
theorem not_contMDiffOn_roughRect :
    ¬ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ roughRect
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun h => by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (roughRect p).2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn h)
  have h2 : ContDiffOn ℝ 2 (fun s : ℝ => s + s * |s|) (Ioo (-1) 1) := by
    refine ((h1.comp ((contDiff_const (c := (1 / 2 : ℝ))).prodMk contDiff_id).contDiffOn
      (fun s hs => ⟨by norm_num, Ioo_subset_Icc_self hs⟩)).of_le ?_).congr fun s _ => rfl
    exact WithTop.coe_le_coe.2 le_top
  have h3 : ContDiffOn ℝ 1 (deriv fun s : ℝ => s + s * |s|) (Ioo (-1) 1) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1 h2).2.2
  have h4 : DifferentiableAt ℝ (deriv fun s : ℝ => s + s * |s|) 0 :=
    ((h3.differentiableOn one_ne_zero) 0 (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds (by norm_num))
  rw [funext fun s => (hasDerivAt_roughRect_height s).deriv] at h4
  refine not_differentiableAt_abs_zero (((h4.sub_const 1).const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_))
  simp

end Skein
