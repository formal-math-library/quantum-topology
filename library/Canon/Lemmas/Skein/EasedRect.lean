import Canon.Lemmas.Manifold.HalfSpaceCurve
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# A rectangle in the thickened half-plane that is not immersed at its ends

The vertical rectangle over the arc `t ↦ (u (1 - u), u)` of the closed half-plane, where
`u = 3 t² - 2 t³`, is smooth and injective on the rectangle, meets the boundary exactly in its two
vertical ends and is immersed off them; at the ends its differential is not injective.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The smooth step `t ↦ 3 t² - 2 t³`. -/
def easeParam (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

/-- The rectangle over the arc `t ↦ (u (1 - u), u)`, `u = 3 t² - 2 t³`. -/
def easedRect (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (⟨!₂[max (easeParam p.1 * (1 - easeParam p.1)) 0, easeParam p.1], le_max_right _ _⟩, p.2)

theorem hasDerivAt_easeParam (t : ℝ) : HasDerivAt easeParam (6 * t * (1 - t)) t := by
  have h := ((hasDerivAt_pow 2 t).const_mul 3).fun_sub ((hasDerivAt_pow 3 t).const_mul 2)
  rw [show easeParam = fun x => 3 * x ^ 2 - 2 * x ^ 3 from rfl]
  have e : 6 * t * (1 - t) = 3 * ((2 : ℕ) * t ^ (2 - 1)) - 2 * ((3 : ℕ) * t ^ (3 - 1)) := by
    norm_num
    ring
  rw [e]
  exact h

theorem easeParam_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : easeParam t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  constructor
  · rw [show easeParam t = t ^ 2 * (3 - 2 * t) by rw [easeParam]; ring]
    exact mul_nonneg (sq_nonneg t) (by linarith)
  · have h : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
    rw [easeParam]
    linarith [show (1 - t) ^ 2 * (1 + 2 * t) = 1 - (3 * t ^ 2 - 2 * t ^ 3) by ring]

theorem injOn_easeParam : InjOn easeParam (Icc 0 1) := fun s hs t ht h => by
  by_contra hne
  have h' : (s - t) * (3 * (s + t) - 2 * (s ^ 2 + s * t + t ^ 2)) = 0 := by
    simp only [easeParam] at h
    linear_combination h
  have h'' := (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hne)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne), mul_nonneg hs.1 (sub_nonneg.2 hs.2),
    mul_nonneg ht.1 (sub_nonneg.2 ht.2), mul_nonneg (add_nonneg hs.1 ht.1)
      (show (0 : ℝ) ≤ 2 - s - t by linarith [hs.2, ht.2])]

theorem injOn_easedRect : InjOn easedRect (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  fun _ hp _ hq h => Prod.ext
    (injOn_easeParam hp.1 hq.1 (congrArg (fun y : EuclideanHalfSpace 2 × ℝ => y.1.val 1) h))
    (congrArg (fun y : EuclideanHalfSpace 2 × ℝ => y.2) h)

theorem contMDiffOn_easedRect :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ easedRect
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => (easedRect p).1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    refine Manifold.contMDiffOn_of_model_comp ?_
    have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        (!₂[easeParam p.1 * (1 - easeParam p.1), easeParam p.1] : EuclideanSpace ℝ (Fin 2))) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simp [easeParam]; fun_prop
      · simp [easeParam]; fun_prop
    refine h.contMDiff.contMDiffOn.congr fun p hp => ?_
    change (!₂[max (easeParam p.1 * (1 - easeParam p.1)) 0, easeParam p.1] :
      EuclideanSpace ℝ (Fin 2)) = _
    rw [max_eq_left (mul_nonneg (easeParam_mem hp.1).1 (sub_nonneg.2 (easeParam_mem hp.1).2))]
  exact h1.prodMk (contDiff_snd.contMDiff.contMDiffOn)

/-- The differential along the rectangle, followed by the coordinates `(u, s)`. -/
theorem hasFDerivWithinAt_easedRect_coord (p : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    HasFDerivWithinAt ((fun y : EuclideanHalfSpace 2 × ℝ => (y.1.val 1, y.2)) ∘ easedRect)
      (((6 * p.1 * (1 - p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) S p :=
  (((hasDerivAt_easeParam p.1).comp_hasFDerivAt (h₂ := easeParam) p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).hasFDerivWithinAt

/-- Off the ends the differential along the rectangle is injective. -/
theorem injective_mfderivWithin_easedRect {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) easedRect
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp'
  have hπ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : EuclideanHalfSpace 2 × ℝ => (y.1.val 1, y.2)) (easedRect p) :=
    ((Manifold.mdifferentiableAt_halfSpace_coord 1 _).comp (easedRect p)
      mdifferentiableAt_fst).prodMk_space mdifferentiableAt_snd
  have h1 := mfderiv_comp_mfderivWithin (x := p) hπ
    (contMDiffOn_easedRect.mdifferentiableOn (by simp) p hp') hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,
    (hasFDerivWithinAt_easedRect_coord p _).fderivWithin hu] at h1
  intro v w hvw
  have h2 : (((6 * p.1 * (1 - p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) v =
      (((6 * p.1 * (1 - p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) w := by
    rw [h1]
    exact congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : EuclideanHalfSpace 2 × ℝ => (y.1.val 1, y.2)) (easedRect p)) hvw
  obtain ⟨e1, e2⟩ := Prod.mk.inj h2
  have e1' : (6 * p.1 * (1 - p.1)) * v.1 = (6 * p.1 * (1 - p.1)) * w.1 := e1
  have hne : 6 * p.1 * (1 - p.1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp.1.1.ne') (sub_ne_zero.2 hp.1.2.ne')
  exact Prod.ext (mul_left_cancel₀ hne e1') e2

/-- At the end `t = 0` the derivatives along the first variable of the three coordinates vanish. -/
theorem fderivWithin_easedRect_end :
    fderivWithin ℝ (fun q : ℝ × ℝ => (easedRect q).1.val 0) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (0, 0) (1, 0) = 0 ∧
      fderivWithin ℝ (fun q : ℝ × ℝ => (easedRect q).1.val 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (0, 0) (1, 0) = 0 ∧
      fderivWithin ℝ (fun q : ℝ × ℝ => (easedRect q).2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (0, 0) (1, 0) = 0 := by
  have hp : ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨by simp, by norm_num⟩
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ((0, 0) : ℝ × ℝ) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) _ hp
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0, 0) : ℝ × ℝ))
  have hg := ((hasDerivAt_easeParam 0).comp_hasFDerivAt (h₂ := easeParam) ((0, 0) : ℝ × ℝ) hf)
  have hg0 := ((hasDerivAt_easeParam 0).fun_mul
    ((hasDerivAt_easeParam 0).const_sub 1)).comp_hasFDerivAt (h₂ := fun x => easeParam x *
      (1 - easeParam x)) ((0, 0) : ℝ × ℝ) hf
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (easedRect q).1.val 0 =
        easeParam q.1 * (1 - easeParam q.1) := fun q hq => by
      change max (easeParam q.1 * (1 - easeParam q.1)) 0 = _
      rw [max_eq_left (mul_nonneg (easeParam_mem hq.1).1 (sub_nonneg.2 (easeParam_mem hq.1).2))]
    rw [(hg0.hasFDerivWithinAt.congr e (e _ hp)).fderivWithin hu]
    simp
  · rw [show (fun q : ℝ × ℝ => (easedRect q).1.val 1) = easeParam ∘ Prod.fst from rfl,
      hg.hasFDerivWithinAt.fderivWithin hu]
    simp
  · rw [show (fun q : ℝ × ℝ => (easedRect q).2) = Prod.snd from rfl,
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).hasFDerivWithinAt.fderivWithin hu]
    simp

/-- The eased rectangle meets the boundary of the thickened half-plane exactly in its two ends. -/
theorem easedRect_mem_boundary_iff {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    easedRect p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔
      p.1 = 0 ∨ p.1 = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  have key : (easedRect p).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ p.1 = 0 ∨ p.1 = 1 := by
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff]
    change max (easeParam p.1 * (1 - easeParam p.1)) 0 = 0 ↔ _
    rw [max_eq_left (mul_nonneg (easeParam_mem hp.1).1 (sub_nonneg.2 (easeParam_mem hp.1).2)),
      mul_eq_zero, sub_eq_zero]
    have h0 : easeParam 0 = 0 := by norm_num [easeParam]
    have h1 : easeParam 1 = 1 := by norm_num [easeParam]
    constructor
    · rintro (h | h)
      · exact Or.inl (injOn_easeParam hp.1 (by simp) (h.trans h0.symm))
      · exact Or.inr (injOn_easeParam hp.1 (by simp) (h.symm.trans h1.symm))
    · rintro (h | h)
      · exact Or.inl (h ▸ h0)
      · exact Or.inr (by rw [h, h1])
  exact ⟨fun h => key.1 h.1, fun h => ⟨key.2 h, mem_univ _⟩⟩

end Skein
