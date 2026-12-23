/-
The closed unit interval wrapped once around the circle.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Surface.TorusOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.Basic

/-!
# The interval wrapped around the circle

The map `t ↦ exp (2 π i t)` wraps the closed unit interval once around the circle,
counterclockwise.  It glues the two end points of the interval to each other and does nothing
else: it is a smooth quotient map, a local diffeomorphism which preserves the standard
orientations, and two different points have the same image only if they are the two end
points.  The interval is compact, so this is a gluing of a surface-like manifold which is not a
punctured bordered surface; the file collects the facts about the map that such a test needs.

## Main definitions and statements

* `Surface.intervalCircle`: the map `t ↦ exp (2 π i t)` from `Set.Icc 0 1` to the circle.
* `Surface.bot_mem_boundary_Icc`, `Surface.top_mem_boundary_Icc`,
  `Surface.connectedComponentIn_boundary_Icc_bot`,
  `Surface.connectedComponentIn_boundary_Icc_top`: the end points of the interval are boundary
  points, and each is a connected component of the boundary.
* `Manifold.Orientation.preserves_subtypeVal_Icc`: the inclusion of the interval into the real
  line preserves orientation at every point, the right end point included.
* `Surface.contMDiff_intervalCircle`, `Surface.preserves_intervalCircle`,
  `Surface.isQuotientMap_intervalCircle`: the map is smooth, preserves orientation and is a
  quotient map.
* `Surface.intervalCircle_bot_eq_top`, `Surface.intervalCircle_eq_iff`,
  `Surface.injOn_intervalCircle_bot`, `Surface.injOn_intervalCircle_top`,
  `Surface.image_intervalCircle_bot_eq_top`: its fibres.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Manifold

/-- The inclusion of the unit interval into the real line preserves orientation at every point,
the right end point included: there the preferred chart of the interval reverses the parameter,
and the standard orientation of the interval is the opposite of that of the model line. -/
theorem Orientation.preserves_subtypeVal_Icc :
    (Orientation.icc 0 1).Preserves lineOrientation (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
  intro z
  by_cases hz : (z : ℝ) < 1
  · exact Orientation.preservesAt_subtypeVal_icc hz
  · have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have hn' : finrank ℝ ℝ = 1 := finrank_self ℝ
    have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = -1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    have key : (-Orientation.icc 0 1).PreservesAt (-lineOrientation)
        (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z := by
      refine Orientation.preservesAt_neg_of_basis_det_neg hn hn'
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ) ?_ rfl ?_
      · rw [Orientation.neg_toFun]
        exact (congrArg Neg.neg (if_neg hz)).trans (_root_.neg_neg Orientation.line)
      · rw [(hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 hz)).mfderiv]
        exact hdet.symm ▸ neg_one_lt_zero
    exact Orientation.preservesAt_neg_neg_iff.1 key

end Manifold

namespace Surface

/-- The closed unit interval wrapped once around the circle, counterclockwise: the map
`t ↦ exp (2 π i t)`. -/
def intervalCircle (t : Icc (0 : ℝ) 1) : Circle :=
  Circle.exp (2 * Real.pi * (t : ℝ))

/-- The value of the wrapping map. -/
theorem intervalCircle_apply (t : Icc (0 : ℝ) 1) :
    intervalCircle t = Circle.exp (2 * Real.pi * (t : ℝ)) :=
  rfl

/-! ### The boundary of the interval -/

/-- The left end point of the unit interval is a boundary point. -/
theorem bot_mem_boundary_Icc : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) :=
  Icc_isBoundaryPoint_bot

/-- The right end point of the unit interval is a boundary point. -/
theorem top_mem_boundary_Icc : (⊤ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) :=
  Icc_isBoundaryPoint_top

/-- A preconnected set of end points of the unit interval does not contain both of them. -/
theorem not_bot_mem_and_top_mem_of_isPreconnected {s : Set (Icc (0 : ℝ) 1)}
    (hs : IsPreconnected s) (hsub : s ⊆ {⊥, ⊤}) : ¬ ((⊥ : Icc (0 : ℝ) 1) ∈ s ∧ ⊤ ∈ s) := by
  rintro ⟨hb, ht⟩
  have hu : IsOpen {z : Icc (0 : ℝ) 1 | (z : ℝ) < 1 / 2} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hv : IsOpen {z : Icc (0 : ℝ) 1 | 1 / 2 < (z : ℝ)} :=
    isOpen_lt continuous_const continuous_subtype_val
  have hcov : s ⊆ {z : Icc (0 : ℝ) 1 | (z : ℝ) < 1 / 2} ∪ {z | 1 / 2 < (z : ℝ)} := by
    intro z hz
    rcases hsub hz with rfl | rfl
    · left
      show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 / 2
      rw [Icc.coe_bot]
      norm_num
    · right
      show 1 / 2 < ((⊤ : Icc (0 : ℝ) 1) : ℝ)
      rw [Icc.coe_top]
      norm_num
  have hbot : ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 / 2 := by
    rw [Icc.coe_bot]
    norm_num
  have htop : 1 / 2 < ((⊤ : Icc (0 : ℝ) 1) : ℝ) := by
    rw [Icc.coe_top]
    norm_num
  obtain ⟨z, -, hz1, hz2⟩ := hs _ _ hu hv hcov ⟨⊥, hb, hbot⟩ ⟨⊤, ht, htop⟩
  exact lt_irrefl _ (lt_trans (show (z : ℝ) < 1 / 2 from hz1) hz2)

/-- The left end point of the unit interval is a connected component of its boundary. -/
theorem connectedComponentIn_boundary_Icc_bot :
    connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) (⊥ : Icc (0 : ℝ) 1) = {⊥} := by
  have hmem := bot_mem_boundary_Icc
  apply Subset.antisymm
  · intro z hz
    have hz' : z ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := by
      rw [← boundary_Icc]
      exact connectedComponentIn_subset _ _ hz
    rcases hz' with rfl | rfl
    · exact mem_singleton _
    · exfalso
      refine not_bot_mem_and_top_mem_of_isPreconnected isPreconnected_connectedComponentIn ?_
        ⟨mem_connectedComponentIn hmem, hz⟩
      rw [← boundary_Icc]
      exact connectedComponentIn_subset _ _
  · rw [singleton_subset_iff]
    exact mem_connectedComponentIn hmem

/-- The right end point of the unit interval is a connected component of its boundary. -/
theorem connectedComponentIn_boundary_Icc_top :
    connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) (⊤ : Icc (0 : ℝ) 1) = {⊤} := by
  have hmem := top_mem_boundary_Icc
  apply Subset.antisymm
  · intro z hz
    have hz' : z ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := by
      rw [← boundary_Icc]
      exact connectedComponentIn_subset _ _ hz
    rcases hz' with rfl | rfl
    · exfalso
      refine not_bot_mem_and_top_mem_of_isPreconnected isPreconnected_connectedComponentIn ?_
        ⟨hz, mem_connectedComponentIn hmem⟩
      rw [← boundary_Icc]
      exact connectedComponentIn_subset _ _
    · exact mem_singleton _
  · rw [singleton_subset_iff]
    exact mem_connectedComponentIn hmem

/-- The two end points of the unit interval are different. -/
theorem bot_ne_top_Icc : ({⊥} : Set (Icc (0 : ℝ) 1)) ≠ {⊤} := by
  intro h
  have h1 : (⊥ : Icc (0 : ℝ) 1) = ⊤ := singleton_eq_singleton_iff.1 h
  have h2 := congrArg (Subtype.val : Icc (0 : ℝ) 1 → ℝ) h1
  rw [Icc.coe_bot, Icc.coe_top] at h2
  exact zero_ne_one h2

/-! ### Smoothness and orientation -/

/-- The wrapping map is smooth. -/
theorem contMDiff_intervalCircle : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ intervalCircle := by
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) :=
    contMDiff_subtypeVal_Icc
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => 2 * Real.pi * s) :=
    (contDiff_const.mul contDiff_id).contMDiff
  exact (contMDiff_circleExp.comp h2).comp h1

/-- The wrapping map preserves orientation, from the standard orientation of the interval to the
counterclockwise orientation of the circle, at every point, the two end points included. -/
theorem preserves_intervalCircle :
    (Manifold.Orientation.icc 0 1).Preserves circleOrientation intervalCircle := by
  intro z
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) :=
    contMDiff_subtypeVal_Icc
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => 2 * Real.pi * s) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have h3 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the scaling by `2 π` preserves the orientation of the line
  have hscale : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
      (fun s : ℝ => 2 * Real.pi * s) (z : ℝ) := by
    refine Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl ?_
    have hd : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) (z : ℝ) := by
      simpa using (hasDerivAt_id (z : ℝ)).const_mul (2 * Real.pi)
    rw [hd.deriv]
    positivity
  have hval := Manifold.Orientation.preserves_subtypeVal_Icc z
  have hexp : Manifold.lineOrientation.PreservesAt circleOrientation Circle.exp
      (2 * Real.pi * (z : ℝ)) := preserves_circleExp _
  have hcomp1 : (Manifold.Orientation.icc 0 1).PreservesAt Manifold.lineOrientation
      ((fun s : ℝ => 2 * Real.pi * s) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) z :=
    Manifold.Orientation.PreservesAt.comp hscale hval (h2.mdifferentiableAt hne)
      (h1.mdifferentiableAt hne)
  exact Manifold.Orientation.PreservesAt.comp (g := Circle.exp)
    (f := (fun s : ℝ => 2 * Real.pi * s) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) hexp hcomp1
    (h3.mdifferentiableAt hne) ((h2.comp h1).mdifferentiableAt hne)

/-! ### The fibres -/

/-- The wrapping map sends the two end points of the interval to the same point. -/
theorem intervalCircle_bot_eq_top :
    intervalCircle (⊥ : Icc (0 : ℝ) 1) = intervalCircle ⊤ := by
  rw [intervalCircle_apply, intervalCircle_apply, Icc.coe_bot, Icc.coe_top, mul_zero, mul_one,
    Circle.exp_zero, Circle.exp_two_pi]

/-- Two points of the interval have the same image under the wrapping map only if they are
equal or are the two end points. -/
theorem eq_or_of_intervalCircle_eq {s t : Icc (0 : ℝ) 1} (h : intervalCircle s = intervalCircle t) :
    s = t ∨ (s = ⊥ ∧ t = ⊤) ∨ (s = ⊤ ∧ t = ⊥) := by
  rw [intervalCircle_apply, intervalCircle_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hst : (s : ℝ) = (t : ℝ) + m := by
    have : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * ((t : ℝ) + m) := by
      rw [hm]
      ring
    exact mul_left_cancel₀ hpi.ne' this
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hm1 : (m : ℝ) ≤ 1 := by linarith
  have hm2 : (-1 : ℝ) ≤ m := by linarith
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  have hm2' : -1 ≤ m := by exact_mod_cast hm2
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right
    left
    have e : (s : ℝ) = (t : ℝ) - 1 := by
      rw [hst]
      push_cast
      exact rfl
    constructor
    · apply Subtype.ext
      rw [Icc.coe_bot]
      exact le_antisymm (e.trans_le (sub_nonpos.2 ht1)) hs0
    · apply Subtype.ext
      rw [Icc.coe_top]
      exact sub_eq_zero.1 (le_antisymm (sub_nonpos.2 ht1) (hs0.trans e.le))
  · left
    apply Subtype.ext
    rw [hst]
    simp
  · right
    right
    have e : (s : ℝ) = (t : ℝ) + 1 := by
      rw [hst]
      push_cast
      exact rfl
    constructor
    · apply Subtype.ext
      rw [Icc.coe_top]
      exact le_antisymm hs1 ((le_add_of_nonneg_left ht0).trans_eq e.symm)
    · apply Subtype.ext
      rw [Icc.coe_bot]
      linarith

/-- Two points of the interval have the same image under the wrapping map exactly when they are
equal or are the two end points. -/
theorem intervalCircle_eq_iff {s t : Icc (0 : ℝ) 1} :
    intervalCircle s = intervalCircle t ↔ s = t ∨ (s = ⊥ ∧ t = ⊤) ∨ (s = ⊤ ∧ t = ⊥) := by
  refine ⟨eq_or_of_intervalCircle_eq, ?_⟩
  rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · exact intervalCircle_bot_eq_top
  · exact intervalCircle_bot_eq_top.symm

/-- The wrapping map is injective on the left end point. -/
theorem injOn_intervalCircle_bot : InjOn intervalCircle ({⊥} : Set (Icc (0 : ℝ) 1)) :=
  injOn_singleton _ _

/-- The wrapping map is injective on the right end point. -/
theorem injOn_intervalCircle_top : InjOn intervalCircle ({⊤} : Set (Icc (0 : ℝ) 1)) :=
  injOn_singleton _ _

/-- The two end points of the interval have the same image. -/
theorem image_intervalCircle_bot_eq_top :
    intervalCircle '' ({⊥} : Set (Icc (0 : ℝ) 1)) = intervalCircle '' {⊤} := by
  rw [image_singleton, image_singleton, intervalCircle_bot_eq_top]

/-! ### The quotient map -/

/-- The wrapping map is continuous. -/
theorem continuous_intervalCircle : Continuous intervalCircle :=
  contMDiff_intervalCircle.continuous

/-- The wrapping map is onto the circle. -/
theorem surjective_intervalCircle : Function.Surjective intervalCircle := by
  intro w
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have harg1 : -Real.pi < Complex.arg (w : ℂ) := Complex.neg_pi_lt_arg _
  have harg2 : Complex.arg (w : ℂ) ≤ Real.pi := Complex.arg_le_pi _
  by_cases h0 : 0 ≤ Complex.arg (w : ℂ)
  · refine ⟨⟨Complex.arg (w : ℂ) / (2 * Real.pi), div_nonneg h0 hpi.le, ?_⟩, ?_⟩
    · rw [div_le_one hpi]
      linarith [Real.pi_pos]
    · rw [intervalCircle_apply]
      show Circle.exp (2 * Real.pi * (Complex.arg (w : ℂ) / (2 * Real.pi))) = w
      rw [mul_div_cancel₀ _ hpi.ne']
      exact Circle.exp_arg w
  · have h0' : Complex.arg (w : ℂ) < 0 := not_le.1 h0
    refine ⟨⟨Complex.arg (w : ℂ) / (2 * Real.pi) + 1, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ Complex.arg (w : ℂ) / (2 * Real.pi) := by
        rw [le_div_iff₀ hpi]
        linarith [Real.pi_pos]
      exact neg_le_iff_add_nonneg.1 this
    · have : Complex.arg (w : ℂ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos h0' hpi
      exact add_le_of_nonpos_of_le this.le (by norm_num)
    · rw [intervalCircle_apply]
      show Circle.exp (2 * Real.pi * (Complex.arg (w : ℂ) / (2 * Real.pi) + 1)) = w
      rw [mul_add, mul_div_cancel₀ _ hpi.ne', mul_one, Circle.exp_add_two_pi]
      exact Circle.exp_arg w

/-- The wrapping map is a quotient map: the circle is the interval with its two end points
glued. -/
theorem isQuotientMap_intervalCircle : Topology.IsQuotientMap intervalCircle :=
  continuous_intervalCircle.isClosedMap.isQuotientMap continuous_intervalCircle
    surjective_intervalCircle

end Surface
