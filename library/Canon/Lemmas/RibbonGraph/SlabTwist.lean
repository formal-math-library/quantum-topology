/-
Half twists of the slab.
-/
import Canon.Lemmas.RibbonGraph.SlabTangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Twists of the slab

The twist by the time `t` turns the horizontal plane of height `u` by the angle `π t u`.  At the
time `1` it fixes the bottom plane pointwise and turns the top plane by a half turn.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

/-- The rotation of space by the angle `π t` times the height, about the vertical axis. -/
def spaceTwist (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (Real.pi * t * p.2.2) * p.1 - Real.sin (Real.pi * t * p.2.2) * p.2.1,
    Real.sin (Real.pi * t * p.2.2) * p.1 + Real.cos (Real.pi * t * p.2.2) * p.2.1, p.2.2)

/-- The twist of the slab by the time `t`. -/
def slabTwist (t : ℝ) (x : SlabSpace) : SlabSpace :=
  slabClamp (spaceTwist t x)

/-- The twist of space is smooth in time and position. -/
theorem contDiff_spaceTwist :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => spaceTwist q.1 q.2 := by
  unfold spaceTwist
  fun_prop

/-- The twist by `-t` undoes the twist by `t`. -/
theorem spaceTwist_neg (t : ℝ) (p : ℝ × ℝ × ℝ) : spaceTwist (-t) (spaceTwist t p) = p := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * t * p.2.2)
  simp only [spaceTwist, mul_neg, neg_mul, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · linear_combination p.1 * h
  · linear_combination p.2.1 * h

/-- The twist of the slab, as a point of space. -/
theorem coe_slabTwist (t : ℝ) (x : SlabSpace) : (slabTwist t x : ℝ × ℝ × ℝ) = spaceTwist t x :=
  coe_slabClamp_of_mem x.2

/-- The twist by `0` is the identity. -/
theorem slabTwist_zero (x : SlabSpace) : slabTwist 0 x = x :=
  Subtype.ext (by rw [coe_slabTwist]; simp [spaceTwist])

/-- The twist of the slab is smooth in time and position. -/
theorem contMDiff_slabTwist :
    ContMDiff (𝓘(ℝ, ℝ).prod slabModel) slabModel ∞ fun q : ℝ × SlabSpace => slabTwist q.1 q.2 := by
  have hv : ContMDiff slabModel 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (slabModel : SlabSpace → ℝ × ℝ × ℝ) := by
    exact slabModel.contMDiff
  have h : ContMDiff (𝓘(ℝ, ℝ).prod slabModel) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
      fun q : ℝ × SlabSpace => (q.1, slabModel q.2) :=
    contMDiff_fst.prodMk_space (hv.comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod slabModel) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × SlabSpace => spaceTwist q.1 (slabModel q.2) :=
    ContMDiff.comp (g := fun q : ℝ × ℝ × ℝ × ℝ => spaceTwist q.1 q.2)
      (f := fun q : ℝ × SlabSpace => (q.1, slabModel q.2))
      contDiff_spaceTwist.contMDiff h
  exact contMDiffOn_slabClamp.comp_contMDiff h2 fun q => q.2.2

/-- The twist by a fixed time is smooth. -/
theorem contMDiff_slabTwist_apply (t : ℝ) : ContMDiff slabModel slabModel ∞ (slabTwist t) :=
  ContMDiff.comp (g := fun q : ℝ × SlabSpace => slabTwist q.1 q.2)
    (f := fun x : SlabSpace => (t, x)) contMDiff_slabTwist
    ((contMDiff_const (c := t)).prodMk contMDiff_id)

/-- The twist by a fixed time, as a diffeomorphism. -/
def slabTwistDiffeomorph (t : ℝ) : SlabSpace ≃ₘ^∞⟮slabModel, slabModel⟯ SlabSpace where
  toFun := slabTwist t
  invFun := slabTwist (-t)
  left_inv x := Subtype.ext (by rw [coe_slabTwist, coe_slabTwist, spaceTwist_neg])
  right_inv x := Subtype.ext (by
    rw [coe_slabTwist, coe_slabTwist]
    simpa using spaceTwist_neg (-t) (x : ℝ × ℝ × ℝ))
  contMDiff_toFun := contMDiff_slabTwist_apply t
  contMDiff_invFun := contMDiff_slabTwist_apply (-t)

/-- The differential of a twist carries the velocity of a curve of the slab to the velocity of
the twisted curve. -/
theorem mfderiv_slabTwist_curve (t : ℝ) {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, (c u).2.2 ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    mfderiv slabModel slabModel (slabTwist t) (slabClamp (c u)) (deriv c u) =
      deriv (fun u => spaceTwist t (c u)) u := by
  have hud : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) u :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 ((uniqueDiffOn_Icc zero_lt_one) u hu)
  have hcd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) slabModel (fun u => slabClamp (c u)) (Icc 0 1) u :=
    ((contMDiffOn_slabCurve hc hh).mdifferentiableOn (by simp)) u hu
  have htd : MDifferentiableAt slabModel slabModel (slabTwist t) (slabClamp (c u)) :=
    ((contMDiff_slabTwist_apply t).mdifferentiable (by simp)) _
  have e := mfderiv_comp_mfderivWithin u htd hcd hud
  have h2 : ContDiff ℝ ∞ fun u => spaceTwist t (c u) :=
    ContDiff.comp (g := fun q : ℝ × ℝ × ℝ × ℝ => spaceTwist q.1 q.2)
      (f := fun u => (t, c u)) contDiff_spaceTwist (contDiff_const.prodMk hc)
  have he : ∀ v ∈ Icc (0 : ℝ) 1,
      (slabTwist t ∘ fun u => slabClamp (c u)) v = slabClamp (spaceTwist t (c v)) := fun v hv => by
    show slabClamp (spaceTwist t (slabClamp (c v) : ℝ × ℝ × ℝ)) = _
    rw [coe_slabClamp_of_mem (hh v hv)]
  have e1 := congrArg (fun A => A (1 : ℝ)) e
  rw [mfderivWithin_congr he (he u hu)] at e1
  refine ((congrArg (mfderiv slabModel slabModel (slabTwist t) (slabClamp (c u)))
    (mfderivWithin_slabCurve hc hh hu)).symm.trans e1.symm).trans ?_
  exact mfderivWithin_slabCurve h2 (fun v hv => hh v hv) hu

end RibbonGraphB
