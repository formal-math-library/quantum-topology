/-
The coupon of a handle figure over the arc between the poles.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.PoleArc

/-!
# The coupon over the arc between the poles

In the space of the arc between the poles the framing of the strands points along the last
coordinate.  The coupon of the figure has its bottom edge at the height `1/3`, where the first
strand ends, its top edge at the height `2/3`, where the second starts, lies in the plane where
the last coordinate vanishes, and spreads in the first coordinate, across the framing.

## Main results

* `QuantisationTheory.SkeinFunctor.exists_coupon_poleSpace`: a coupon, with its edges' midpoints on
  the arc.
* `QuantisationTheory.SkeinFunctor.coupon_poleSpace_spec`: heights and plane of every coupon.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory OpenPartialHomeomorph Set
open FarTopology.ConformalBlocks FarTopology.PoleDiscs FarTopology.RoundSphere
open RibbonGraphB (unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QuantisationTheory.SkeinFunctor

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {δ : SurfaceDecoration twoSphere} {col : twoSphere.points → C} {kept : Set twoSphere.points}
  {V V' : C} {φ : V ⟶ V'ᘁ}

/-- The square of the coupon before reparametrisation. -/
private def couponSquare (u : unitSquare) : EuclideanHalfSpace (2 + 1) :=
  arcMap poleSpace (poleDisc pos) (poleDisc neg)
    ((1 + (u : ℝ × ℝ).2) / 3, ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I)

/-- Coordinates of the square of the coupon. -/
private theorem couponSquare_apply (u : unitSquare) :
    (couponSquare u).1 1 = (1 + (u : ℝ × ℝ).2) / 3 ∧ (couponSquare u).1 2 = 0 ∧
      ((u : ℝ × ℝ).1 ≠ 1 / 2 → (couponSquare u).1 0 < 2) := by
  obtain ⟨⟨a, b⟩, hu⟩ := u
  have hb : (1 + b) / 3 ≤ 1 := by
    have : b ≤ 1 := (hu.2).2
    linarith
  set w : ℂ := univUnitBall ((a - 1 / 2 : ℝ) • Complex.I) with hw
  have hre : w.re = 0 := by simp [hw, univUnitBall_apply]
  have e : couponSquare ⟨(a, b), hu⟩ = poleSpace ((1 + b) / 3) (poleInverse pos w) := if_pos hb
  rw [e]
  refine ⟨by simp [poleSpace], by simp [poleSpace, poleInverse, polePoint, hre], fun ha => ?_⟩
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 fun h0 => ha (by
    have h1 : ((a - 1 / 2 : ℝ) • Complex.I) = 0 :=
      univUnitBall.injOn (mem_univ _) (mem_univ _) (h0.trans univUnitBall_apply_zero.symm)
    have h2 := congrArg Complex.im h1
    simp at h2
    linarith)
  have h1 := one_add_normSq_pos w
  have : (1 - Complex.normSq w) * (1 + Complex.normSq w)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one h1]
    linarith
  simp [poleSpace, poleInverse, polePoint, pos]
  linarith

/-- **A coupon of the figure**: the middle of its bottom edge is the end of the first strand and
the middle of its top edge the beginning of the second, both on the arc. -/
theorem exists_coupon_poleSpace :
    ∃ w ∈ (handleFigure (δ.decorate col kept) poleSpace (poleDisc pos) (poleDisc neg) φ).2,
      w.2 = Arrow.mk φ ∧ ∀ u : unitSquare, (u : ℝ × ℝ).1 = 1 / 2 →
        ((u : ℝ × ℝ).2 = 0 → w.1 u = poleSpace (1 / 3) (poleDisc pos 0)) ∧
        ((u : ℝ × ℝ).2 = 1 → w.1 u = poleSpace (2 / 3) (poleDisc pos 0)) := by
  refine ⟨(couponSquare, Arrow.mk φ), ⟨rfl, Homeomorph.refl _, fun _ => rfl,
    fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩, rfl, fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  all_goals
    show couponSquare u = _
    simp only [couponSquare, arcMap, hu, h]
    norm_num

/-- **Every coupon of the figure**: its bottom edge has the height `1/3` and its top edge `2/3`,
it lies where the coordinate of the framing vanishes, and its bottom edge leaves the arc. -/
theorem coupon_poleSpace_spec {w : (unitSquare → EuclideanHalfSpace (2 + 1)) × Arrow C}
    (hw : w ∈ (handleFigure (δ.decorate col kept) poleSpace (poleDisc pos) (poleDisc neg) φ).2) :
    (∀ u : unitSquare, ((u : ℝ × ℝ).2 = 0 → (w.1 u).1 1 = 1 / 3) ∧
      ((u : ℝ × ℝ).2 = 1 → (w.1 u).1 1 = 2 / 3) ∧ (w.1 u).1 2 = 0) ∧
      ∃ u : unitSquare, (u : ℝ × ℝ).2 = 0 ∧ (w.1 u).1 0 < 2 := by
  obtain ⟨-, ρ, hρ, hedge, -⟩ := hw
  have he : ∀ u, w.1 u = couponSquare (ρ u) := hρ
  refine ⟨fun u => ⟨fun h => ?_, fun h => ?_, ?_⟩, ?_⟩
  · rw [he, (couponSquare_apply _).1, (hedge u).1.2 h, add_zero]
  · rw [he, (couponSquare_apply _).1, (hedge u).2.2 h]
    norm_num
  · rw [he]
    exact (couponSquare_apply _).2.1
  · let c : unitSquare := ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one,
      left_mem_Icc.2 zero_le_one⟩⟩
    refine ⟨ρ.symm c, (hedge _).1.1 (by rw [ρ.apply_symm_apply]), ?_⟩
    rw [he, ρ.apply_symm_apply]
    exact (couponSquare_apply c).2.2 (by norm_num)

end QuantisationTheory.SkeinFunctor

end
