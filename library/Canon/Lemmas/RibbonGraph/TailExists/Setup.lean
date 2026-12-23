/-
Constants for the existence of tails: the zone below a base of a plaque, and the bottom collar of
a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Chart
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Constants for the existence of tails

* `RibbonGraphB.TailExists.exists_pos_forall_finite`: finitely many properties of small positive
  numbers hold together.
* `RibbonGraphB.TailExists.exists_zone`: below a point of a surface at which it is an immersion
  with growing height, the column stays, for a short while, an immersed curve with growing height
  near that point, and its horizontal tangent vector keeps its side.
* `RibbonGraphB.TailExists.IsZone`: the conditions on a scale that the construction of a tail
  uses.
* `RibbonGraphB.Diagram.exists_bottom_collar`: near the bottom face a ribbon diagram consists of
  the vertical ribbons over the points of its bottom, and its coupons stay above that collar.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace TailExists

/-- Finitely many properties, each of which holds for all small positive numbers, hold together
for all small positive numbers. -/
theorem exists_pos_forall_finite {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ ε > 0, ∀ ε', 0 < ε' → ε' ≤ ε → P i ε') :
    ∃ ε > 0, ∀ i, ∀ ε', 0 < ε' → ε' ≤ ε → P i ε' := by
  choose ε hε hP using h
  rcases isEmpty_or_nonempty ι with hemp | hne
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
    exact ⟨ε i₀, hε i₀, fun i ε' h0 hle => hP i ε' h0 (hle.trans (hi₀ i))⟩

/-- **The zone below a base.** Let the surface `κ` be an immersion at the point `(x₀, 0)`, with
the height growing along the column `x₀` there. For every small `m > 0`, at the points `(x₀, s)`
with `-6m ≤ s ≤ 0` the height grows along the column, `κ` is an immersion, the horizontal tangent
vector makes an acute angle with its value at `s = 0`, and `κ (x₀, s)` is within `ε` of
`κ (x₀, 0)`. -/
theorem exists_zone {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) {x₀ : ℝ}
    (hinj : Function.Injective (fderiv ℝ κ (x₀, 0)))
    (hup : 0 < (fderiv ℝ κ (x₀, 0) (0, 1)).2.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ > 0, ∀ m, 0 < m → m ≤ m₀ →
      (∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) ∧
      (∀ s ∈ Icc (-(6 * m)) 0, Function.Injective (fderiv ℝ κ (x₀, s))) ∧
      (∀ s ∈ Icc (-(6 * m)) 0,
        0 < (horRuling κ x₀ s).1 * (horRuling κ x₀ 0).1 +
          (horRuling κ x₀ s).2.1 * (horRuling κ x₀ 0).2.1) ∧
      ∀ s ∈ Icc (-(6 * m)) 0, dist (κ (x₀, s)) (κ (x₀, 0)) < ε := by
  have hcol : Continuous fun s : ℝ => κ (x₀, s) := (contDiff_col hκ).continuous
  have hfd : Continuous fun s : ℝ => fderiv ℝ κ (x₀, s) :=
    (hκ.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  have hhc : Continuous fun s : ℝ => (fderiv ℝ κ (x₀, s) (0, 1)).2.2 :=
    continuous_snd.comp (continuous_snd.comp (hfd.clm_apply continuous_const))
  have hW : Continuous (horRuling κ x₀) := (contDiff_horRuling hκ).continuous
  have hW0 : horRuling κ x₀ 0 ≠ 0 := horRuling_ne_zero hinj hup.ne'
  have hacute0 : 0 < (horRuling κ x₀ 0).1 * (horRuling κ x₀ 0).1 +
      (horRuling κ x₀ 0).2.1 * (horRuling κ x₀ 0).2.1 := by
    by_contra hcon
    have k1 := mul_self_nonneg (horRuling κ x₀ 0).1
    have k2 := mul_self_nonneg (horRuling κ x₀ 0).2.1
    have h1 : (horRuling κ x₀ 0).1 = 0 := by
      by_contra hne
      have := mul_self_pos.2 hne
      exact hcon (by linarith)
    have h2 : (horRuling κ x₀ 0).2.1 = 0 := by
      by_contra hne
      have := mul_self_pos.2 hne
      exact hcon (by linarith)
    exact hW0 (Prod.ext h1 (Prod.ext h2 (horRuling_height 0)))
  have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (fderiv ℝ κ (x₀, s) (0, 1)).2.2 :=
    hhc.continuousAt.eventually (Ioi_mem_nhds hup)
  have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), Function.Injective (fderiv ℝ κ (x₀, s)) :=
    hfd.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  have e3 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (horRuling κ x₀ s).1 * (horRuling κ x₀ 0).1 +
      (horRuling κ x₀ s).2.1 * (horRuling κ x₀ 0).2.1 := by
    have hc : Continuous fun s : ℝ => (horRuling κ x₀ s).1 * (horRuling κ x₀ 0).1 +
        (horRuling κ x₀ s).2.1 * (horRuling κ x₀ 0).2.1 :=
      ((continuous_fst.comp hW).mul continuous_const).add
        ((continuous_fst.comp (continuous_snd.comp hW)).mul continuous_const)
    exact hc.continuousAt.eventually (Ioi_mem_nhds hacute0)
  have e4 : ∀ᶠ s in 𝓝 (0 : ℝ), dist (κ (x₀, s)) (κ (x₀, 0)) < ε := by
    have hc : Continuous fun s : ℝ => dist (κ (x₀, s)) (κ (x₀, 0)) := hcol.dist continuous_const
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨η / 12, by positivity, fun m hm hle => ?_⟩
  have hs : ∀ s ∈ Icc (-(6 * m)) 0, dist s 0 < η := by
    intro s hs
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun s h => ?_, fun s h => (hall (hs s h)).2.1, fun s h => (hall (hs s h)).2.2.1,
    fun s h => (hall (hs s h)).2.2.2⟩
  rw [deriv_colHeight (hκ.differentiable (by simp) _)]
  exact (hall (hs s h)).1

/-- The scale `m` is admissible for the column `x₀` of the surface `κ`: at the points `(x₀, s)`
with `-6m ≤ s ≤ 0` the height grows along the column, `κ` is an immersion and the horizontal
tangent vector makes an acute angle with its value at `s = 0`; and the depth of the core is at
least `7m`. -/
structure IsZone (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x₀ m : ℝ) : Prop where
  pos : 0 < m
  up : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s
  inj : ∀ s ∈ Icc (-(6 * m)) 0, Function.Injective (fderiv ℝ κ (x₀, s))
  acute : ∀ s ∈ Icc (-(6 * m)) 0,
    0 < (horRuling κ x₀ s).1 * (horRuling κ x₀ 0).1 +
      (horRuling κ x₀ s).2.1 * (horRuling κ x₀ 0).2.1
  depth : 7 * m ≤ coreDepth κ x₀ m

end TailExists

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B : Boundary C}

/-- **The bottom collar.** There is a positive `δ` such that every point of a ribbon of the
diagram at a height at most `δ` lies over a point of the bottom boundary, and the coupons lie
above the height `δ`. -/
theorem exists_bottom_collar (D : Diagram A B) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ≤ δ →
        ∃ a ∈ A.pts, ((D.strand r s).1, (D.strand r s).2.1) = a.1) ∧
      ∀ c, ∀ q ∈ unitSquare, δ < (D.plaque c q).2.2 := by
  obtain ⟨δ, hδ, hδ', h1, -, -, -, h5⟩ := D.exists_collar
  refine ⟨δ, hδ, hδ', fun r s hs hle => ?_, fun c q hq => ?_⟩
  · have hz : (D.strand r s, ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
        D.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨a, ha, t, -, x, -, y, -, w, hzeq⟩ := h1 _ hz hle
    have hpt : D.strand r s = (a.1.1, a.1.2, t) := congrArg Prod.fst hzeq
    exact ⟨a, ha, by rw [hpt]⟩
  · have hw : (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
        D.figure.2 := ⟨c, rfl⟩
    exact (h5 _ hw ⟨q, hq⟩).1

end Diagram

end RibbonGraphB

end
