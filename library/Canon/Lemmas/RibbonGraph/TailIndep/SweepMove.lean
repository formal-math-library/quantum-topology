/-
Moving the core of a thin cable: the value of the cut along a generic sweep.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepEvent
import Canon.Lemmas.RibbonGraph.TailIndep.RuleOf
import Canon.Lemmas.RibbonGraph.TailIndep.SweepGeneric
import Canon.Lemmas.RibbonGraph.TailIndep.SweepOff

/-!
# The value of the cut along a sweep

The core of a ruled tail of a clear system of tails is moved, between two heights of the ruled
part, to another core, while the rows of the tail are shortened by a small factor at these
heights: the systems of tails of such a sweep are those of
`RibbonGraphB.Diagram.TailSystem.Sweep.system`. For a sweep that is generic with respect to
the static curves of the system, the systems of tails are separated away from finitely many
times, the events, and across an event the cuts keep their value with plugs. So the cuts
along the systems at the two ends of the sweep have the same value with plugs.

## Main results

* `RibbonGraphB.Diagram.TailSystem.Sweep.exists_forall_cutsSameVal_staticCurve`: for a generic
  sweep, with room for the feet of the coupon, and all small squeeze factors, the systems at
  the times `0` and `1` are separated and their cuts have the same value with plugs.
* `RibbonGraphB.Diagram.TailSystem.IsClear.exists_sweep_forall_cutsSameVal`: a core that agrees
  with the core of the tail outside an interval of heights, lies in the open square and misses
  the static set there, is the end of such a sweep.
* `RibbonGraphB.Diagram.TailSystem.IsClear.exists_pos_forall_cutsSameVal_core`: the same result
  for systems of tails with the core and the rows of the tail replaced, without the sweep.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

namespace Diagram

namespace TailSystem

section Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {τ : D.TailSystem} {c : Fin D.graph.coupons}

/-- At the time `0` the system of a sweep is the system of tails with the rows of the tail
shortened. -/
theorem Sweep.isRuleOf_system_zero (S : τ.Sweep c) {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) :
    IsRuleOf τ c S.K S.w S.K (fun z => squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ z • S.w z)
      (S.system μ₀ 0) := by
  refine ⟨fun c' hc' => ?_, ?_, S.system_column μ₀ 0 c, S.system_halfWidth μ₀ 0 c,
    S.system_depth μ₀ 0 c⟩
  · rw [S.system_of_ne μ₀ 0 hc']
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [S.system_chart h0 h1]
    congr 1
    funext z
    exact S.eq_of_nonpos (0, z) le_rfl

/-- At the time `1` the system of a sweep is the system of tails with the core of the tail
replaced by the core at the end of the sweep and the rows shortened. -/
theorem Sweep.isRuleOf_system_one (S : τ.Sweep c) {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ S.bound) :
    IsRuleOf τ c S.K S.w S.K₁ (fun z => squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ z • S.w z)
      (S.system μ₀ 1) := by
  refine ⟨fun c' hc' => ?_, ?_, S.system_column μ₀ 1 c, S.system_halfWidth μ₀ 1 c,
    S.system_depth μ₀ 1 c⟩
  · rw [S.system_of_ne μ₀ 1 hc']
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [S.system_chart h0 h1]
    congr 1
    funext z
    exact S.eq_of_one_le (1, z) le_rfl

end Ends

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The sweep of the core of a thin cable keeps the value of the cut.** Let a sweep of the
tail of the coupon `c` of a clear system of tails be generic with respect to the static curves
of the system. Suppose that the feet of the system lie on the right of the bottom of the
diagram, in the order `σ₁ ++ c :: σ₂` of the coupons, that the points of the bottom and the
feet of the coupons of `σ₁` lie to the left and the feet of the coupons of `σ₂` to the right
of the interval of radius `r` around the middle foot of `c`, where `r` is at least sixteen
half widths of the band of `c`, and that the cores of the sweep move above a height `b` below
the margin of the tail, below which the static set lies in the plane `x = 1 / 2` at a distance
greater than `r` from the middle foot. Then for all small squeeze factors the systems of the
sweep at the times `0` and `1` are separated and their cuts have the same value with plugs. -/
theorem Sweep.exists_forall_cutsSameVal_staticCurve {τ : D.TailSystem}
    {c : Fin D.graph.coupons} (S : τ.Sweep c) (hτ : τ.IsClear)
    (hann : ∀ r, D.graph.annular r = false) {σ₁ σ₂ : List (Fin D.graph.coupons)}
    (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂)) (hrf : τ.IsRightFooted) {r : ℝ}
    (hr16 : 16 * (τ c).halfWidth ≤ r)
    (hAl : ∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' ≤ (τ c).shift + (τ c).column - r)
    (hr : ∀ c' ∈ σ₂, (τ c).shift + (τ c).column + r ≤ τ.footLeft c')
    (hr0 : 0 < (τ c).shift + (τ c).column - r) (hr1 : (τ c).shift + (τ c).column + r < 1)
    (hb : S.b ≤ (τ c).margin)
    (hlow : ∀ P ∈ τ.staticSet c S.z₁, P.2.2 ≤ S.b →
      P.1 = 1 / 2 ∧ r < |P.2.1 - ((τ c).shift + (τ c).column)|)
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁))
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∃ (h₀ : (S.system μ₀ 0).IsSeparated)
      (h₁ : (S.system μ₀ 1).IsSeparated),
      ∀ q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c),
        CutsSameVal hθ q (σ₁ ++ c :: σ₂) (S.system μ₀ 0) (S.system μ₀ 1)
          ((S.system μ₀ 0).bottom h₀) ((S.system μ₀ 1).bottom h₁) :=
  S.exists_forall_cutsSameVal hθ hgen hord hrf hA hB
    (S.exists_forall_isSeparated_system_staticCurve hτ hgen)
    fun _ _ hip cmin => S.cutsSameVal_of_isEvent hθ hτ hann hord hrf hr16 hAl hl hr hr0 hr1 hb
      hlow hgen hip cmin hA

/-- **Moving the core of a thin cable.** Let the tail of the coupon `c` of a clear system of
tails be ruled below the height `t₁` of its chart with the core `K` and the rows `w`, let
`0 < a < b < z₀ < z₁` be heights of the ruled part with `b` below the margin of the tail, and
let `K₁` be a smooth curve of the plane that agrees with `K` outside the heights between `b`
and `z₀`, lies in the open square at these heights, and whose graph over them misses the
static set of the coupon. Suppose that the feet of the system and the static set near the
bottom leave room around the feet of `c`, as in
`RibbonGraphB.Diagram.TailSystem.Sweep.exists_forall_cutsSameVal_staticCurve`. Then there is a
sweep with these data such that for all small squeeze factors its systems at the times `0` and
`1`, the systems of tails with the rows of the tail shortened and with the cores `K` and `K₁`,
are separated and their cuts have the same value with plugs. -/
theorem IsClear.exists_sweep_forall_cutsSameVal {τ : D.TailSystem} (hτ : τ.IsClear)
    (hann : ∀ r, D.graph.annular r = false) {c : Fin D.graph.coupons}
    {σ₁ σ₂ : List (Fin D.graph.coupons)} (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂))
    (hrf : τ.IsRightFooted) {r : ℝ} (hr16 : 16 * (τ c).halfWidth ≤ r)
    (hAl : ∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' ≤ (τ c).shift + (τ c).column - r)
    (hr : ∀ c' ∈ σ₂, (τ c).shift + (τ c).column + r ≤ τ.footLeft c')
    (hr0 : 0 < (τ c).shift + (τ c).column - r) (hr1 : (τ c).shift + (τ c).column + r < 1)
    {t₁ : ℝ} {K w K₁ : ℝ → ℝ × ℝ} (h : (τ c).IsRuled t₁ K w) (hK₁ : ContDiff ℝ ∞ K₁)
    {a b z₀ z₁ : ℝ} (ha : 0 < a) (hab : a < b) (hbz : b < z₀) (hzz : z₀ < z₁)
    (hz₁ : z₁ < t₁ + (τ c).depth) (hout : ∀ z, z ∉ Ioo b z₀ → K₁ z = K z)
    (hsq : ∀ z ∈ Icc b z₀, K₁ z ∈ openSquare)
    (hmiss₁ : ∀ z ∈ Icc b z₀, atHeight (K₁ z) z ∉ τ.staticSet c z₁)
    (hb : b ≤ (τ c).margin)
    (hlow : ∀ P ∈ τ.staticSet c z₁, P.2.2 ≤ b →
      P.1 = 1 / 2 ∧ r < |P.2.1 - ((τ c).shift + (τ c).column)|)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ S : τ.Sweep c, S.t₁ = t₁ ∧ S.K = K ∧ S.w = w ∧ S.K₁ = K₁ ∧ S.a = a ∧ S.b = b ∧
      S.z₀ = z₀ ∧ S.z₁ = z₁ ∧
      ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∃ (h₀ : (S.system μ₀ 0).IsSeparated)
        (h₁ : (S.system μ₀ 1).IsSeparated),
        ∀ q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c),
          CutsSameVal hθ q (σ₁ ++ c :: σ₂) (S.system μ₀ 0) (S.system μ₀ 1)
            ((S.system μ₀ 0).bottom h₀) ((S.system μ₀ 1).bottom h₁) := by
  obtain ⟨S, e1, e2, e3, e4, e5, e6, e7, e8, hgen⟩ :=
    exists_sweep_isGeneric_staticCurve hτ h hK₁ ha hab hbz hzz hz₁ hout hsq hmiss₁
  refine ⟨S, e1, e2, e3, e4, e5, e6, e7, e8, ?_⟩
  rw [← e8] at hgen
  exact S.exists_forall_cutsSameVal_staticCurve hθ hτ hann hord hrf hr16 hAl hl hr hr0 hr1
    (by rw [e6]; exact hb) (by rw [e6, e8]; exact hlow) hgen hA hB

/-- **Moving the core of a thin cable, for systems with a replaced tail.** Under the
hypotheses of `RibbonGraphB.Diagram.TailSystem.IsClear.exists_sweep_forall_cutsSameVal`, for
all small factors `μ₀` there are separated systems of tails with the core and the rows of the
tail of `c` replaced by the core `K`, respectively `K₁`, and the rows shortened by the factor
`μ₀` between the heights `b` and `z₀`, whose cuts have the same value with plugs. -/
theorem IsClear.exists_pos_forall_cutsSameVal_core {τ : D.TailSystem} (hτ : τ.IsClear)
    (hann : ∀ r, D.graph.annular r = false) {c : Fin D.graph.coupons}
    {σ₁ σ₂ : List (Fin D.graph.coupons)} (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂))
    (hrf : τ.IsRightFooted) {r : ℝ} (hr16 : 16 * (τ c).halfWidth ≤ r)
    (hAl : ∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' ≤ (τ c).shift + (τ c).column - r)
    (hr : ∀ c' ∈ σ₂, (τ c).shift + (τ c).column + r ≤ τ.footLeft c')
    (hr0 : 0 < (τ c).shift + (τ c).column - r) (hr1 : (τ c).shift + (τ c).column + r < 1)
    {t₁ : ℝ} {K w K₁ : ℝ → ℝ × ℝ} (h : (τ c).IsRuled t₁ K w) (hK₁ : ContDiff ℝ ∞ K₁)
    {a b z₀ z₁ : ℝ} (ha : 0 < a) (hab : a < b) (hbz : b < z₀) (hzz : z₀ < z₁)
    (hz₁ : z₁ < t₁ + (τ c).depth) (hout : ∀ z, z ∉ Ioo b z₀ → K₁ z = K z)
    (hsq : ∀ z ∈ Icc b z₀, K₁ z ∈ openSquare)
    (hmiss₁ : ∀ z ∈ Icc b z₀, atHeight (K₁ z) z ∉ τ.staticSet c z₁)
    (hb : b ≤ (τ c).margin)
    (hlow : ∀ P ∈ τ.staticSet c z₁, P.2.2 ≤ b →
      P.1 = 1 / 2 ∧ r < |P.2.1 - ((τ c).shift + (τ c).column)|)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∃ (σ₀ σ₁' : D.TailSystem) (h₀ : σ₀.IsSeparated)
      (h₁ : σ₁'.IsSeparated),
      IsRuleOf τ c K w K (fun z => squeezeProfile a b z₀ z₁ μ₀ z • w z) σ₀ ∧
      IsRuleOf τ c K w K₁ (fun z => squeezeProfile a b z₀ z₁ μ₀ z • w z) σ₁' ∧
      ∀ q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c),
        CutsSameVal hθ q (σ₁ ++ c :: σ₂) σ₀ σ₁' (σ₀.bottom h₀) (σ₁'.bottom h₁) := by
  obtain ⟨S, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ε, hε, H⟩ :=
    hτ.exists_sweep_forall_cutsSameVal hθ hann hord hrf hr16 hAl hl hr hr0 hr1 h hK₁ ha hab
      hbz hzz hz₁ hout hsq hmiss₁ hb hlow hA hB
  refine ⟨min ε S.bound, lt_min hε S.bound_pos, fun μ₀ hμ => ?_⟩
  have h1 : μ₀ ≤ S.bound := hμ.2.trans (min_le_right _ _)
  obtain ⟨h₀, h₁, Hq⟩ := H μ₀ ⟨hμ.1, hμ.2.trans (min_le_left _ _)⟩
  exact ⟨S.system μ₀ 0, S.system μ₀ 1, h₀, h₁, S.isRuleOf_system_zero hμ.1 h1,
    S.isRuleOf_system_one hμ.1 h1, Hq⟩

end TailSystem

end Diagram

end RibbonGraphB

end
