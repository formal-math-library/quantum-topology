/-
The bridge of a mark: the curve across the square of a mark that joins the two spliced legs.
-/
import Canon.Lemmas.RibbonGraph.Tail.Near

/-!
# The bridge of a mark

Let `ℓ₀` and `ℓ₁` be the legs of a coupon with one leg on each base, as for a mark, in a diagram
with a system of tails. When the diagram is cut along the tails, the two ribbons of the legs are
spliced, near the bases, with the continuations of the legs, which start as the vertical lines
of the chart of the tail through the points of attachment. The *bridge* is the curve that
starts as the spliced leg at the bottom base, crosses the square inside the chart from the one
vertical line to the other, and ends as the spliced leg at the top base, run backwards. It is
parametrised by the height in the chart.

The ribbons of a diagram, as a subset of space with its structure, are described by the jets
of framed curves; the statements that compare diagrams cut along tails are inclusions of sets
of jets.

## Main definitions

* `RibbonGraphB.jetSet`: the jets of a framed curve at a parameter.
* `RibbonGraphB.chordCol`: the first coordinate of the path across the unit square.
* `RibbonGraphB.Diagram.TailSystem.bridge`, `bridgeFrame`: the bridge and its framing.
* `RibbonGraphB.Diagram.TailSystem.bridgeJets`: the jets of the bridge, directed as the ribbon
  of the bottom leg and with its colour.

## Main statements

* `RibbonGraphB.jetSet_subset_of_comp`: the jets of a reparametrised curve.
* `RibbonGraphB.Diagram.TailSystem.bridge_of_mem`, `bridgeFrame_of_mem`: between the splices
  the bridge is the path across the square in the chart, framed by the normal of the chart.
* `RibbonGraphB.Diagram.TailSystem.bridge_of_le`, `bridge_of_ge`, `bridgeFrame_of_le`,
  `bridgeFrame_of_ge`: near the two bases the bridge is the spliced curve of the leg, with its
  framing.
* `RibbonGraphB.Diagram.TailSystem.contDiff_bridge`, `contDiff_bridgeFrame`: smoothness.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- The jets of a framed curve at the parameter `s`, for the sense `ε` and the colour `X`: the
point of the curve, the positive multiples of `ε` times its velocity, the positive multiples of
its framing vector up to multiples of the velocity, and the colour. -/
def jetSet (γ ν : ℝ → ℝ × ℝ × ℝ) (ε : ℝ) (X : C) (s : ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (γ s, (a * ε) • deriv γ s, b • ν s + c • deriv γ s, X)}

/-- The first coordinate, at the height `η`, of the path across the unit square from the point
`x₀` of the bottom base to the point `x₁` of the top base that is vertical near the bases. -/
def chordCol (x₀ x₁ η : ℝ) : ℝ :=
  x₀ + (x₁ - x₀) * smoothStep (1 / 3) (2 / 3) η

/-- The first coordinate of the path across the unit square is a smooth function of the height. -/
theorem contDiff_chordCol (x₀ x₁ : ℝ) : ContDiff ℝ ∞ (chordCol x₀ x₁) :=
  contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))

/-- Up to the height `1 / 3` the path across the unit square is vertical over the point `x₀`. -/
theorem chordCol_of_le {x₀ x₁ η : ℝ} (h : η ≤ 1 / 3) : chordCol x₀ x₁ η = x₀ := by
  rw [chordCol, smoothStep_of_le (by norm_num) h, mul_zero, add_zero]

/-- From the height `2 / 3` the path across the unit square is vertical over the point `x₁`. -/
theorem chordCol_of_ge {x₀ x₁ η : ℝ} (h : 2 / 3 ≤ η) : chordCol x₀ x₁ η = x₁ := by
  rw [chordCol, smoothStep_of_ge (by norm_num) h, mul_one]
  ring

/-- **The jets of a reparametrised curve.** If near the parameter `s` the framed curve `γ₁` is
the curve `γ₂` run through the change of parameter `φ`, with the framing of `γ₂` at `s`, and the
derivative `m` of `φ` at `s` turns the sense `ε₁` into a positive multiple of the sense `ε₂`,
then the jets of `γ₁` at `s` are jets of `γ₂` at `φ s`. -/
theorem jetSet_subset_of_comp {γ₁ γ₂ ν₁ ν₂ : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ} {s m a₀ ε₁ ε₂ : ℝ}
    {X : C} (hev : γ₁ =ᶠ[𝓝 s] fun t => γ₂ (φ t)) (hφ : HasDerivAt φ m s)
    (hγ₂ : DifferentiableAt ℝ γ₂ (φ s)) (hν : ν₁ s = ν₂ (φ s)) (ha₀ : 0 < a₀)
    (hε : ε₁ * m = a₀ * ε₂) : jetSet γ₁ ν₁ ε₁ X s ⊆ jetSet γ₂ ν₂ ε₂ X (φ s) := by
  have hd : deriv γ₁ s = m • deriv γ₂ (φ s) := by
    rw [hev.deriv_eq]
    exact (hγ₂.hasDerivAt.scomp s hφ).deriv
  rintro z ⟨a, ha, b, hb, c, rfl⟩
  refine ⟨a * a₀, mul_pos ha ha₀, b, hb, c * m, ?_⟩
  rw [hev.eq_of_nhds, hd, hν, smul_smul, smul_smul]
  congr 3
  rw [mul_assoc, hε]
  ring

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The ribbons of a diagram, as a subset of space with its structure, are the jets of its
ribbons. -/
theorem mem_figure_fst_iff (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ D.figure.1 ↔ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
      z ∈ jetSet (D.strand r) (D.framing r) (outward (D.graph.dir r)) (D.colouring.ribbon r) s :=
  Iff.rfl

namespace TailSystem

variable {D : Diagram A B} (τ : D.TailSystem)

/-- **The bridge** of the legs `ℓ₀` and `ℓ₁` of a coupon, for the splicing width `δ`, at the
height `η` of the chart of the tail of the coupon: the point of the path `chordCol` across the
square, corrected near the bottom base to the spliced curve of `ℓ₀` and near the top base to the
spliced curve of `ℓ₁`. -/
def bridge (δ : ℝ) (ℓ₀ ℓ₁ : D.graph.Leg) (η : ℝ) : ℝ × ℝ × ℝ :=
  (τ ℓ₀.coupon).chart (chordCol (D.legX ℓ₀) (D.legX ℓ₁) η, η) +
    (1 - smoothStep δ (2 * δ) (η / τ.legSpeed ℓ₀)) •
      (D.legPath ℓ₀ (η / τ.legSpeed ℓ₀) - (τ ℓ₀.coupon).chart (D.legX ℓ₀, η)) +
    (1 - smoothStep δ (2 * δ) ((1 - η) / τ.legSpeed ℓ₁)) •
      (D.legPath ℓ₁ ((1 - η) / τ.legSpeed ℓ₁) - (τ ℓ₀.coupon).chart (D.legX ℓ₁, η))

/-- The framing of the bridge: the normal vector of the chart along the path across the
square, corrected near the bases to the framings of the spliced curves of the two legs. -/
def bridgeFrame (δ : ℝ) (ℓ₀ ℓ₁ : D.graph.Leg) (η : ℝ) : ℝ × ℝ × ℝ :=
  chartNormal (τ ℓ₀.coupon).chart (chordCol (D.legX ℓ₀) (D.legX ℓ₁) η, η) +
    (1 - smoothStep δ (2 * δ) (η / τ.legSpeed ℓ₀)) •
      (D.legFramePath ℓ₀ (η / τ.legSpeed ℓ₀) - chartNormal (τ ℓ₀.coupon).chart (D.legX ℓ₀, η)) +
    (1 - smoothStep δ (2 * δ) ((1 - η) / τ.legSpeed ℓ₁)) •
      (D.legFramePath ℓ₁ ((1 - η) / τ.legSpeed ℓ₁) -
        chartNormal (τ ℓ₀.coupon).chart (D.legX ℓ₁, η))

/-- **The jets of the bridge** at the height `η`: the bridge is directed upwards exactly if the
ribbon of the bottom leg `ℓ₀` is directed towards the coupon, and it has the colour of that
ribbon. -/
def bridgeJets (δ : ℝ) (ℓ₀ ℓ₁ : D.graph.Leg) (η : ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  jetSet (τ.bridge δ ℓ₀ ℓ₁) (τ.bridgeFrame δ ℓ₀ ℓ₁)
    (outward (D.graph.dir (D.graph.legEnd ℓ₀).1 == (D.graph.legEnd ℓ₀).2))
    (D.colouring.ribbon (D.graph.legEnd ℓ₀).1) η

variable {δ : ℝ}

/-- Away from the two bases, the first correction of the bridge has died out. -/
theorem smoothStep_div_legSpeed_of_le (hδ : 0 < δ) (ℓ : D.graph.Leg) {x : ℝ}
    (hx : 2 * δ * τ.legSpeed ℓ ≤ x) : smoothStep δ (2 * δ) (x / τ.legSpeed ℓ) = 1 :=
  smoothStep_of_ge (by linarith) ((le_div_iff₀ (τ.legSpeed_pos ℓ)).2 hx)

/-- **The bridge between the splices** is the path across the square in the chart of the
tail. -/
theorem bridge_of_mem (hδ : 0 < δ) (ℓ₀ ℓ₁ : D.graph.Leg) {η : ℝ}
    (hη : η ∈ Icc (2 * δ * τ.legSpeed ℓ₀) (1 - 2 * δ * τ.legSpeed ℓ₁)) :
    τ.bridge δ ℓ₀ ℓ₁ η = (τ ℓ₀.coupon).chart (chordCol (D.legX ℓ₀) (D.legX ℓ₁) η, η) := by
  rw [bridge, τ.smoothStep_div_legSpeed_of_le hδ ℓ₀ hη.1,
    τ.smoothStep_div_legSpeed_of_le hδ ℓ₁ (by linarith [hη.2]), sub_self, zero_smul, zero_smul,
    add_zero, add_zero]

/-- The framing of the bridge between the splices is the normal vector of the chart of the tail
along the path across the square. -/
theorem bridgeFrame_of_mem (hδ : 0 < δ) (ℓ₀ ℓ₁ : D.graph.Leg) {η : ℝ}
    (hη : η ∈ Icc (2 * δ * τ.legSpeed ℓ₀) (1 - 2 * δ * τ.legSpeed ℓ₁)) :
    τ.bridgeFrame δ ℓ₀ ℓ₁ η =
      chartNormal (τ ℓ₀.coupon).chart (chordCol (D.legX ℓ₀) (D.legX ℓ₁) η, η) := by
  rw [bridgeFrame, τ.smoothStep_div_legSpeed_of_le hδ ℓ₀ hη.1,
    τ.smoothStep_div_legSpeed_of_le hδ ℓ₁ (by linarith [hη.2]), sub_self, zero_smul, zero_smul,
    add_zero, add_zero]

/-- **Near the bottom base the bridge is the spliced curve of the bottom leg**, as long as the
continuation of the leg runs straight up into the square and the correction at the top base has
died out. -/
theorem bridge_of_le (hδ : 0 < δ) {ℓ₀ : D.graph.Leg} (ℓ₁ : D.graph.Leg) (h₀ : ℓ₀.top = false)
    {η : ℝ} (hη : η < (τ ℓ₀.coupon).turnSize) (hη₁ : 2 * δ * τ.legSpeed ℓ₁ ≤ 1 - η) :
    τ.bridge δ ℓ₀ ℓ₁ η = τ.splice δ ℓ₀ (η / τ.legSpeed ℓ₀) := by
  have hcol : chordCol (D.legX ℓ₀) (D.legX ℓ₁) η = D.legX ℓ₀ :=
    chordCol_of_le (by linarith [(τ ℓ₀.coupon).turnSize_le])
  have hcont : τ.cont ℓ₀ (η / τ.legSpeed ℓ₀) = (τ ℓ₀.coupon).chart (D.legX ℓ₀, η) := by
    rw [cont, mul_div_cancel₀ _ (τ.legSpeed_pos ℓ₀).ne', τ.legCurve_of_lt ℓ₀ hη, h₀]
    simp [level, outward]
  rw [bridge, splice, hcol, hcont, τ.smoothStep_div_legSpeed_of_le hδ ℓ₁ hη₁, sub_self, zero_smul,
    add_zero]
  module

/-- Near the bottom base the framing of the bridge is the framing of the spliced curve of the
bottom leg. -/
theorem bridgeFrame_of_le (hδ : 0 < δ) {ℓ₀ : D.graph.Leg} (ℓ₁ : D.graph.Leg)
    (h₀ : ℓ₀.top = false) {η : ℝ} (hη : η < (τ ℓ₀.coupon).turnSize)
    (hη₁ : 2 * δ * τ.legSpeed ℓ₁ ≤ 1 - η) :
    τ.bridgeFrame δ ℓ₀ ℓ₁ η = τ.spliceFrame δ ℓ₀ (η / τ.legSpeed ℓ₀) := by
  have hcol : chordCol (D.legX ℓ₀) (D.legX ℓ₁) η = D.legX ℓ₀ :=
    chordCol_of_le (by linarith [(τ ℓ₀.coupon).turnSize_le])
  have hcont : τ.contFrame ℓ₀ (η / τ.legSpeed ℓ₀) =
      chartNormal (τ ℓ₀.coupon).chart (D.legX ℓ₀, η) := by
    rw [contFrame, mul_div_cancel₀ _ (τ.legSpeed_pos ℓ₀).ne', τ.legCurve_of_lt ℓ₀ hη, h₀]
    simp [level, outward]
  rw [bridgeFrame, spliceFrame, hcol, hcont, τ.smoothStep_div_legSpeed_of_le hδ ℓ₁ hη₁, sub_self,
    zero_smul, add_zero]
  module

/-- **Near the top base the bridge is the spliced curve of the top leg**, run backwards, as
long as the continuation of the leg runs straight down into the square and the correction at
the bottom base has died out. -/
theorem bridge_of_ge (hδ : 0 < δ) {ℓ₀ ℓ₁ : D.graph.Leg} (hc : ℓ₁.coupon = ℓ₀.coupon)
    (h₁ : ℓ₁.top = true) {η : ℝ} (hη : 1 - (τ ℓ₀.coupon).turnSize < η)
    (hη₀ : 2 * δ * τ.legSpeed ℓ₀ ≤ η) :
    τ.bridge δ ℓ₀ ℓ₁ η = τ.splice δ ℓ₁ ((1 - η) / τ.legSpeed ℓ₁) := by
  obtain ⟨c₀, top₀, i₀⟩ := ℓ₀
  obtain ⟨c₁, top₁, i₁⟩ := ℓ₁
  obtain rfl : c₁ = c₀ := hc
  obtain rfl : top₁ = true := h₁
  have hcol : chordCol (D.legX ⟨c₁, top₀, i₀⟩) (D.legX ⟨c₁, true, i₁⟩) η =
      D.legX ⟨c₁, true, i₁⟩ := chordCol_of_ge (by linarith [(τ c₁).turnSize_le])
  have hcont : τ.cont ⟨c₁, true, i₁⟩ ((1 - η) / τ.legSpeed ⟨c₁, true, i₁⟩) =
      (τ c₁).chart (D.legX ⟨c₁, true, i₁⟩, η) := by
    rw [cont, mul_div_cancel₀ _ (τ.legSpeed_pos _).ne',
      τ.legCurve_of_lt ⟨c₁, true, i₁⟩ (s := 1 - η) (by linarith)]
    simp [level, outward]
  rw [bridge, splice, hcol, hcont, τ.smoothStep_div_legSpeed_of_le hδ ⟨c₁, top₀, i₀⟩ hη₀,
    sub_self, zero_smul, add_zero]
  module

/-- Near the top base the framing of the bridge is the framing of the spliced curve of the top
leg. -/
theorem bridgeFrame_of_ge (hδ : 0 < δ) {ℓ₀ ℓ₁ : D.graph.Leg} (hc : ℓ₁.coupon = ℓ₀.coupon)
    (h₁ : ℓ₁.top = true) {η : ℝ} (hη : 1 - (τ ℓ₀.coupon).turnSize < η)
    (hη₀ : 2 * δ * τ.legSpeed ℓ₀ ≤ η) :
    τ.bridgeFrame δ ℓ₀ ℓ₁ η = τ.spliceFrame δ ℓ₁ ((1 - η) / τ.legSpeed ℓ₁) := by
  obtain ⟨c₀, top₀, i₀⟩ := ℓ₀
  obtain ⟨c₁, top₁, i₁⟩ := ℓ₁
  obtain rfl : c₁ = c₀ := hc
  obtain rfl : top₁ = true := h₁
  have hcol : chordCol (D.legX ⟨c₁, top₀, i₀⟩) (D.legX ⟨c₁, true, i₁⟩) η =
      D.legX ⟨c₁, true, i₁⟩ := chordCol_of_ge (by linarith [(τ c₁).turnSize_le])
  have hcont : τ.contFrame ⟨c₁, true, i₁⟩ ((1 - η) / τ.legSpeed ⟨c₁, true, i₁⟩) =
      chartNormal (τ c₁).chart (D.legX ⟨c₁, true, i₁⟩, η) := by
    rw [contFrame, mul_div_cancel₀ _ (τ.legSpeed_pos _).ne',
      τ.legCurve_of_lt ⟨c₁, true, i₁⟩ (s := 1 - η) (by linarith)]
    simp [level, outward]
  rw [bridgeFrame, spliceFrame, hcol, hcont,
    τ.smoothStep_div_legSpeed_of_le hδ ⟨c₁, top₀, i₀⟩ hη₀, sub_self, zero_smul, add_zero]
  module

/-- The bridge is a smooth curve. -/
theorem contDiff_bridge (δ : ℝ) (ℓ₀ ℓ₁ : D.graph.Leg) : ContDiff ℝ ∞ (τ.bridge δ ℓ₀ ℓ₁) := by
  have hK : ∀ x : ℝ → ℝ, ContDiff ℝ ∞ x →
      ContDiff ℝ ∞ fun η : ℝ => (τ ℓ₀.coupon).chart (x η, η) := fun x hx =>
    (τ ℓ₀.coupon).chart_contDiff.comp (hx.prodMk contDiff_id)
  have hβ : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun η : ℝ => 1 - smoothStep δ (2 * δ) (f η) := fun f hf =>
    contDiff_const.sub ((contDiff_smoothStep _ _).comp hf)
  have hd : ∀ k : ℝ, ContDiff ℝ ∞ fun η : ℝ => η / k := fun k => contDiff_id.div_const k
  have hd' : ∀ k : ℝ, ContDiff ℝ ∞ fun η : ℝ => (1 - η) / k := fun k =>
    (contDiff_const.sub contDiff_id).div_const k
  exact ((hK _ (contDiff_chordCol _ _)).add ((hβ _ (hd _)).smul
    (((D.contDiff_legPath ℓ₀).comp (hd _)).sub (hK _ contDiff_const)))).add
    ((hβ _ (hd' _)).smul (((D.contDiff_legPath ℓ₁).comp (hd' _)).sub (hK _ contDiff_const)))

/-- The framing of the bridge is smooth. -/
theorem contDiff_bridgeFrame (δ : ℝ) (ℓ₀ ℓ₁ : D.graph.Leg) :
    ContDiff ℝ ∞ (τ.bridgeFrame δ ℓ₀ ℓ₁) := by
  have hK : ∀ x : ℝ → ℝ, ContDiff ℝ ∞ x →
      ContDiff ℝ ∞ fun η : ℝ => chartNormal (τ ℓ₀.coupon).chart (x η, η) := fun x hx =>
    (contDiff_chartNormal (τ ℓ₀.coupon).chart_contDiff).comp (hx.prodMk contDiff_id)
  have hβ : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun η : ℝ => 1 - smoothStep δ (2 * δ) (f η) := fun f hf =>
    contDiff_const.sub ((contDiff_smoothStep _ _).comp hf)
  have hd : ∀ k : ℝ, ContDiff ℝ ∞ fun η : ℝ => η / k := fun k => contDiff_id.div_const k
  have hd' : ∀ k : ℝ, ContDiff ℝ ∞ fun η : ℝ => (1 - η) / k := fun k =>
    (contDiff_const.sub contDiff_id).div_const k
  exact ((hK _ (contDiff_chordCol _ _)).add ((hβ _ (hd _)).smul
    (((D.contDiff_legFramePath ℓ₀).comp (hd _)).sub (hK _ contDiff_const)))).add
    ((hβ _ (hd' _)).smul
      (((D.contDiff_legFramePath ℓ₁).comp (hd' _)).sub (hK _ contDiff_const)))

end TailSystem

end Diagram

end RibbonGraphB

end
