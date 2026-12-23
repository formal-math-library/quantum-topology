/-
Tail independence on an interval without events: a smooth family of tail systems whose cuts are
diagrams gives cut tangles that are isotopic with free ends.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.CutSmooth
import Mathlib.Topology.Connected.Clopen

/-!
# Tail independence on an interval without events

Let the tail systems `τ s` of one ribbon diagram depend smoothly on a parameter `s` of an open
interval, and suppose that locally in `s`, for all small splicing widths, the diagram cut along
`τ s` is a ribbon diagram whose bottom consists of the bottom of the diagram and of the feet of
`τ s`. Then the framed tangles of the cut diagrams of any two parameters of the interval, for
all small widths, are isotopic with free ends: the feet move along the centre line of the bottom
face, and the width of the splices changes.

* `RibbonGraphB.Diagram.HasStrands.exists_isTangle`: a diagram without coupons with a given
  graph has a tangle whose components are numbered by that graph.
* `RibbonGraphB.Diagram.TailSystem.CutsIsotopic`: the diagrams cut along two systems of tails
  have isotopic tangles, for all small splicing widths; it is symmetric, and transitive through
  systems whose cuts are diagrams.
* `RibbonGraphB.Diagram.TailSystem.IsSmoothOn.cutsIsotopic`: the statement above.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A ribbon diagram without coupons between centred boundaries, with a given graph, has a
framed tangle whose arcs and closed curves are numbered by the ribbons of that graph. -/
theorem HasStrands.exists_isTangle {E : Diagram A B} {Γ : RibbonGraphB}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} (hE : E.HasStrands Γ γ ν) (h0 : Γ.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ T : FramedTangleB Γ.numArcs Γ.numCircles, E.IsTangle T :=
  ⟨E.tangleVia (by rw [hE.1]; exact h0) hA hB (Γ.arcEquiv.trans (ribbonsCongr hE.1 false))
    (Γ.circleEquiv.trans (ribbonsCongr hE.1 true)), E.isTangle_tangleVia _ _ _ _ _⟩

namespace TailSystem

variable {D : Diagram A B}

/-- A constant family of tail systems is smooth. -/
theorem isSmoothOn_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : D.TailSystem) (U : Set E) : IsSmoothOn (fun _ : E => τ) U where
  chart c := ((τ c).chart_contDiff.comp contDiff_snd).contDiffOn
  column _ := contDiffOn_const
  halfWidth _ := contDiffOn_const
  depth _ := contDiffOn_const

/-- A smooth family of tail systems is smooth on every smaller set of parameters. -/
theorem IsSmoothOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : E → D.TailSystem} {U V : Set E} (h : IsSmoothOn τ U) (hVU : V ⊆ U) : IsSmoothOn τ V where
  chart c := (h.chart c).mono (prod_mono hVU Subset.rfl)
  column c := (h.column c).mono hVU
  halfWidth c := (h.halfWidth c).mono hVU
  depth c := (h.depth c).mono hVU

/-- The diagrams cut along two systems of tails of one diagram have isotopic tangles: for all
small splicing widths, the framed tangles of the diagram from `A₁` cut along `τ` and of the
diagram from `A₂` cut along `τ'` are isotopic with free ends. -/
def CutsIsotopic (τ τ' : D.TailSystem) (A₁ A₂ : Boundary C) : Prop :=
  ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ δ' ∈ Ioo 0 δ₀, ∀ (E : Diagram A₁ B) (E' : Diagram A₂ B),
    E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) →
    E'.HasStrands D.graph.cut (τ'.cutStrand δ') (τ'.cutFraming δ') →
    ∀ T T' : FramedTangleB D.graph.cut.numArcs D.graph.cut.numCircles,
      E.IsTangle T → E'.IsTangle T' → T.FreeEndIsotopic T'

namespace CutsIsotopic

variable {τ τ' τ'' : D.TailSystem} {A₁ A₂ A₃ : Boundary C}

theorem symm (h : CutsIsotopic τ τ' A₁ A₂) : CutsIsotopic τ' τ A₂ A₁ := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  exact ⟨δ₀, hδ₀, fun δ hδ δ' hδ' E E' hE hE' T T' hT hT' =>
    FramedTangleB.freeEndIsotopic_equivalence.symm (h δ' hδ' δ hδ E' E hE' hE T' T hT' hT)⟩

/-- Isotopy of the cuts depends on the two systems of tails only through their cut ribbons. -/
theorem congr {τ₁ τ₂ : D.TailSystem} {A₁' A₂' : Boundary C} (h : CutsIsotopic τ τ' A₁ A₂)
    (e₁ : ∀ δ, τ.cutStrand δ = τ₁.cutStrand δ ∧ τ.cutFraming δ = τ₁.cutFraming δ)
    (e₂ : ∀ δ, τ'.cutStrand δ = τ₂.cutStrand δ ∧ τ'.cutFraming δ = τ₂.cutFraming δ)
    (hA₁ : A₁ = A₁') (hA₂ : A₂ = A₂') : CutsIsotopic τ₁ τ₂ A₁' A₂' := by
  subst hA₁ hA₂
  obtain ⟨δ₀, hδ₀, h⟩ := h
  refine ⟨δ₀, hδ₀, fun δ hδ δ' hδ' E E' hE hE' => h δ hδ δ' hδ' E E' ?_ ?_⟩
  · rw [(e₁ δ).1, (e₁ δ).2]
    exact hE
  · rw [(e₂ δ').1, (e₂ δ').2]
    exact hE'

/-- Isotopy of the cuts is transitive through a system of tails whose cuts with small splicing
widths are diagrams. -/
theorem trans (h : CutsIsotopic τ τ' A₁ A₂) (h' : CutsIsotopic τ' τ'' A₂ A₃)
    (hA₂ : A₂.IsCentred) (hB : B.IsCentred)
    (hcut : ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram A₂ B,
      E.HasStrands D.graph.cut (τ'.cutStrand δ) (τ'.cutFraming δ)) :
    CutsIsotopic τ τ'' A₁ A₃ := by
  obtain ⟨δ₀, hδ₀, h1⟩ := h
  obtain ⟨δ₀', hδ₀', h2⟩ := h'
  obtain ⟨δ₁, hδ₁, hcut⟩ := hcut
  -- a cut along the middle system, of a small width
  have hm0 : 0 < min (min δ₀ δ₀') δ₁ := lt_min (lt_min hδ₀ hδ₀') hδ₁
  have hm1 : min (min δ₀ δ₀') δ₁ / 2 < δ₀ :=
    lt_of_lt_of_le (half_lt_self hm0) ((min_le_left _ _).trans (min_le_left _ _))
  have hm2 : min (min δ₀ δ₀') δ₁ / 2 < δ₀' :=
    lt_of_lt_of_le (half_lt_self hm0) ((min_le_left _ _).trans (min_le_right _ _))
  have hm3 : min (min δ₀ δ₀') δ₁ / 2 < δ₁ :=
    lt_of_lt_of_le (half_lt_self hm0) (min_le_right _ _)
  obtain ⟨Em, hEm⟩ := hcut _ ⟨half_pos hm0, hm3⟩
  obtain ⟨Tm, hTm⟩ := hEm.exists_isTangle rfl hA₂ hB
  refine ⟨min δ₀ δ₀', lt_min hδ₀ hδ₀', fun δ hδ δ' hδ' E E' hE hE' T T' hT hT' => ?_⟩
  exact (h1 δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩ _ ⟨half_pos hm0, hm1⟩ E Em hE hEm
    T Tm hT hTm).trans (h2 _ ⟨half_pos hm0, hm2⟩ δ'
      ⟨hδ'.1, lt_of_lt_of_le hδ'.2 (min_le_right _ _)⟩ Em E' hEm hE' Tm T' hTm hT')

/-- Tangles of the two cut diagrams, with any numbers of components, are isotopic with free
ends. -/
theorem freeEndIsotopic (h : CutsIsotopic τ τ' A₁ A₂) (hA₁ : A₁.IsCentred) (hA₂ : A₂.IsCentred)
    (hB : B.IsCentred) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ δ' ∈ Ioo 0 δ₀, ∀ (E : Diagram A₁ B) (E' : Diagram A₂ B),
      E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) →
      E'.HasStrands D.graph.cut (τ'.cutStrand δ') (τ'.cutFraming δ') →
      ∀ {n c : ℕ} {T T' : FramedTangleB n c}, E.IsTangle T → E'.IsTangle T' →
        T.FreeEndIsotopic T' := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  refine ⟨δ₀, hδ₀, fun δ hδ δ' hδ' E E' hE hE' n c T T' hT hT' => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hE.exists_isTangle rfl hA₁ hB
  obtain ⟨T₀', hT₀'⟩ := hE'.exists_isTangle rfl hA₂ hB
  obtain ⟨rfl, rfl⟩ := hT.components_eq hT₀
  exact h δ hδ δ' hδ' E E' hE hE' T T' hT hT'

end CutsIsotopic

/-- Two parameters near a parameter at which the cuts are diagrams, uniformly in the width, have
cut tangles isotopic with free ends. -/
theorem IsSmoothOn.cutsIsotopic_of_near {a b : ℝ} {τ : ℝ → D.TailSystem}
    (hτ : IsSmoothOn τ (Ioo a b)) {A' : ℝ → Boundary C} (hA' : ∀ s ∈ Ioo a b, (A' s).IsCentred)
    (hB : B.IsCentred) {s₀ ε δ₁ : ℝ}
    (hloc : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), s ∈ Ioo a b → ∀ δ ∈ Ioc 0 δ₁, ∃ E : Diagram (A' s) B,
      E.HasStrands D.graph.cut ((τ s).cutStrand δ) ((τ s).cutFraming δ))
    (hδ₁ : 0 < δ₁) {s s' : ℝ} (hs : s ∈ Ioo (s₀ - ε) (s₀ + ε)) (hsab : s ∈ Ioo a b)
    (hs' : s' ∈ Ioo (s₀ - ε) (s₀ + ε)) (hsab' : s' ∈ Ioo a b) :
    CutsIsotopic (τ s) (τ s') (A' s) (A' s') := by
  have h0 : D.graph.cut.coupons = 0 := rfl
  refine ⟨δ₁, hδ₁, fun δ hδ δ' hδ' E E' hE hE' T T' hT hT' => ?_⟩
  -- the cut of the parameter `s` with the width `δ'`
  obtain ⟨E'', hE''⟩ := hloc s hs hsab δ' ⟨hδ'.1, hδ'.2.le⟩
  obtain ⟨T'', hT''⟩ := hE''.exists_isTangle h0 (hA' s hsab) hB
  -- the change of the width at the parameter `s`
  have hw : T.FixedEndIsotopic T'' := by
    have hsm := isSmoothOn_const (τ s) (Ioo (0 : ℝ) δ₁)
    have hid : ContDiffOn ℝ ∞ (fun x : ℝ => x) (Ioo (0 : ℝ) δ₁) := contDiffOn_id
    have hne : ∀ x ∈ Ioo (0 : ℝ) δ₁, x ≠ 0 := fun x hx => hx.1.ne'
    exact IsTangle.fixedEndIsotopic_of_hasStrands h0 (hA' s hsab) hB
      (γ := fun r p => (τ s).cutStrand p.1 r p.2) (ν := fun r p => (τ s).cutFraming p.1 r p.2)
      (fun r => hsm.contDiffOn_cutStrand hid hne r)
      (fun r => hsm.contDiffOn_cutFraming isOpen_Ioo hid hne r)
      (fun x hx => hloc s hs hsab x ⟨hx.1, hx.2.le⟩) hδ hδ' hE hE'' hT hT''
  -- the change of the parameter at the width `δ'`
  have hp : T''.FreeEndIsotopic T' := by
    have hsub : Ioo (max a (s₀ - ε)) (min b (s₀ + ε)) ⊆ Ioo a b := fun x hx =>
      ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
    have hsub' : Ioo (max a (s₀ - ε)) (min b (s₀ + ε)) ⊆ Ioo (s₀ - ε) (s₀ + ε) := fun x hx =>
      ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
    have hsm := hτ.mono hsub
    have hc : ContDiffOn ℝ ∞ (fun _ : ℝ => δ') (Ioo (max a (s₀ - ε)) (min b (s₀ + ε))) :=
      contDiffOn_const
    have hne : ∀ x ∈ Ioo (max a (s₀ - ε)) (min b (s₀ + ε)), δ' ≠ 0 := fun _ _ => hδ'.1.ne'
    exact IsTangle.freeEndIsotopic_of_hasStrands h0 (A := A') (B := fun _ => B)
      (fun x hx => hA' x (hsub hx)) (fun _ _ => hB)
      (γ := fun r p => (τ p.1).cutStrand δ' r p.2) (ν := fun r p => (τ p.1).cutFraming δ' r p.2)
      (fun r => hsm.contDiffOn_cutStrand hc hne r)
      (fun r => hsm.contDiffOn_cutFraming isOpen_Ioo hc hne r)
      (fun x hx => hloc x (hsub' hx) (hsub hx) δ' ⟨hδ'.1, hδ'.2.le⟩)
      ⟨max_lt hsab.1 hs.1, lt_min hsab.2 hs.2⟩ ⟨max_lt hsab'.1 hs'.1, lt_min hsab'.2 hs'.2⟩
      hE'' hE' hT'' hT'
  exact hw.isotopic.freeEndIsotopic.trans hp

/-- **Tail independence on an interval without events.** Let the tail systems `τ s` of a ribbon
diagram depend smoothly on the parameter `s` of an open interval, and let `A' s` be centred
boundaries. Suppose that every parameter of the interval has a neighbourhood on which, for all
splicing widths below a bound, the ribbons cut along `τ s` are the ribbons of a diagram without
coupons from `A' s` to the top of the diagram. Then for any two parameters of the interval and
all small splicing widths, the framed tangles of the cut diagrams are isotopic with free
ends. -/
theorem IsSmoothOn.cutsIsotopic {a b : ℝ} {τ : ℝ → D.TailSystem}
    (hτ : IsSmoothOn τ (Ioo a b)) {A' : ℝ → Boundary C} (hA' : ∀ s ∈ Ioo a b, (A' s).IsCentred)
    (hB : B.IsCentred)
    (hloc : ∀ s₀ ∈ Ioo a b, ∃ ε > 0, ∃ δ₁ > 0, ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), s ∈ Ioo a b →
      ∀ δ ∈ Ioc 0 δ₁, ∃ E : Diagram (A' s) B,
        E.HasStrands D.graph.cut ((τ s).cutStrand δ) ((τ s).cutFraming δ))
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    CutsIsotopic (τ s) (τ s') (A' s) (A' s') := by
  refine isPreconnected_Ioo.induction₂' (fun x y => CutsIsotopic (τ x) (τ y) (A' x) (A' y))
    (fun x hx => ?_) (fun x y z hx hy hz hxy hyz => ?_) hs hs'
  · obtain ⟨ε, hε, δ₁, hδ₁, h⟩ := hloc x hx
    have hx' : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx'.1 hx'.2),
      self_mem_nhdsWithin] with y hy hyab
    exact ⟨hτ.cutsIsotopic_of_near hA' hB h hδ₁ hx' hx hy hyab,
      hτ.cutsIsotopic_of_near hA' hB h hδ₁ hy hyab hx' hx⟩
  · obtain ⟨ε, hε, δ₁, hδ₁, h⟩ := hloc y hy
    exact hxy.trans hyz (hA' y hy) hB ⟨δ₁, hδ₁, fun δ hδ =>
      h y ⟨by linarith, by linarith⟩ hy δ ⟨hδ.1, hδ.2.le⟩⟩

end TailSystem

end Diagram

end RibbonGraphB

end
