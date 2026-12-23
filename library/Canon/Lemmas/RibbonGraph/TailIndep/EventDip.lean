/-
The ribbon of an event is pushed to the dip on either side of the cable: the diagrams before and
after the event have the classes of two diagrams with a dip in their bottom collar, which agree
above the dip.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventFamily
import Canon.Lemmas.RibbonGraph.TailIndep.LowDipOfDiagram
import Canon.Lemmas.RibbonGraph.TailIndep.AgreeAbove

/-!
# The two dips of an event

Let `X : RibbonGraphB.Diagram.CableEvent E` be an event in normal form: a ribbon `ρ` of a smooth
family of framed curves crosses, in a chart, a tube that contains nothing else than a thin cable.
Suppose that the window of `ρ` passes the cable on the side `σ` at the parameter `s₁` and on the
other side at the parameter `s₂`, that a diagram `E'` has the curves of the parameter `s₁` as
ribbons, and that `E` itself is the diagram of the parameter `s₂`, with a flat collar of the width
`c₀` of the event.

* `RibbonGraphB.Diagram.CableEvent.strands_of_nonpos`,
  `RibbonGraphB.Diagram.CableEvent.strand_one`, `RibbonGraphB.Diagram.CableEvent.framing_one`:
  the pushed family at the stages `l ≤ 0` (the family itself) and `l = 1` (the rotated dip
  `FramedTangleB.dipCurve x₀ r ϱ c₀ σ` with the framing `(1, 0, 0)`).
* `RibbonGraphB.Diagram.CableEvent.isLowDip_of_hasStrands`: a diagram whose ribbons are the
  curves of the family at the stage `1` has tangles with a dip in the bottom collar.
* `RibbonGraphB.Diagram.CableEvent.strands_agree`: the pushed families of the two sides agree
  above the height `dipHeight c₀ r (13 r / 32)`.
* `RibbonGraphB.Diagram.CableEvent.exists_isLowDip`: **the reduction of an event to the dip.**
  There are diagrams `F₁` and `F₂` with the classes of tangles of `E'` and of `E`, whose tangles
  have a dip in the bottom collar, on the side `σ` of the cable for `F₁` and on the side `-σ` for
  `F₂`, and agree above the height `dipHeight c₀ r (13 r / 32)`.

The proof pushes the window of `ρ` along three paths of parameters and stages
(`RibbonGraphB.Diagram.CableEvent.exists_fixedEndIsotopic`): down the tube on the side `σ` at the
parameter `s₁`; from `s₁` to `s₂` at the stage `1`, where the window lies on the dip and does not
meet the cable; and down the tube on the side `-σ` at the parameter `s₂`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- Two diagrams without coupons with the same graph, the same ribbons and the same framings have
the same class of tangles. -/
theorem HasStrands.tangleClass_eq {D D' : Diagram A B} {Γ : RibbonGraphB}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} (hD : D.HasStrands Γ γ ν)
    (hD' : D'.HasStrands Γ γ ν) (h0 : D.graph.coupons = 0) (h0' : D'.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB :=
  ((D.isTangle_tangle h0 hA hB).isClassOf h0 hA hB).eq
    ((IsTangle.of_hasStrands hD hD' (D.isTangle_tangle h0 hA hB)).isClassOf h0' hA hB)

/-- Two diagrams without coupons with the same graph, all of whose tangles are fixed-end
isotopic, have the same class of tangles. -/
theorem tangleClass_eq_of_forall_fixedEndIsotopic {D D' : Diagram A B} {Γ : RibbonGraphB}
    (hD : D.graph = Γ) (hD' : D'.graph = Γ) (h0 : D.graph.coupons = 0)
    (h0' : D'.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)
    (hiso : ∀ {n k : ℕ} {T T' : FramedTangleB n k}, D.IsTangle T → D'.IsTangle T' →
      T.FixedEndIsotopic T') :
    D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB := by
  have hT := D.isTangle_tangleVia h0 hA hB (Γ.arcEquiv.trans (ribbonsCongr hD false))
    (Γ.circleEquiv.trans (ribbonsCongr hD true))
  have hT' := D'.isTangle_tangleVia h0' hA hB (Γ.arcEquiv.trans (ribbonsCongr hD' false))
    (Γ.circleEquiv.trans (ribbonsCongr hD' true))
  exact ((hT.isClassOf h0 hA hB).of_freeEndIsotopic (hiso hT hT').isotopic.freeEndIsotopic).eq
    (hT'.isClassOf h0' hA hB)

namespace CableEvent

open ChartDip FramedTangleB TangleB

variable {E : Diagram A B} {X : E.CableEvent} {σ σ' ψ₀ s l t : ℝ}

/-! ### The pushed families at one parameter and one stage -/

/-- The ribbons other than `ρ` of the pushed family are those of the family. -/
theorem strands_of_ne {r : Fin E.graph.ribbons} (h : r ≠ X.ρ) (σ : ℝ) (q : ℝ × ℝ) (t : ℝ) :
    X.strands σ q r t = X.γ r (q.1, t) :=
  replaceStrand_of_ne h _

/-- The framings of the ribbons other than `ρ` of the pushed family are those of the family. -/
theorem framings_of_ne {r : Fin E.graph.ribbons} (h : r ≠ X.ρ) (σ ψ₀ : ℝ) (q : ℝ × ℝ) (t : ℝ) :
    X.framings σ ψ₀ q r t = X.ν r (q.1, t) :=
  replaceStrand_of_ne h _

/-- The parameter `0` does not lie in the window. -/
theorem zero_notMem_window : (0 : ℝ) ∉ Icc X.t₁ X.t₂ :=
  fun h => absurd h.1 (not_le.2 X.t₁_pos)

/-- The parameter `1` does not lie in the window. -/
theorem one_notMem_window : (1 : ℝ) ∉ Icc X.t₁ X.t₂ :=
  fun h => absurd h.2 (not_le.2 X.t₂_lt)

/-- Outside the window the ribbon is not changed. -/
theorem strand_of_notMem (hs : s ∈ Ioo X.a X.b) (ht : t ∉ Icc X.t₁ X.t₂) :
    X.strand σ (s, l, t) = X.γ X.ρ (s, t) :=
  X.strand_of_far hs fun hc => absurd hc.1 ht

/-- Outside the window the framing of the ribbon is not changed. -/
theorem framing_of_notMem (hs : s ∈ Ioo X.a X.b) (ht : t ∉ Icc X.t₁ X.t₂) :
    X.framing σ ψ₀ (s, l, t) = X.ν X.ρ (s, t) :=
  X.framing_of_far hs fun hc => absurd hc.1 ht

/-- On `[0, 1]` the ribbon `ρ` of the pushed family is the pushed ribbon. -/
theorem strands_self (hs : s ∈ Ioo X.a X.b) (ht : t ∈ Icc (0 : ℝ) 1) :
    X.strands σ (s, l) X.ρ t = X.strand σ (s, l, t) := by
  refine replaceStrand_self (fun ha => ?_) ht
  show X.strand σ (s, l, 0) = X.strand σ (s, l, 1)
  rw [strand_of_notMem hs zero_notMem_window, strand_of_notMem hs one_notMem_window]
  simpa using ((X.periodic s hs X.ρ ha).1 0).symm

/-- On `[0, 1]` the framing of the ribbon `ρ` of the pushed family is the pushed framing. -/
theorem framings_self (hs : s ∈ Ioo X.a X.b) (ht : t ∈ Icc (0 : ℝ) 1) :
    X.framings σ ψ₀ (s, l) X.ρ t = X.framing σ ψ₀ (s, l, t) := by
  refine replaceStrand_self (fun ha => ?_) ht
  show X.framing σ ψ₀ (s, l, 0) = X.framing σ ψ₀ (s, l, 1)
  rw [framing_of_notMem hs zero_notMem_window, framing_of_notMem hs one_notMem_window]
  simpa using ((X.periodic s hs X.ρ ha).2 0).symm

/-- Near a parameter of `(0, 1)` the ribbon `ρ` of the pushed family is the pushed ribbon. -/
theorem strands_eventuallyEq (ht : t ∈ Ioo (0 : ℝ) 1) :
    X.strands σ (s, l) X.ρ =ᶠ[𝓝 t] fun t' => X.strand σ (s, l, t') :=
  replaceStrand_eventuallyEq ht

/-- Near a parameter of `(0, 1)` the framing of the ribbon `ρ` of the pushed family is the pushed
framing. -/
theorem framings_eventuallyEq (ht : t ∈ Ioo (0 : ℝ) 1) :
    X.framings σ ψ₀ (s, l) X.ρ =ᶠ[𝓝 t] fun t' => X.framing σ ψ₀ (s, l, t') :=
  replaceStrand_eventuallyEq ht

/-- The point `(s, l, t')` tends to `(s, l, t)` as `t'` tends to `t`. -/
theorem tendsto_slice (s l t : ℝ) :
    Filter.Tendsto (fun t' : ℝ => (s, l, t')) (𝓝 t) (𝓝 (s, l, t)) :=
  (by fun_prop : Continuous fun t' : ℝ => (s, l, t')).tendsto t

/-- Near a parameter outside the window or over the ends of the tube the ribbon `ρ` of the
pushed family is the ribbon `ρ` of the family. -/
theorem strands_eventuallyEq_of_far (hs : s ∈ Ioo X.a X.b) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ∉ Icc X.t₁ X.t₂ ∨ X.r ≤ |(X.c (s, t)).1 - X.x₀|) :
    X.strands σ (s, l) X.ρ =ᶠ[𝓝 t] fun t' => X.γ X.ρ (s, t') := by
  by_cases hw : t ∈ Icc X.t₁ X.t₂
  · refine (strands_eventuallyEq ⟨X.t₁_pos.trans_le hw.1, hw.2.trans_lt X.t₂_lt⟩).trans ?_
    filter_upwards [(tendsto_slice s l t).eventually (X.eventually_far (l := l) hs h)]
      with t' ht'
    exact X.strand_of_far ht'.1 ht'.2
  · exact replaceStrand_eventuallyEq_of_notMem X.t₁_pos X.t₂_lt
      (fun ha => (X.periodic s hs X.ρ ha).1) (fun t' ht' => strand_of_notMem hs ht') ht hw

/-- Near a parameter outside the window or over the ends of the tube the framing of the ribbon `ρ`
of the pushed family is the framing of the ribbon `ρ` of the family. -/
theorem framings_eventuallyEq_of_far (hs : s ∈ Ioo X.a X.b) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ∉ Icc X.t₁ X.t₂ ∨ X.r ≤ |(X.c (s, t)).1 - X.x₀|) :
    X.framings σ ψ₀ (s, l) X.ρ =ᶠ[𝓝 t] fun t' => X.ν X.ρ (s, t') := by
  by_cases hw : t ∈ Icc X.t₁ X.t₂
  · refine (framings_eventuallyEq ⟨X.t₁_pos.trans_le hw.1, hw.2.trans_lt X.t₂_lt⟩).trans ?_
    filter_upwards [(tendsto_slice s l t).eventually (X.eventually_far (l := l) hs h)]
      with t' ht'
    exact X.framing_of_far ht'.1 ht'.2
  · exact replaceStrand_eventuallyEq_of_notMem X.t₁_pos X.t₂_lt
      (fun ha => (X.periodic s hs X.ρ ha).2) (fun t' ht' => framing_of_notMem hs ht') ht hw

/-! ### The stage `0`: the family itself -/

/-- At the stages `l ≤ 0` the pushed ribbon is the ribbon `ρ` of the family. -/
theorem strand_of_nonpos (hs : s ∈ Ioo X.a X.b) (hl : l ≤ 0) (t : ℝ) :
    X.strand σ (s, l, t) = X.γ X.ρ (s, t) := by
  unfold strand
  split_ifs with hc
  · show X.Φ (s, dipPoint X.x₀ X.r X.ϱ X.c₀ σ (stage₂ l) (X.c (s, t))) = _
    rw [stage₂_of_nonpos hl, dipPoint_zero, X.strand_eq s hs t hc.1 hc.2]
  · rfl

/-- At the stages `l ≤ 0` the pushed framing is the framing of the ribbon `ρ` of the family. -/
theorem framing_of_nonpos (hs : s ∈ Ioo X.a X.b) (hl : l ≤ 0) (t : ℝ) :
    X.framing σ ψ₀ (s, l, t) = X.ν X.ρ (s, t) := by
  unfold framing
  split_ifs with hc
  · show fderiv ℝ X.Φ (s, dipPoint X.x₀ X.r X.ϱ X.c₀ σ (stage₂ l) (X.c (s, t)))
      (0, dipFrame X.x₀ X.r X.v₀ ψ₀ (stage₁ l) (stage₂ l) (X.c (s, t))
        (deriv (fun t => X.c (s, t)) t) (X.w (s, t))) = _
    rw [stage₂_of_nonpos hl, stage₁_of_nonpos hl, dipPoint_zero, dipFrame_zero, X.fderiv_Φ hs,
      X.framing_eq s hs t hc.1 hc.2]
  · rfl

/-- At the stages `l ≤ 0` the pushed family is the family itself. -/
theorem strands_of_nonpos (hs : s ∈ Ioo X.a X.b) (hl : l ≤ 0) :
    X.strands σ (s, l) = fun r t => X.γ r (s, t) := by
  funext r t
  by_cases hr : r = X.ρ
  · subst hr
    unfold strands replaceStrand
    rw [if_pos rfl]
    split_ifs with ha
    · show X.strand σ (s, l, Int.fract t) = _
      rw [strand_of_nonpos hs hl]
      exact (X.periodic s hs X.ρ ha).1.map_fract t
    · exact strand_of_nonpos hs hl t
  · exact strands_of_ne hr σ (s, l) t

/-- At the stages `l ≤ 0` the framings of the pushed family are those of the family itself. -/
theorem framings_of_nonpos (hs : s ∈ Ioo X.a X.b) (hl : l ≤ 0) :
    X.framings σ ψ₀ (s, l) = fun r t => X.ν r (s, t) := by
  funext r t
  by_cases hr : r = X.ρ
  · subst hr
    unfold framings replaceStrand
    rw [if_pos rfl]
    split_ifs with ha
    · show X.framing σ ψ₀ (s, l, Int.fract t) = _
      rw [framing_of_nonpos hs hl]
      exact (X.periodic s hs X.ρ ha).2.map_fract t
    · exact framing_of_nonpos hs hl t
  · exact framings_of_ne hr σ ψ₀ (s, l) t

/-! ### The stage `1`: the dip -/

/-- At the stage `1` the middle of the pushed window in the chart is the dip. -/
theorem curve_one (h : |(X.c (s, t)).1 - X.x₀| ≤ 3 * X.r / 4) :
    X.curve σ (s, 1, t) = dipCurve X.x₀ X.r X.ϱ X.c₀ σ (X.c (s, t)).1 := by
  show dipPoint X.x₀ X.r X.ϱ X.c₀ σ (stage₂ 1) (X.c (s, t)) = _
  rw [stage₂_of_one_le le_rfl, dipPoint_one X.r_pos h]

/-- At the stage `1` the middle of the pushed window is the rotated dip. -/
theorem strand_one (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b) (hc : X.Core s t)
    (h : |(X.c (s, t)).1 - X.x₀| ≤ 3 * X.r / 4) :
    X.strand σ (s, 1, t) = ofBox (dipCurve X.x₀ X.r X.ϱ X.c₀ σ (X.c (s, t)).1) := by
  simp only [strand]
  rw [if_pos hc, curve_one h]
  exact X.low s hs _ hc.2 ((abs_dipDepth_le X.ϱ_pos hσ _).trans (by linarith [X.ϱ_pos]))
    ((dipHeight_le_of_abs_le X.c₀_pos X.r_pos hc.2).trans (by linarith [X.c₀_pos]))

/-- At the stage `1` the framing of the middle of the pushed window is the first coordinate
direction, if the turned vector of the event is the direction `(-1, 0)` of the chart. -/
theorem framing_one (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b)
    (hψ : rot ψ₀ X.v₀ = (-1, 0)) (hc : X.Core s t)
    (h : |(X.c (s, t)).1 - X.x₀| ≤ 3 * X.r / 4) :
    X.framing σ ψ₀ (s, 1, t) = (1, 0, 0) := by
  have hr := X.r_pos
  have hϱ := X.ϱ_pos
  have hc₀ := X.c₀_pos
  have h2 : X.frame ψ₀ (s, 1, t) = (0, -1, 0) := by
    show dipFrame X.x₀ X.r X.v₀ ψ₀ (stage₁ 1) (stage₂ 1) (X.c (s, t)) _ _ = _
    rw [stage₁_of_one_le le_rfl, stage₂_of_one_le le_rfl, dipFrame_one X.r_pos (by linarith),
      hψ]
  have hU : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - X.x₀| < X.r ∧ |p.2.1| < X.ϱ ∧ p.2.2 < X.c₀} :=
    (isOpen_lt (by fun_prop) continuous_const).and
      ((isOpen_lt (by fun_prop) continuous_const).and
        (isOpen_lt (by fun_prop) continuous_const))
  have hmem : dipCurve X.x₀ X.r X.ϱ X.c₀ σ (X.c (s, t)).1 ∈
      {p : ℝ × ℝ × ℝ | |p.1 - X.x₀| < X.r ∧ |p.2.1| < X.ϱ ∧ p.2.2 < X.c₀} :=
    ⟨lt_of_le_of_lt h (by linarith),
      lt_of_le_of_lt (abs_dipDepth_le X.ϱ_pos hσ _) (by linarith),
      lt_of_le_of_lt (dipHeight_le_of_abs_le X.c₀_pos X.r_pos hc.2) (by linarith)⟩
  have heq : (fun p => X.Φ (s, p)) =ᶠ[𝓝 (dipCurve X.x₀ X.r X.ϱ X.c₀ σ (X.c (s, t)).1)]
      ofBox := by
    filter_upwards [hU.mem_nhds hmem] with p hp
    exact X.low s hs p hp.1.le hp.2.1.le hp.2.2.le
  simp only [framing]
  rw [if_pos hc, curve_one h, h2, X.fderiv_Φ hs, heq.fderiv_eq, (hasFDerivAt_ofBox _).fderiv]
  simp

/-- Away from the middle of the tube the pushed window stays above the height
`dipHeight c₀ r (15 r / 32)`, if the chart keeps the points of the tube above the collar above
that height. -/
theorem lt_strand_height (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b)
    (hhigh : ∀ p ∈ eventTube X.x₀ X.r X.ϱ X.h₁, X.c₀ ≤ p.2.2 →
      dipHeight X.c₀ X.r (15 * X.r / 32) < (X.Φ (s, p)).2.2)
    (hc : X.Core s t) (h : 3 * X.r / 4 ≤ |(X.c (s, t)).1 - X.x₀|) :
    dipHeight X.c₀ X.r (15 * X.r / 32) < (X.strand σ (s, l, t)).2.2 := by
  obtain ⟨-, h2, -⟩ := X.mem_tube s hs t hc.1 hc.2
  have hmem := X.curve_mem_tube (l := l) hσ hs hc
  have hlt : dipHeight X.c₀ X.r (15 * X.r / 32) < (X.curve σ (s, l, t)).2.2 :=
    lt_dipPoint_height X.r_pos X.c₀_pos (stage₂_nonneg l) (stage₂_le_one l) h h2
  simp only [strand]
  rw [if_pos hc]
  by_cases hle : X.c₀ ≤ (X.curve σ (s, l, t)).2.2
  · exact hhigh _ hmem hle
  · rw [X.low s hs _ hmem.1 hmem.2.1 (not_le.1 hle).le]
    exact hlt

/-- The core of the window of the family lies above the height `dipHeight c₀ r (15 r / 32)`, if
the chart keeps the points of the tube above the collar above that height. -/
theorem lt_height_of_core (hs : s ∈ Ioo X.a X.b)
    (hhigh : ∀ p ∈ eventTube X.x₀ X.r X.ϱ X.h₁, X.c₀ ≤ p.2.2 →
      dipHeight X.c₀ X.r (15 * X.r / 32) < (X.Φ (s, p)).2.2)
    (hc : X.Core s t) : dipHeight X.c₀ X.r (15 * X.r / 32) < (X.γ X.ρ (s, t)).2.2 := by
  obtain ⟨h1, h2, h3⟩ := X.mem_tube s hs t hc.1 hc.2
  rw [X.strand_eq s hs t hc.1 hc.2]
  exact hhigh _ ⟨hc.2, h1.trans (by linarith [X.ϱ_pos]), X.c₀_pos.trans h2, h3⟩ h2.le

/-- Over the cable and near it the pushed window at the stage `1` lies below the height
`dipHeight c₀ r (13 r / 32)`. -/
theorem strand_height_lt (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b) (hc : X.Core s t)
    (h : |(X.c (s, t)).1 - X.x₀| ≤ X.r / 8) :
    (X.strand σ (s, 1, t)).2.2 < dipHeight X.c₀ X.r (13 * X.r / 32) := by
  rw [strand_one hσ hs hc (by linarith [X.r_pos])]
  exact dipHeight_lt_of_abs_le X.c₀_pos X.r_pos h

/-! ### The two sides -/

/-- Away from the cable the pushed window does not depend on the side. -/
theorem strand_congr_sign (σ σ' : ℝ)
    (h : X.Core s t → X.r / 8 ≤ |(X.c (s, t)).1 - X.x₀|) :
    X.strand σ (s, l, t) = X.strand σ' (s, l, t) := by
  simp only [strand]
  split_ifs with hc
  · rw [show X.curve σ (s, l, t) = X.curve σ' (s, l, t) from
      dipPoint_congr_sign X.r_pos σ σ' (h hc)]
  · rfl

/-- Away from the cable the framing of the pushed window does not depend on the side. -/
theorem framing_congr_sign (σ σ' : ℝ)
    (h : X.Core s t → X.r / 8 ≤ |(X.c (s, t)).1 - X.x₀|) :
    X.framing σ ψ₀ (s, l, t) = X.framing σ' ψ₀ (s, l, t) := by
  simp only [framing]
  split_ifs with hc
  · rw [show X.curve σ (s, l, t) = X.curve σ' (s, l, t) from
      dipPoint_congr_sign X.r_pos σ σ' (h hc)]
  · rfl

/-- **The dips of the two sides agree above the cable.** Near every parameter at which the
pushed family of one of the two sides, at the stage `1`, reaches the height
`dipHeight c₀ r (13 r / 32)`, the pushed families of the two sides agree, with the same framing
vectors. -/
theorem strands_agree (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hs : s ∈ Ioo X.a X.b)
    (r : Fin E.graph.ribbons) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : dipHeight X.c₀ X.r (13 * X.r / 32) ≤ (X.strands σ (s, 1) r t).2.2 ∨
      dipHeight X.c₀ X.r (13 * X.r / 32) ≤ (X.strands σ' (s, 1) r t).2.2) :
    X.strands σ (s, 1) r =ᶠ[𝓝 t] X.strands σ' (s, 1) r ∧
      X.framings σ ψ₀ (s, 1) r t = X.framings σ' ψ₀ (s, 1) r t := by
  by_cases hr : r = X.ρ
  · subst hr
    rcases X.core_dichotomy hs t with ⟨htw, hlt⟩ | hfar
    · have hc : X.Core s t := ⟨Ioo_subset_Icc_self htw, hlt.le⟩
      have hgt : X.r / 8 < |(X.c (s, t)).1 - X.x₀| := by
        by_contra hle
        have h1 := strand_height_lt hσ hs hc (not_lt.1 hle)
        have h2 := strand_height_lt hσ' hs hc (not_lt.1 hle)
        rw [strands_self hs ht, strands_self hs ht] at h
        rcases h with h | h <;> linarith
      have hcont : ContinuousAt (fun t' => |(X.c (s, t')).1 - X.x₀|) t :=
        ((continuous_fst.comp (X.contDiff_c hs).continuous).continuousAt.sub
          continuousAt_const).abs
      refine ⟨?_, ?_⟩
      · refine (strands_eventuallyEq hc.mem_Ioo).trans
          (Filter.EventuallyEq.trans ?_ (strands_eventuallyEq hc.mem_Ioo).symm)
        filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with t' ht'
        exact strand_congr_sign σ σ' fun _ => ht'.le
      · rw [framings_self hs ht, framings_self hs ht]
        exact framing_congr_sign σ σ' fun _ => hgt.le
    · have hf : X.Core s t → 15 * X.r / 16 ≤ |(X.c (s, t)).1 - X.x₀| := by
        intro hc
        rcases hfar with h' | h'
        · exact absurd hc.1 h'
        · linarith [X.r_pos]
      refine ⟨(strands_eventuallyEq_of_far hs ht hfar).trans
        (strands_eventuallyEq_of_far hs ht hfar).symm, ?_⟩
      rw [framings_self hs ht, framings_self hs ht, X.framing_of_far hs hf,
        X.framing_of_far hs hf]
  · refine ⟨Filter.EventuallyEq.of_eq (funext fun t' => ?_), ?_⟩
    · rw [strands_of_ne hr, strands_of_ne hr]
    · rw [framings_of_ne hr, framings_of_ne hr]

/-- **The dip of an event, read in a tangle.** Let the diagram `E` be the member of the
parameter `s` of the family of an event, with a collar of the width `c₀` of the event in which
its framing is flat, over a bottom every point of which lies within `r / 16` of the position
`x₀` of the cable or farther than `r` from it; let the chart of the parameter `s` keep the
points of the tube above the collar above the height `dipHeight c₀ r (15 r / 32)`; and let the
turned vector of the event be the direction `(-1, 0)` of the chart. Then every diagram whose
ribbons are the curves of the family with the window of `ρ` pushed to the dip on the side `σ`
has a tangle with a dip in its bottom collar, on the side `σ` of the cable. -/
theorem isLowDip_of_hasStrands (hA : A.IsCentred) (hB : B.IsCentred) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ∈ Ioo X.a X.b) (hψ : rot ψ₀ X.v₀ = (-1, 0))
    (hE : ∀ r t, X.γ r (s, t) = E.strand r t ∧ X.ν r (s, t) = E.framing r t)
    (hcol : E.IsCollar X.c₀)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ X.c₀ → E.framing r t = (1, 0, 0))
    (hhigh : ∀ p ∈ eventTube X.x₀ X.r X.ϱ X.h₁, X.c₀ ≤ p.2.2 →
      dipHeight X.c₀ X.r (15 * X.r / 32) < (X.Φ (s, p)).2.2)
    (hpts : ∀ a ∈ A.pts, |a.1.2 - X.x₀| ≤ X.r / 16 ∨ X.r < |a.1.2 - X.x₀|)
    {F : Diagram A B} (h0 : F.graph.coupons = 0)
    (hF : F.HasStrands E.graph (X.strands σ (s, 1)) (X.framings σ ψ₀ (s, 1))) :
    (F.tangle h0 hA hB).IsLowDip
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (q.1 < X.x₀ - X.r))
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
        decide (|q.1 - X.x₀| ≤ X.r / 16))
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (X.x₀ + X.r < q.1))
      X.x₀ X.r X.ϱ X.c₀ (outward (!E.graph.dir X.ρ) * X.e) σ := by
  have hwin : ∀ t ∈ Icc X.t₁ X.t₂, t ∈ Icc (0 : ℝ) 1 := fun t ht => X.mem_Icc_of_mem_window ht
  have hdip : ∀ t ∈ Icc X.t₁ X.t₂, |(X.c (s, t)).1 - X.x₀| ≤ 3 * X.r / 4 →
      X.strands σ (s, 1) X.ρ t = ofBox (dipCurve X.x₀ X.r X.ϱ X.c₀ σ (X.c (s, t)).1) ∧
        X.framings σ ψ₀ (s, 1) X.ρ t = (1, 0, 0) := by
    intro t ht h
    have hc : X.Core s t := ⟨ht, h.trans (by linarith [X.r_pos])⟩
    rw [strands_self hs (hwin t ht), framings_self hs (hwin t ht)]
    exact ⟨strand_one hσ hs hc h, framing_one hσ hs hψ hc h⟩
  have hup : ∀ t ∈ Icc X.t₁ X.t₂, 3 * X.r / 4 ≤ |(X.c (s, t)).1 - X.x₀| →
      |(X.c (s, t)).1 - X.x₀| ≤ X.r →
      dipHeight X.c₀ X.r (15 * X.r / 32) < (X.strands σ (s, 1) X.ρ t).2.2 := by
    intro t ht h1 h2
    rw [strands_self hs (hwin t ht)]
    exact lt_strand_height hσ hs hhigh ⟨ht, h2⟩ h1
  have hoff : ∀ r' t', t' ∈ Icc (0 : ℝ) 1 →
      ¬(r' = X.ρ ∧ t' ∈ Icc X.t₁ X.t₂ ∧ |(X.c (s, t')).1 - X.x₀| ≤ X.r) →
      X.strands σ (s, 1) r' =ᶠ[𝓝 t'] E.strand r' ∧
        X.framings σ ψ₀ (s, 1) r' =ᶠ[𝓝 t'] E.framing r' := by
    intro r' t' ht' hn
    have eγ : (fun t => X.γ r' (s, t)) = E.strand r' := funext fun t => (hE r' t).1
    have eν : (fun t => X.ν r' (s, t)) = E.framing r' := funext fun t => (hE r' t).2
    by_cases hr : r' = X.ρ
    · subst hr
      have hfar : t' ∉ Icc X.t₁ X.t₂ ∨ X.r ≤ |(X.c (s, t')).1 - X.x₀| := by
        by_cases hw : t' ∈ Icc X.t₁ X.t₂
        · exact Or.inr (not_le.1 fun hle => hn ⟨rfl, hw, hle⟩).le
        · exact Or.inl hw
      rw [← eγ, ← eν]
      exact ⟨strands_eventuallyEq_of_far hs ht' hfar, framings_eventuallyEq_of_far hs ht' hfar⟩
    · rw [← eγ, ← eν]
      exact ⟨Filter.EventuallyEq.of_eq (funext fun t => strands_of_ne hr σ (s, 1) t),
        Filter.EventuallyEq.of_eq (funext fun t => framings_of_ne hr σ ψ₀ (s, 1) t)⟩
  have hEh : ∀ t ∈ Icc X.t₁ X.t₂, |(X.c (s, t)).1 - X.x₀| ≤ X.r →
      dipHeight X.c₀ X.r (15 * X.r / 32) < (E.strand X.ρ t).2.2 := by
    intro t ht h
    rw [← (hE X.ρ t).1]
    exact lt_height_of_core hs hhigh ⟨ht, h⟩
  exact isLowDip_tangleVia h0 hA hB hF hcol hflat X.ρ X.t₁_pos.le X.t₁_le X.t₂_lt.le
    (X := fun t => (X.c (s, t)).1) X.r_pos X.ϱ_pos X.e_eq hσ (X.pos_deriv s hs) (X.left s hs)
    (X.right s hs) hdip hup hoff hEh hpts F.graph.arcEquiv F.graph.circleEquiv

end CableEvent

/-- **The reduction of an event to the dip.** Let `X` be an event in normal form of a family of
framed curves numbered by the ribbons of the diagram `E` without coupons, between centred
boundaries. Suppose that the window of the ribbon `ρ` passes the cable on the side `σ` at the
parameter `s₁` and on the other side at the parameter `s₂`; that `E` is the member of the
parameter `s₂` of the family, with a collar of the width `c₀` of the event in which its framing
is flat, over a bottom every point of which lies within `r / 16` of the position `x₀` of the
cable or farther than `r` from it; that the chart of the parameter `s₂` keeps the points of the
tube above the collar above the height `dipHeight c₀ r (15 r / 32)`; and that the diagram `E'`
without coupons has the curves and the framings of the parameter `s₁`. Then there are diagrams
`F₁` and `F₂` without coupons with the classes of tangles of `E'` and of `E`, whose tangles have
a dip in the bottom collar, on the side `σ` of the cable for `F₁` and on the side `-σ` for `F₂`,
over the same points of the bottom, and have the same points with directions and the same points
with framing vectors from the height `dipHeight c₀ r (13 r / 32)` on. -/
theorem CableEvent.exists_isLowDip {E : Diagram A B} (X : E.CableEvent) (hA : A.IsCentred)
    (hB : B.IsCentred) (h0 : E.graph.coupons = 0) {σ s₁ s₂ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs₁ : s₁ ∈ Ioo X.a X.b) (hs₂ : s₂ ∈ Ioo X.a X.b)
    (hside₁ : ∀ t ∈ Icc X.t₁ X.t₂, |(X.c (s₁, t)).1 - X.x₀| ≤ X.r / 16 →
      0 < σ * (X.c (s₁, t)).2.1)
    (hside₂ : ∀ t ∈ Icc X.t₁ X.t₂, |(X.c (s₂, t)).1 - X.x₀| ≤ X.r / 16 →
      σ * (X.c (s₂, t)).2.1 < 0)
    (hE : ∀ r t, X.γ r (s₂, t) = E.strand r t ∧ X.ν r (s₂, t) = E.framing r t)
    (hcol : E.IsCollar X.c₀)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ X.c₀ → E.framing r t = (1, 0, 0))
    (hhigh : ∀ p ∈ eventTube X.x₀ X.r X.ϱ X.h₁, X.c₀ ≤ p.2.2 →
      TangleB.dipHeight X.c₀ X.r (15 * X.r / 32) < (X.Φ (s₂, p)).2.2)
    (hpts : ∀ a ∈ A.pts, |a.1.2 - X.x₀| ≤ X.r / 16 ∨ X.r < |a.1.2 - X.x₀|)
    {E' : Diagram A B} (h0' : E'.graph.coupons = 0)
    (hE' : E'.HasStrands E.graph (fun r t => X.γ r (s₁, t)) fun r t => X.ν r (s₁, t)) :
    ∃ (F₁ F₂ : Diagram A B) (h₁ : F₁.graph.coupons = 0) (h₂ : F₂.graph.coupons = 0),
      E'.tangleClass h0' hA hB = F₁.tangleClass h₁ hA hB ∧
      E.tangleClass h0 hA hB = F₂.tangleClass h₂ hA hB ∧
      (F₁.tangle h₁ hA hB).IsLowDip
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
          decide (q.1 < X.x₀ - X.r))
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
          decide (|q.1 - X.x₀| ≤ X.r / 16))
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
          decide (X.x₀ + X.r < q.1))
        X.x₀ X.r X.ϱ X.c₀ (outward (!E.graph.dir X.ρ) * X.e) σ ∧
      (F₂.tangle h₂ hA hB).IsLowDip
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
          decide (q.1 < X.x₀ - X.r))
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
          decide (|q.1 - X.x₀| ≤ X.r / 16))
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q =>
          decide (X.x₀ + X.r < q.1))
        X.x₀ X.r X.ϱ X.c₀ (outward (!E.graph.dir X.ρ) * X.e) (-σ) ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        TangleB.dipHeight X.c₀ X.r (13 * X.r / 32) ≤ q.1.2.2 →
        (q ∈ (F₁.tangle h₁ hA hB).toTangleB.orientedCarrier ↔
            q ∈ (F₂.tangle h₂ hA hB).toTangleB.orientedCarrier) ∧
          (q ∈ (F₁.tangle h₁ hA hB).framing ↔ q ∈ (F₂.tangle h₂ hA hB).framing) := by
  obtain ⟨ψ₀, hψ⟩ := ChartDip.exists_rot_eq X.v₀_unit
  have hσ' : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hI0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hI1 : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  -- down the tube on the side `σ`, at the parameter `s₁`
  have hπ₁ : ContDiff ℝ ∞ fun τ : ℝ => (s₁, τ) := contDiff_const.prodMk contDiff_id
  have hm₁ : ∀ x ∈ Ioo (-1 : ℝ) 2, ((fun τ : ℝ => (s₁, τ)) x).1 ∈ Ioo X.a X.b :=
    fun _ _ => hs₁
  have hadm₁ : ∀ x ∈ Ioo (-1 : ℝ) 2,
      X.Admissible σ ((fun τ : ℝ => (s₁, τ)) x).1 ((fun τ : ℝ => (s₁, τ)) x).2 :=
    fun x _ t hc h16 => Or.inr (hside₁ t hc.1 h16)
  obtain ⟨G₁, G₁', k₁, k₁', -, -, iso₁⟩ :=
    X.exists_fixedEndIsotopic hA hB h0 hσ ψ₀ hπ₁ hm₁ hadm₁ hI0 hI1
  -- from `s₁` to `s₂` along the dip on the side `σ`
  have hπ₂ : ContDiff ℝ ∞ fun τ : ℝ => (τ, (1 : ℝ)) := contDiff_id.prodMk contDiff_const
  have hm₂ : ∀ x ∈ Ioo X.a X.b, ((fun τ : ℝ => (τ, (1 : ℝ))) x).1 ∈ Ioo X.a X.b :=
    fun _ hx => hx
  have hadm₂ : ∀ x ∈ Ioo X.a X.b,
      X.Admissible σ ((fun τ : ℝ => (τ, (1 : ℝ))) x).1 ((fun τ : ℝ => (τ, (1 : ℝ))) x).2 :=
    fun x _ t _ _ => Or.inl (ChartDip.stage₂_of_one_le le_rfl)
  obtain ⟨G₂, G₂', k₂, k₂', -, -, iso₂⟩ :=
    X.exists_fixedEndIsotopic hA hB h0 hσ ψ₀ hπ₂ hm₂ hadm₂ hs₁ hs₂
  -- down the tube on the side `-σ`, at the parameter `s₂`
  have hπ₃ : ContDiff ℝ ∞ fun τ : ℝ => (s₂, τ) := contDiff_const.prodMk contDiff_id
  have hm₃ : ∀ x ∈ Ioo (-1 : ℝ) 2, ((fun τ : ℝ => (s₂, τ)) x).1 ∈ Ioo X.a X.b :=
    fun _ _ => hs₂
  have hadm₃ : ∀ x ∈ Ioo (-1 : ℝ) 2,
      X.Admissible (-σ) ((fun τ : ℝ => (s₂, τ)) x).1 ((fun τ : ℝ => (s₂, τ)) x).2 := by
    intro x _ t hc h16
    refine Or.inr ?_
    rw [neg_mul, neg_pos]
    exact hside₂ t hc.1 h16
  obtain ⟨G₃, G₃', k₃, k₃', -, -, iso₃⟩ :=
    X.exists_fixedEndIsotopic hA hB h0 hσ' ψ₀ hπ₃ hm₃ hadm₃ hI0 hI1
  -- the diagrams have no coupons
  have g₁ : G₁.graph.coupons = 0 := by rw [k₁.1]; exact h0
  have g₁' : G₁'.graph.coupons = 0 := by rw [k₁'.1]; exact h0
  have g₂ : G₂.graph.coupons = 0 := by rw [k₂.1]; exact h0
  have g₂' : G₂'.graph.coupons = 0 := by rw [k₂'.1]; exact h0
  have g₃ : G₃.graph.coupons = 0 := by rw [k₃.1]; exact h0
  have g₃' : G₃'.graph.coupons = 0 := by rw [k₃'.1]; exact h0
  -- the stage `0` is the family itself
  have j₁ : G₁.HasStrands E.graph (fun r t => X.γ r (s₁, t)) fun r t => X.ν r (s₁, t) := by
    have h := k₁
    rwa [show X.strands σ ((fun τ : ℝ => (s₁, τ)) 0) = fun r t => X.γ r (s₁, t) from
      CableEvent.strands_of_nonpos hs₁ le_rfl,
      show X.framings σ ψ₀ ((fun τ : ℝ => (s₁, τ)) 0) = fun r t => X.ν r (s₁, t) from
      CableEvent.framings_of_nonpos hs₁ le_rfl] at h
  have j₃ : G₃.HasStrands E.graph (fun r t => X.γ r (s₂, t)) fun r t => X.ν r (s₂, t) := by
    have h := k₃
    rwa [show X.strands (-σ) ((fun τ : ℝ => (s₂, τ)) 0) = fun r t => X.γ r (s₂, t) from
      CableEvent.strands_of_nonpos hs₂ le_rfl,
      show X.framings (-σ) ψ₀ ((fun τ : ℝ => (s₂, τ)) 0) = fun r t => X.ν r (s₂, t) from
      CableEvent.framings_of_nonpos hs₂ le_rfl] at h
  have jE : E.HasStrands E.graph (fun r t => X.γ r (s₂, t)) fun r t => X.ν r (s₂, t) :=
    ⟨rfl, fun r t => ⟨(hE r t).1.symm, (hE r t).2.symm⟩⟩
  -- the classes
  have c₁ : E'.tangleClass h0' hA hB = G₁.tangleClass g₁ hA hB :=
    hE'.tangleClass_eq j₁ h0' g₁ hA hB
  have c₂ : G₁.tangleClass g₁ hA hB = G₁'.tangleClass g₁' hA hB :=
    tangleClass_eq_of_forall_fixedEndIsotopic k₁.1 k₁'.1 g₁ g₁' hA hB @iso₁
  have c₃ : G₁'.tangleClass g₁' hA hB = G₂.tangleClass g₂ hA hB :=
    k₁'.tangleClass_eq k₂ g₁' g₂ hA hB
  have c₄ : G₂.tangleClass g₂ hA hB = G₂'.tangleClass g₂' hA hB :=
    tangleClass_eq_of_forall_fixedEndIsotopic k₂.1 k₂'.1 g₂ g₂' hA hB @iso₂
  have c₅ : E.tangleClass h0 hA hB = G₃.tangleClass g₃ hA hB :=
    jE.tangleClass_eq j₃ h0 g₃ hA hB
  have c₆ : G₃.tangleClass g₃ hA hB = G₃'.tangleClass g₃' hA hB :=
    tangleClass_eq_of_forall_fixedEndIsotopic k₃.1 k₃'.1 g₃ g₃' hA hB @iso₃
  refine ⟨G₂', G₃', g₂', g₃', c₁.trans (c₂.trans (c₃.trans c₄)), c₅.trans c₆,
    CableEvent.isLowDip_of_hasStrands hA hB hσ hs₂ hψ hE hcol hflat hhigh hpts g₂' k₂',
    CableEvent.isLowDip_of_hasStrands hA hB hσ' hs₂ hψ hE hcol hflat hhigh hpts g₃' k₃',
    fun q hq => ?_⟩
  exact HasStrands.tangleVia_agree k₂' k₃' g₂' g₃' hA hB hA hB
    (fun r t ht h => CableEvent.strands_agree hσ hσ' hs₂ r ht h) G₂'.graph.arcEquiv
    G₂'.graph.circleEquiv G₃'.graph.arcEquiv G₃'.graph.circleEquiv q hq

end Diagram

end RibbonGraphB

end
