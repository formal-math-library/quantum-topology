/-
Other curves, framings and squares for a ribbon diagram with the same figure, and the two smooth
families of diagrams that lead from the diagram to the diagram with the new data.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Reframing
import Canon.Lemmas.RibbonGraph.EvalLaws.Prolongation
import Canon.Lemmas.RibbonGraph.EvalLaws.DiagramFamily
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence

/-!
# Reshaping a ribbon diagram

A figure in space is presented by many ribbon diagrams on one coloured ribbon graph: the ribbons
can be run at other speeds, the framing vectors can be replaced by others in the same classes,
and the curves and squares can be prolonged otherwise beyond `[0, 1]` and the unit square. A
reshaping of a diagram `D` is such other data. This file joins `D` to a diagram with the data of
a reshaping by two smooth families of diagrams: in the first the data of `D` are moved to the
new data run at the old speeds, and in the second the speeds are changed.

## Main definitions and results

* `RibbonGraphB.Diagram.Reshaping`: other curves, framings and squares with the same figure.
* `RibbonGraphB.Diagram.Reshaping.mixFamily`: the family from `D` to the new data at the old
  speeds.
* `RibbonGraphB.Diagram.Reshaping.speedFamily`: the family that changes the speeds.
* `RibbonGraphB.Diagram.Reshaping.mixFamily_diagram_zero`, `mixFamily_diagram_one`,
  `speedFamily_diagram_one`: the ends of the two families.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A curve that ends vertically still does so after a change of parameter that is continuous,
keeps the end and maps `[0, 1]` to itself. -/
theorem IsVerticalEnd.comp_param {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd γ ν e top p v) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hl : ψ (level e) = level e) (hm : MapsTo ψ (Icc 0 1) (Icc 0 1)) :
    IsVerticalEnd (fun s => γ (ψ s)) (fun s => ν (ψ s)) e top p v := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp only [hl]; exact h1, by simp only [hl]; exact h2, ?_⟩
  have ht : Tendsto ψ (𝓝[Icc 0 1] (level e)) (𝓝[Icc 0 1] (level e)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (hψ.tendsto (level e)).mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1))
      rwa [hl] at this
    · exact eventually_mem_nhdsWithin.mono fun s hs => hm hs
  filter_upwards [ht.eventually h3] with s hs
  simp only [hl]
  exact hs

/-- A convex combination of the number one and a positive number is positive. -/
theorem mix_pos {l b : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hb : 0 < b) : 0 < 1 - l + l * b := by
  rcases le_total b 1 with h | h
  · nlinarith
  · nlinarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

namespace Diagram

/-- **A reshaping of a ribbon diagram**: other smooth curves, framings and squares for its
ribbons and coupons, with changes of parameter `φ r` of `[0, 1]` that keep the ends and have
positive derivative, such that the new curve of a ribbon at the parameter `φ r s` is at the point
of the ribbon with the parameter `s`, the new framing vector there is a positive multiple of the
framing vector of the ribbon up to a multiple of the velocity, the new squares are the squares of
the coupons on the unit square, and the new curves end vertically at the free ends as the
ribbons do. -/
structure Reshaping (D : Diagram A B) where
  /-- The new curves. -/
  strand : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The new framings. -/
  framing : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The new squares. -/
  plaque : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The changes of parameter. -/
  φ : Fin D.graph.ribbons → ℝ → ℝ
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (strand r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (framing r)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (plaque c)
  φ_contDiff : ∀ r, ContDiff ℝ ∞ (φ r)
  φ_zero : ∀ r, φ r 0 = 0
  φ_one : ∀ r, φ r 1 = 1
  φ_mem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, φ r s ∈ Icc (0 : ℝ) 1
  deriv_φ_pos : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (φ r) s
  strand_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, strand r (φ r s) = D.strand r s
  framing_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
    framing r (φ r s) = b • D.framing r s + c • deriv (D.strand r) s
  plaque_eq : ∀ c, ∀ q ∈ unitSquare, plaque c q = D.plaque c q
  vertical : ∀ b, D.graph.IsFree b → ∀ top p v,
    IsVerticalEnd (D.strand b.1) (D.framing b.1) b.2 top p v →
      IsVerticalEnd (strand b.1) (framing b.1) b.2 top p v

namespace Reshaping

variable {D : Diagram A B} (Q : D.Reshaping)

/-- The change of parameter of a ribbon keeps both ends of `[0, 1]`. -/
theorem φ_level (r : Fin D.graph.ribbons) (e : Bool) : Q.φ r (level e) = level e := by
  cases e
  · exact Q.φ_zero r
  · exact Q.φ_one r

/-! ### The family from the diagram to the new data at the old speeds -/

/-- The curves of the first family: at the time `t` the curve of a ribbon is between the ribbon
and the new curve run at the speed of the ribbon. The time is clamped to `[0, 1]`. -/
def mixStrand (r : Fin D.graph.ribbons) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - Real.smoothTransition p.1) • D.strand r p.2 +
    Real.smoothTransition p.1 • Q.strand r (Q.φ r p.2)

/-- The framings of the first family. -/
def mixFraming (r : Fin D.graph.ribbons) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - Real.smoothTransition p.1) • D.framing r p.2 +
    Real.smoothTransition p.1 • Q.framing r (Q.φ r p.2)

/-- The squares of the first family. -/
def mixPlaque (c : Fin D.graph.coupons) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - Real.smoothTransition p.1) • D.plaque c p.2 + Real.smoothTransition p.1 • Q.plaque c p.2

/-- The curves of the first family are smooth jointly in the time and the parameter. -/
theorem contDiff_mixStrand (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (Q.mixStrand r) := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hl).smul ((D.strand_contDiff r).comp contDiff_snd)).add
    (hl.smul ((Q.strand_contDiff r).comp ((Q.φ_contDiff r).comp contDiff_snd)))

/-- The framings of the first family are smooth jointly in the time and the parameter. -/
theorem contDiff_mixFraming (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (Q.mixFraming r) := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hl).smul ((D.framing_contDiff r).comp contDiff_snd)).add
    (hl.smul ((Q.framing_contDiff r).comp ((Q.φ_contDiff r).comp contDiff_snd)))

/-- The squares of the first family are smooth jointly in the time and the point. -/
theorem contDiff_mixPlaque (c : Fin D.graph.coupons) : ContDiff ℝ ∞ (Q.mixPlaque c) := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hl).smul ((D.plaque_contDiff c).comp contDiff_snd)).add
    (hl.smul ((Q.plaque_contDiff c).comp contDiff_snd))

/-- On `[0, 1]` the curves of the first family are the ribbons of the diagram. -/
theorem mixStrand_eq (r : Fin D.graph.ribbons) (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Q.mixStrand r (t, s) = D.strand r s := by
  simp only [mixStrand, Q.strand_eq r s hs]
  rw [← add_smul, sub_add_cancel, one_smul]

/-- On the unit square the squares of the first family are the squares of the diagram. -/
theorem mixPlaque_eq (c : Fin D.graph.coupons) (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Q.mixPlaque c (t, q) = D.plaque c q := by
  simp only [mixPlaque, Q.plaque_eq c q hq]
  rw [← add_smul, sub_add_cancel, one_smul]

/-- The framings of the first family at a time, as a reframing of the diagram. -/
def reframing (hann : ∀ r, D.graph.annular r = false) (t : ℝ) : D.Reframing where
  framing r s := Q.mixFraming r (t, s)
  framing_contDiff r := (Q.contDiff_mixFraming r).comp (contDiff_prodMk_right t)
  framing_eq r s hs := by
    obtain ⟨b, hb, c, h⟩ := Q.framing_eq r s hs
    refine ⟨1 - Real.smoothTransition t + Real.smoothTransition t * b,
      mix_pos (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t) hb,
      Real.smoothTransition t * c, ?_⟩
    simp only [mixFraming, h]
    module
  periodic r hr := absurd hr (by simp [hann r])
  vertical b hb top p v h := by
    have h' := (Q.vertical b hb top p v h).comp_param (Q.φ_contDiff b.1).continuous
      (Q.φ_level b.1 b.2) (Q.φ_mem b.1)
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨-, h2', h3'⟩ := h'
    have e : Q.mixFraming b.1 (t, level b.2) = (v.1, v.2, 0) := by
      simp only [mixFraming, h2, h2']
      rw [← add_smul, sub_add_cancel, one_smul]
    refine ⟨h1, e, ?_⟩
    filter_upwards [h3, h3'] with s hs hs'
    refine ⟨hs.1, hs.2.1, ?_⟩
    rw [e]
    simp only [mixFraming, hs.2.2, hs'.2.2, h2, h2']
    rw [← add_smul, sub_add_cancel, one_smul]

/-- The data of the first family at a time, as a prolongation of the reframed diagram. -/
def prolongation (hann : ∀ r, D.graph.annular r = false) (t : ℝ) :
    (Q.reframing hann t).diagram.Prolongation where
  strand r s := Q.mixStrand r (t, s)
  framing r s := Q.mixFraming r (t, s)
  plaque c q := Q.mixPlaque c (t, q)
  strand_contDiff r := (Q.contDiff_mixStrand r).comp (contDiff_prodMk_right t)
  framing_contDiff r := (Q.contDiff_mixFraming r).comp (contDiff_prodMk_right t)
  plaque_contDiff c := (Q.contDiff_mixPlaque c).comp (contDiff_prodMk_right t)
  strand_eq r _ hs := Q.mixStrand_eq r t hs
  framing_eq _ _ _ := rfl
  plaque_eq c _ hq := Q.mixPlaque_eq c t hq
  periodic r hr := absurd hr (by simp [hann r])

/-- **The first family**: from the diagram to the new data run at the speeds of the ribbons of
the diagram. All its diagrams have the figure of the diagram. -/
def mixFamily (hann : ∀ r, D.graph.annular r = false) : Family A B univ where
  graph := D.graph
  colouring := D.colouring
  strand := Q.mixStrand
  framing := Q.mixFraming
  plaque := Q.mixPlaque
  strand_contDiffOn r := (Q.contDiff_mixStrand r).contDiffOn
  framing_contDiffOn r := (Q.contDiff_mixFraming r).contDiffOn
  plaque_contDiffOn c := (Q.contDiff_mixPlaque c).contDiffOn
  exists_diagram t _ := ⟨(Q.prolongation hann t).diagram, rfl⟩


/-! ### The family that changes the speeds -/

/-- The changes of parameter of the second family: at the time `t`, between the change of
parameter of the reshaping and the identity. The time is clamped to `[0, 1]`. -/
def param (t : ℝ) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition t) * Q.φ r s + Real.smoothTransition t * s

/-- The changes of parameter of the second family are smooth jointly in the time and the parameter.
-/
theorem contDiff_param (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => Q.param p.1 r p.2 := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hl).mul ((Q.φ_contDiff r).comp contDiff_snd)).add
    (hl.mul contDiff_snd)

/-- At every time the change of parameter of the second family is smooth. -/
theorem contDiff_param_right (t : ℝ) (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (Q.param t r) :=
  (Q.contDiff_param r).comp (contDiff_prodMk_right t)

/-- The changes of parameter of the second family keep `0`. -/
theorem param_zero (t : ℝ) (r : Fin D.graph.ribbons) : Q.param t r 0 = 0 := by
  simp [param, Q.φ_zero r]

/-- The changes of parameter of the second family keep `1`. -/
theorem param_one (t : ℝ) (r : Fin D.graph.ribbons) : Q.param t r 1 = 1 := by
  simp [param, Q.φ_one r]

/-- The changes of parameter of the second family keep both ends of `[0, 1]`. -/
theorem param_level (t : ℝ) (r : Fin D.graph.ribbons) (e : Bool) :
    Q.param t r (level e) = level e := by
  cases e
  · exact Q.param_zero t r
  · exact Q.param_one t r

/-- The changes of parameter of the second family map `[0, 1]` to itself. -/
theorem param_mem (t : ℝ) (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Q.param t r s ∈ Icc (0 : ℝ) 1 := by
  have h := Q.φ_mem r s hs
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  unfold param
  constructor
  · have := mul_nonneg (sub_nonneg.2 h1) h.1
    have := mul_nonneg h0 hs.1
    linarith
  · have := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.2 h1)
    have := mul_le_mul_of_nonneg_left hs.2 h0
    linarith

/-- The derivative of the change of parameter at the time `t` is the combination of the derivative
of `Q.φ r` and the number one with the weights `1 - Real.smoothTransition t` and
`Real.smoothTransition t`. -/
theorem deriv_param (t : ℝ) (r : Fin D.graph.ribbons) (s : ℝ) :
    deriv (Q.param t r) s =
      (1 - Real.smoothTransition t) * deriv (Q.φ r) s + Real.smoothTransition t := by
  have hφ : HasDerivAt (Q.φ r) (deriv (Q.φ r) s) s :=
    ((Q.φ_contDiff r).differentiable (by simp)).differentiableAt.hasDerivAt
  have h : HasDerivAt (Q.param t r)
      ((1 - Real.smoothTransition t) * deriv (Q.φ r) s + Real.smoothTransition t * 1) s :=
    (hφ.const_mul (1 - Real.smoothTransition t)).add
      ((hasDerivAt_id s).const_mul (Real.smoothTransition t))
  rw [h.deriv, mul_one]

/-- The changes of parameter of the second family have positive derivative on `[0, 1]`. -/
theorem deriv_param_pos (t : ℝ) (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < deriv (Q.param t r) s := by
  have h := mix_pos (sub_nonneg.2 (Real.smoothTransition.le_one t))
    (sub_le_self 1 (Real.smoothTransition.nonneg t)) (Q.deriv_φ_pos r s hs)
  rw [deriv_param]
  linarith

/-- At every time the change of parameter of the second family is a bijection of `[0, 1]` onto
itself. -/
theorem bijOn_param (t : ℝ) (r : Fin D.graph.ribbons) :
    BijOn (Q.param t r) (Icc 0 1) (Icc 0 1) := by
  have hc : ContinuousOn (Q.param t r) (Icc 0 1) :=
    (Q.contDiff_param_right t r).continuous.continuousOn
  refine ⟨fun s hs => Q.param_mem t r hs, ?_, ?_⟩
  · refine (strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc fun x hx => ?_).injOn
    exact Q.deriv_param_pos t r (interior_subset hx)
  · have h := intermediate_value_Icc zero_le_one hc
    rwa [Q.param_zero, Q.param_one] at h


variable (hann : ∀ r, D.graph.annular r = false) {X : Diagram A B}
  (hX : X.shape = ⟨D.graph, D.colouring, Q.strand, Q.framing, Q.plaque⟩)

/-- The ribbons of a diagram with the data of the reshaping, run at the speeds of the second
family at a time. -/
def reparam (t : ℝ) : (X.ofShape _ hX).Reparam where
  strand r s := Q.strand r (Q.param t r s)
  framing r s := Q.framing r (Q.param t r s)
  φ := Q.param t
  strand_contDiff r := (Q.strand_contDiff r).comp (Q.contDiff_param_right t r)
  framing_contDiff r := (Q.framing_contDiff r).comp (Q.contDiff_param_right t r)
  bijOn := Q.bijOn_param t
  φ_zero := Q.param_zero t
  φ_one := Q.param_one t
  strand_eq _ _ _ := rfl
  framing_eq _ _ _ := rfl
  deriv_eq r s hs := ⟨deriv (Q.param t r) s, Q.deriv_param_pos t r hs,
    deriv.scomp s ((Q.strand_contDiff r).differentiable (by simp)).differentiableAt
      ((Q.contDiff_param_right t r).differentiable (by simp)).differentiableAt⟩
  periodic r hr := absurd ((hann r).symm.trans hr) Bool.false_ne_true
  vertical b _ top p v h := h.comp_param (Q.contDiff_param_right t b.1).continuous
    (Q.param_level t b.1 b.2) fun _ hs => Q.param_mem t b.1 hs

/-- **The second family**: a diagram with the data of the reshaping, with its ribbons run from
the speeds of the ribbons of the diagram to their own speeds. All its diagrams have the figure
of the diagram. -/
def speedFamily : Family A B univ where
  graph := D.graph
  colouring := D.colouring
  strand r p := Q.strand r (Q.param p.1 r p.2)
  framing r p := Q.framing r (Q.param p.1 r p.2)
  plaque c p := Q.plaque c p.2
  strand_contDiffOn r := ((Q.strand_contDiff r).comp (Q.contDiff_param r)).contDiffOn
  framing_contDiffOn r := ((Q.framing_contDiff r).comp (Q.contDiff_param r)).contDiffOn
  plaque_contDiffOn c := ((Q.plaque_contDiff c).comp contDiff_snd).contDiffOn
  exists_diagram t _ := ⟨(Q.reparam hann hX t).diagram, rfl⟩

/-! ### The ends of the two families -/

/-- The first family starts at the diagram. -/
theorem mixFamily_diagram_zero : (Q.mixFamily hann).diagram 0 (mem_univ 0) = D := by
  refine ((Q.mixFamily hann).eq_diagram (mem_univ 0) ?_).symm
  show (⟨D.graph, D.colouring, D.strand, D.framing, D.plaque⟩ : Shape C) =
    ⟨D.graph, D.colouring, fun r s => Q.mixStrand r (0, s), fun r s => Q.mixFraming r (0, s),
      fun c q => Q.mixPlaque c (0, q)⟩
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    funext r s <;>
    simp [mixStrand, mixFraming, mixPlaque, Real.smoothTransition.zero]

/-- The first family ends where the second family starts. -/
theorem mixFamily_diagram_one : (Q.mixFamily hann).diagram 1 (mem_univ 1) =
    (Q.speedFamily hann hX).diagram 0 (mem_univ 0) := by
  refine (Q.speedFamily hann hX).eq_diagram (mem_univ 0) ?_
  show (⟨D.graph, D.colouring, fun r s => Q.mixStrand r (1, s),
      fun r s => Q.mixFraming r (1, s), fun c q => Q.mixPlaque c (1, q)⟩ : Shape C) =
    ⟨D.graph, D.colouring, fun r s => Q.strand r (Q.param 0 r s),
      fun r s => Q.framing r (Q.param 0 r s), fun c q => Q.plaque c q⟩
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    funext r s <;>
    simp [mixStrand, mixFraming, mixPlaque, param, Real.smoothTransition.zero,
      Real.smoothTransition.one]

/-- The second family ends at the diagram with the data of the reshaping. -/
theorem speedFamily_diagram_one : (Q.speedFamily hann hX).diagram 1 (mem_univ 1) = X := by
  refine ((Q.speedFamily hann hX).eq_diagram (mem_univ 1) ?_).symm
  rw [hX]
  show (⟨D.graph, D.colouring, Q.strand, Q.framing, Q.plaque⟩ : Shape C) =
    ⟨D.graph, D.colouring, fun r s => Q.strand r (Q.param 1 r s),
      fun r s => Q.framing r (Q.param 1 r s), fun c q => Q.plaque c q⟩
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    funext r s <;> simp [param, Real.smoothTransition.one]

end Reshaping

end Diagram

end RibbonGraphB
