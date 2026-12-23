/-
The diagram cut along a separated system of tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.CutPath

/-!
# The cut diagram

For a separated system of tails of a ribbon diagram and a fine splicing width, the ribbons cut along
the tails form a ribbon diagram without coupons. Its top is the top of the diagram, and its
bottom consists of the bottom of the diagram and of the feet of the tails.

## Main definitions and results

* `RibbonGraphB.Diagram.TailSystem.bottom`: the bottom of the cut diagram, a boundary whose
  points are the points of the bottom of the diagram and the feet.
* `RibbonGraphB.Diagram.TailSystem.cutDiagram`: the cut diagram.
* `RibbonGraphB.Diagram.TailSystem.hasStrands_cutDiagram`: its graph is the graph of the diagram
  without the coupons, and its ribbons are the cut ribbons.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem) {δ η : ℝ}

/-! ### Annuli -/

/-- A ribbon that is an annulus is not changed by the cut. -/
theorem cutPath_of_annular (δ : ℝ) {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true) :
    τ.cutPath δ r = D.strand r := by
  have h : ∀ e, D.graph.legOf (r, e) = none := fun e =>
    D.graph.legOf_eq_none_iff.2 fun c top => D.graph.annular_not_leg r e c top hr
  funext u
  simp [cutPath, τ.endOn_of_none (h true), τ.endOn_of_none (h false)]

theorem cutFramePath_of_annular (δ : ℝ) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) : τ.cutFramePath δ r = D.framing r := by
  have h : ∀ e, D.graph.legOf (r, e) = none := fun e =>
    D.graph.legOf_eq_none_iff.2 fun c top => D.graph.annular_not_leg r e c top hr
  funext u
  simp [cutFramePath, τ.endOn_of_none (h true), τ.endOn_of_none (h false)]

theorem cutParam_of_annular {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true) (s : ℝ) :
    τ.cutParam r s = s := by
  have h : ∀ e, D.graph.legOf (r, e) = none := fun e =>
    D.graph.legOf_eq_none_iff.2 fun c top => D.graph.annular_not_leg r e c top hr
  simp [cutParam, τ.endLead_of_none (h true), τ.endLead_of_none (h false)]

theorem cutStrand_of_annular (δ : ℝ) {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true) :
    τ.cutStrand δ r = D.strand r := by
  funext s
  rw [cutStrand, τ.cutParam_of_annular hr, τ.cutPath_of_annular δ hr]

theorem cutFraming_of_annular (δ : ℝ) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) : τ.cutFraming δ r = D.framing r := by
  funext s
  rw [cutFraming, τ.cutParam_of_annular hr, τ.cutFramePath_of_annular δ hr]

variable {τ}

/-! ### The cut ribbons are embedded, framed and lie in the cube -/

/-- The ribbons of the cut diagram are injective and pairwise disjoint, in the parameters of the
ribbons of the diagram. -/
theorem cutPath_inj (hτ : τ.IsSeparated) (hf : τ.IsFine δ η) {r r' : Fin D.graph.ribbons} {u u' : ℝ}
    (hu : u ∈ Icc (-τ.endLead (r, false)) (1 + τ.endLead (r, true)))
    (hu' : u' ∈ Icc (-τ.endLead (r', false)) (1 + τ.endLead (r', true)))
    (h : τ.cutPath δ r u = τ.cutPath δ r' u') :
    r = r' ∧ (u = u' ∨ D.graph.annular r = true ∧ |u - u'| = 1) := by
  have hδ := hf.pos
  rcases τ.cutPath_cases r hu with h1 | ⟨ℓ, rfl, t, ht, rfl⟩
  · rcases τ.cutPath_cases r' hu' with h2 | ⟨ℓ', rfl, t', ht', rfl⟩
    · rw [τ.cutPath_eq_strand hδ r (by linarith [h1.1]) (by linarith [h1.2]),
        τ.cutPath_eq_strand hδ r' (by linarith [h2.1]) (by linarith [h2.2])] at h
      exact D.strand_injective r r' u u' h1 h2 h
    · rw [τ.cutPath_eq_strand hδ r (by linarith [h1.1]) (by linarith [h1.2]),
        τ.cutPath_eq_splice hδ ℓ' (by linarith [ht'.1])] at h
      exact absurd h (hf.strand_ne_splice hτ ℓ' ht' r h1)
  · rcases τ.cutPath_cases r' hu' with h2 | ⟨ℓ', rfl, t', ht', rfl⟩
    · rw [τ.cutPath_eq_splice hδ ℓ (by linarith [ht.1]),
        τ.cutPath_eq_strand hδ r' (by linarith [h2.1]) (by linarith [h2.2])] at h
      exact absurd h.symm (hf.strand_ne_splice hτ ℓ ht r' h2)
    · rw [τ.cutPath_eq_splice hδ ℓ (by linarith [ht.1]),
        τ.cutPath_eq_splice hδ ℓ' (by linarith [ht'.1])] at h
      obtain ⟨rfl, rfl⟩ := hf.splice_inj hτ ht ht' h
      exact ⟨rfl, Or.inl rfl⟩

/-- Away from its two ends, a ribbon of the cut diagram lies in the open cube. -/
theorem cutPath_mem_openCube (hf : τ.IsFine δ η) {r : Fin D.graph.ribbons} {u : ℝ}
    (hu : u ∈ Icc (-τ.endLead (r, false)) (1 + τ.endLead (r, true)))
    (h : D.graph.annular r = false →
      u ≠ -τ.endLead (r, false) ∧ u ≠ 1 + τ.endLead (r, true)) :
    τ.cutPath δ r u ∈ openCube := by
  have hδ := hf.pos
  rcases τ.cutPath_cases r hu with h1 | ⟨ℓ, rfl, t, ht, rfl⟩
  · rw [τ.cutPath_eq_strand hδ r (by linarith [h1.1]) (by linarith [h1.2])]
    refine D.strand_mem_openCube r u h1 fun e he => ?_
    have hnone : D.graph.legOf (r, e) = none := (D.graph.isFree_iff_legOf he.1).1 he
    have h0 := τ.endLead_of_none hnone
    obtain ⟨ha, hb⟩ := h he.1
    cases e
    · rw [h0, neg_zero] at ha
      simpa [level] using ha
    · rw [h0, add_zero] at hb
      simpa [level] using hb
  · rw [τ.cutPath_eq_splice hδ ℓ (by linarith [ht.1])]
    refine hf.splice_mem_openCube ℓ ⟨ht.1.le, lt_of_le_of_ne ht.2 ?_⟩
    rintro rfl
    obtain ⟨ha, hb⟩ := h (D.graph.annular_legEnd ℓ)
    have hL : τ.endLead ((D.graph.legEnd ℓ).1, (D.graph.legEnd ℓ).2) = τ.lead ℓ :=
      τ.endLead_legEnd ℓ
    cases he : (D.graph.legEnd ℓ).2
    · rw [he] at hL ha
      apply ha
      rw [hL]
      simp [level, outward]
    · rw [he] at hL hb
      apply hb
      rw [hL]
      simp [level, outward]

/-- The velocity of a ribbon of the cut diagram does not vanish, and its framing is nowhere
tangent to it. -/
theorem linearIndependent_cutPath (hf : τ.IsFine δ η) {r : Fin D.graph.ribbons} {u : ℝ}
    (hu : u ∈ Icc (-τ.endLead (r, false)) (1 + τ.endLead (r, true))) :
    LinearIndependent ℝ ![deriv (τ.cutPath δ r) u, τ.cutFramePath δ r u] := by
  have hδ := hf.pos
  rcases τ.cutPath_cases r hu with h1 | ⟨ℓ, rfl, t, ht, rfl⟩
  · rw [τ.deriv_cutPath_of_mem hδ r h1,
      τ.cutFramePath_eq_framing hδ r (by linarith [h1.1]) (by linarith [h1.2])]
    exact D.framing_independent r u h1
  · rw [τ.deriv_cutPath_leg hδ ℓ (by linarith [ht.1]),
      τ.cutFramePath_eq_spliceFrame hδ ℓ (by linarith [ht.1])]
    exact Reparam.linearIndependent_smul_left
      (hf.linearIndependent_splice ℓ ⟨ht.1.le, ht.2⟩) (outward_ne_zero _)

/-- The velocity of a ribbon of the cut diagram does not vanish, and its framing is nowhere
tangent to it, in the parameter of the cut diagram. -/
theorem linearIndependent_cutStrand (hf : τ.IsFine δ η) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (τ.cutStrand δ r) s, τ.cutFraming δ r s] := by
  rw [τ.deriv_cutStrand]
  exact Reparam.linearIndependent_smul_left (linearIndependent_cutPath hf (τ.cutParam_mem r hs))
    (τ.cutScale_pos r).ne'

/-- Away from its two ends, a ribbon of the cut diagram lies in the open cube, in the parameter
of the cut diagram. -/
theorem cutStrand_mem_openCube (hf : τ.IsFine δ η) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : D.graph.annular r = false → s ∈ Ioo (0 : ℝ) 1) :
    τ.cutStrand δ r s ∈ openCube := by
  refine cutPath_mem_openCube hf (τ.cutParam_mem r hs) fun hr => ⟨fun he => ?_, fun he => ?_⟩
  · have := τ.cutParam_level r false
    simp only [level, outward, Bool.false_eq_true, if_false, zero_add, neg_one_mul] at this
    exact (h hr).1.ne' (τ.cutParam_injective r (he.trans this.symm))
  · have := τ.cutParam_level r true
    simp only [level, outward, if_true, one_mul] at this
    exact (h hr).2.ne (τ.cutParam_injective r (he.trans this.symm))

/-! ### The ends of the cut ribbons -/

/-- A base that is attached to no coupon is a base of the cut ribbon. -/
theorem cutStrand_level_of_none (hδ : 0 < δ) {b : Fin D.graph.ribbons × Bool}
    (h : D.graph.legOf b = none) :
    τ.cutStrand δ b.1 (level b.2) = D.strand b.1 (level b.2) := by
  have h0 : τ.endLead (b.1, b.2) = 0 := τ.endLead_of_none h
  have hl := level_mem_Icc b.2
  rw [cutStrand, τ.cutParam_level, h0, mul_zero, add_zero,
    τ.cutPath_eq_strand hδ b.1 (by linarith [hl.1]) (by linarith [hl.2])]

/-- The cut ribbon of a leg ends at the foot of the leg. -/
theorem cutStrand_level_legEnd (hf : τ.IsFine δ η) (ℓ : D.graph.Leg) :
    τ.cutStrand δ (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) =
      (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ, 0) := by
  have hL : τ.endLead ((D.graph.legEnd ℓ).1, (D.graph.legEnd ℓ).2) = τ.lead ℓ :=
    τ.endLead_legEnd ℓ
  rw [cutStrand, τ.cutParam_level, hL,
    τ.cutPath_eq_splice hf.pos ℓ (by linarith [τ.lead_pos ℓ]),
    τ.splice_of_ge hf.pos ℓ (hf.two_mul_lt_lead ℓ).le, τ.cont_lead]

/-- A free end of a ribbon of the diagram is a vertical end of the cut ribbon. -/
theorem isVerticalEnd_cut_of_none (hδ : 0 < δ) {b : Fin D.graph.ribbons × Bool}
    (h : D.graph.legOf b = none) {top : Bool} {p v : ℝ × ℝ}
    (hv : IsVerticalEnd (D.strand b.1) (D.framing b.1) b.2 top p v) :
    IsVerticalEnd (τ.cutStrand δ b.1) (τ.cutFraming δ b.1) b.2 top p v := by
  obtain ⟨r, e⟩ := b
  have h0 : τ.endLead (r, e) = 0 := τ.endLead_of_none h
  have hl := level_mem_Icc e
  have hk := τ.cutScale_pos r
  have hcp : ∀ s, τ.cutParam r s = level e + τ.cutScale r * (s - level e) := by
    intro s
    rw [τ.cutParam_eq r e, h0, mul_zero, add_zero]
  have hcp0 : τ.cutParam r (level e) = level e := by rw [hcp, sub_self, mul_zero, add_zero]
  have hstr : ∀ s, τ.cutParam r s ∈ Icc (0 : ℝ) 1 →
      τ.cutStrand δ r s = D.strand r (τ.cutParam r s) ∧
        τ.cutFraming δ r s = D.framing r (τ.cutParam r s) := by
    intro s hs
    exact ⟨τ.cutPath_eq_strand hδ r (by linarith [hs.1]) (by linarith [hs.2]),
      τ.cutFramePath_eq_framing hδ r (by linarith [hs.1]) (by linarith [hs.2])⟩
  have hstr0 := hstr (level e) (by rw [hcp0]; exact hl)
  rw [hcp0] at hstr0
  have hcont : ContinuousAt (τ.cutParam r) (level e) :=
    (τ.contDiff_cutParam r).continuous.continuousAt
  have hmem : ∀ᶠ s in 𝓝[Icc 0 1] (level e), τ.cutParam r s ∈ Icc (0 : ℝ) 1 := by
    have h1 : ∀ᶠ s in 𝓝 (level e), |s - level e| < 1 / τ.cutScale r := by
      have hc : ContinuousAt (fun s : ℝ => |s - level e|) (level e) := by fun_prop
      refine hc.tendsto.eventually_lt_const ?_
      rw [sub_self, abs_zero]
      positivity
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs'
    rw [hcp]
    obtain ⟨h2, h3⟩ := abs_lt.1 (show |(s - level e) * τ.cutScale r| < 1 by
      rw [abs_mul, abs_of_pos hk]
      exact (lt_div_iff₀ hk).1 hs)
    cases e
    · simp only [level, Bool.false_eq_true, if_false, sub_zero, zero_add] at h2 h3 ⊢
      exact ⟨mul_nonneg hk.le hs'.1, by nlinarith⟩
    · simp only [level, if_true] at h2 h3 ⊢
      exact ⟨by nlinarith, by nlinarith [hs'.2]⟩
  have htend : Filter.Tendsto (τ.cutParam r) (𝓝[Icc 0 1] (level e)) (𝓝[Icc 0 1] (level e)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem⟩
    have := hcont.tendsto
    rw [hcp0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨by rw [hstr0.1]; exact hv.1, by rw [hstr0.2]; exact hv.2.1, ?_⟩
  filter_upwards [htend.eventually hv.2.2, hmem] with s hs hs'
  obtain ⟨e1, e2⟩ := hstr s hs'
  rw [e1, e2, hstr0.2]
  exact hs

/-- The cut ribbon of a leg ends vertically at the foot of the leg. -/
theorem isVerticalEnd_cut_legEnd (hf : τ.IsFine δ η) (ℓ : D.graph.Leg) :
    IsVerticalEnd (τ.cutStrand δ (D.graph.legEnd ℓ).1) (τ.cutFraming δ (D.graph.legEnd ℓ).1)
      (D.graph.legEnd ℓ).2 false (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ) (1, 0) := by
  have hδ := hf.pos
  have hL : τ.endLead ((D.graph.legEnd ℓ).1, (D.graph.legEnd ℓ).2) = τ.lead ℓ :=
    τ.endLead_legEnd ℓ
  have ho := outward_mul_self (D.graph.legEnd ℓ).2
  have hlead := τ.lead_pos ℓ
  have hsp := τ.legSpeed_pos ℓ
  have hm := (τ ℓ.coupon).margin_pos
  -- the time along the spliced curve of the leg
  have hpar : ∀ s, τ.cutParam (D.graph.legEnd ℓ).1 s = level (D.graph.legEnd ℓ).2 +
      outward (D.graph.legEnd ℓ).2 * (τ.lead ℓ + outward (D.graph.legEnd ℓ).2 *
        (τ.cutScale (D.graph.legEnd ℓ).1 * (s - level (D.graph.legEnd ℓ).2))) := by
    intro s
    rw [τ.cutParam_eq _ (D.graph.legEnd ℓ).2, hL, mul_add, ← mul_assoc, ho, one_mul, add_assoc]
  have key : ∀ t : ℝ, 2 * δ < t → τ.legTime ℓ - (τ ℓ.coupon).margin < τ.legSpeed ℓ * t →
      τ.cutPath δ (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2 +
          outward (D.graph.legEnd ℓ).2 * t) =
        (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ, τ.legTime ℓ - τ.legSpeed ℓ * t) ∧
      τ.cutFramePath δ (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2 +
          outward (D.graph.legEnd ℓ).2 * t) = (1, 0, 0) := by
    intro t h1 h2
    rw [τ.cutPath_eq_splice hδ ℓ (by linarith), τ.splice_of_ge hδ ℓ h1.le, τ.cont_of_gt ℓ h2,
      τ.cutFramePath_eq_spliceFrame hδ ℓ (by linarith), τ.spliceFrame_of_ge hδ ℓ h1.le,
      τ.contFrame_of_gt ℓ h2]
    exact ⟨rfl, rfl⟩
  have hev : ∀ᶠ s in 𝓝 (level (D.graph.legEnd ℓ).2),
      2 * δ < τ.lead ℓ + outward (D.graph.legEnd ℓ).2 *
        (τ.cutScale (D.graph.legEnd ℓ).1 * (s - level (D.graph.legEnd ℓ).2)) ∧
      τ.legTime ℓ - (τ ℓ.coupon).margin < τ.legSpeed ℓ * (τ.lead ℓ +
        outward (D.graph.legEnd ℓ).2 *
          (τ.cutScale (D.graph.legEnd ℓ).1 * (s - level (D.graph.legEnd ℓ).2))) := by
    have hc1 : ContinuousAt (fun s : ℝ => τ.lead ℓ + outward (D.graph.legEnd ℓ).2 *
        (τ.cutScale (D.graph.legEnd ℓ).1 * (s - level (D.graph.legEnd ℓ).2)))
        (level (D.graph.legEnd ℓ).2) := by fun_prop
    have hc2 : ContinuousAt (fun s : ℝ => τ.legSpeed ℓ * (τ.lead ℓ +
        outward (D.graph.legEnd ℓ).2 *
          (τ.cutScale (D.graph.legEnd ℓ).1 * (s - level (D.graph.legEnd ℓ).2))))
        (level (D.graph.legEnd ℓ).2) := by fun_prop
    refine (hc1.tendsto.eventually_const_lt ?_).and (hc2.tendsto.eventually_const_lt ?_)
    · simp only [sub_self, mul_zero, add_zero]
      exact hf.two_mul_lt_lead ℓ
    · simp only [sub_self, mul_zero, add_zero]
      rw [τ.legSpeed_mul_lead]
      linarith
  have h0 := hev.self_of_nhds
  have hk0 := key _ h0.1 h0.2
  rw [← hpar] at hk0
  refine ⟨?_, hk0.2, ?_⟩
  · rw [cutStrand, hk0.1]
    simp [level, τ.legSpeed_mul_lead]
  · filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with s hs
    have hk := key _ hs.1 hs.2
    rw [← hpar] at hk
    refine ⟨?_, ?_, ?_⟩
    · rw [cutStrand, hk.1]
    · rw [cutStrand, hk.1]
    · rw [cutFraming, hk.2, cutFraming, hk0.2]

/-! ### The bottom of the cut diagram -/

/-- The feet of distinct legs of a separated system of tails lie at distinct positions. -/
theorem foot_position_injective (hτ : τ.IsSeparated) {ℓ ℓ' : D.graph.Leg}
    (h : (τ.foot ℓ).1 = (τ.foot ℓ').1) : ℓ = ℓ' := by
  have h1 : τ.cont ℓ (τ.lead ℓ) = τ.cont ℓ' (τ.lead ℓ') := by
    rw [τ.cont_lead, τ.cont_lead]
    have h2 : (τ ℓ.coupon).shift + τ.legColumn ℓ = (τ ℓ'.coupon).shift + τ.legColumn ℓ' :=
      congrArg Prod.snd h
    rw [h2]
  have hl := τ.lead_pos ℓ
  have hl' := τ.lead_pos ℓ'
  by_cases hc : ℓ.coupon = ℓ'.coupon
  · exact (τ.cont_inj hτ hc ⟨hl.le, le_rfl⟩ ⟨hl'.le, le_rfl⟩ h1).1
  · exact absurd h1 (τ.cont_ne_of_coupon_ne hτ hc ⟨hl.le, le_rfl⟩ ⟨hl'.le, le_rfl⟩)

/-- No foot of a separated system of tails lies at the position of a point of the bottom of the
diagram. -/
theorem foot_position_ne (hτ : τ.IsSeparated) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts)
    (ℓ : D.graph.Leg) : a.1 ≠ (τ.foot ℓ).1 := by
  intro h
  obtain ⟨b, -, hb⟩ := D.boundary_covered false a ha
  have h1 : τ.cont ℓ (τ.lead ℓ) = D.strand b.1 (level b.2) := by
    rw [τ.cont_lead, hb, h]
    simp [foot, level]
  exact τ.cont_ne_strand hτ ℓ ⟨τ.lead_pos ℓ, le_rfl⟩ b.1 (level_mem_Icc b.2) h1

variable (τ) in
/-- The bottom of the diagram cut along a separated system of tails: the points of the bottom of the
diagram and the feet of the tails. -/
def bottom (hτ : τ.IsSeparated) : Boundary C where
  pts := A.pts ∪ τ.feet
  finite := A.finite.union (Set.finite_range _)
  mem_openSquare a ha := by
    rcases ha with ha | ⟨ℓ, rfl⟩
    · exact A.mem_openSquare a ha
    · have h1 := τ.legColumn_mem ℓ
      have h2 := (τ ℓ.coupon).foot_pos
      have h3 := (τ ℓ.coupon).foot_lt
      change (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (τ ℓ.coupon).shift + τ.legColumn ℓ ∈ Ioo (0 : ℝ) 1
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  framing_ne_zero a ha := by
    rcases ha with ha | ⟨ℓ, rfl⟩
    · exact A.framing_ne_zero a ha
    · simp [foot]
  position_injective a ha b hb h := by
    rcases ha with ha | ⟨ℓ, rfl⟩ <;> rcases hb with hb | ⟨ℓ', rfl⟩
    · exact A.position_injective a ha b hb h
    · exact absurd h (foot_position_ne hτ ha ℓ')
    · exact absurd h.symm (foot_position_ne hτ hb ℓ)
    · rw [foot_position_injective hτ h]

theorem bottom_pts (hτ : τ.IsSeparated) : (τ.bottom hτ).pts = A.pts ∪ τ.feet := rfl

/-- The bottom of the cut diagram is centred if the bottom of the diagram is. -/
theorem isCentred_bottom (hτ : τ.IsSeparated) (hA : A.IsCentred) : (τ.bottom hτ).IsCentred := by
  rintro a (ha | ⟨ℓ, rfl⟩)
  · exact hA a ha
  · exact ⟨rfl, rfl⟩

/-! ### The cut diagram -/

variable (τ) in
/-- The diagram cut along a separated system of tails, with a fine splicing width: the coupons are
removed and the ribbons are the cut ribbons. Its bottom is any boundary whose points are the
points of the bottom of the diagram and the feet of the tails. -/
def cutDiagram (hτ : τ.IsSeparated) (hf : τ.IsFine δ η) (A' : Boundary C)
    (hA' : A'.pts = A.pts ∪ τ.feet) : Diagram A' B where
  graph := D.graph.cut
  colouring := ⟨D.colouring.ribbon, fun c => c.elim0⟩
  strand := τ.cutStrand δ
  framing := τ.cutFraming δ
  plaque c := c.elim0
  boundary_covered top a ha := by
    have key : ∀ a ∈ (if top then B else A).pts, ∃ b : Fin D.graph.ribbons × Bool,
        D.graph.cut.IsFree b ∧ τ.cutStrand δ b.1 (level b.2) = (a.1.1, a.1.2, level top) := by
      intro a ha
      obtain ⟨b, hb, hs⟩ := D.boundary_covered top a ha
      refine ⟨b, (D.graph.cut_isFree_iff b).2 hb.1, ?_⟩
      rw [cutStrand_level_of_none hf.pos ((D.graph.isFree_iff_legOf hb.1).1 hb), hs]
    cases top
    · simp only [Bool.false_eq_true, if_false] at ha key ⊢
      rw [hA'] at ha
      rcases ha with ha | ⟨ℓ, rfl⟩
      · exact key a ha
      · refine ⟨D.graph.legEnd ℓ, (D.graph.cut_isFree_iff _).2 (D.graph.annular_legEnd ℓ), ?_⟩
        rw [cutStrand_level_legEnd hf ℓ]
        simp [foot, level]
    · simp only [if_true] at ha key ⊢
      exact key a ha
  plaque_upward c := c.elim0
  strand_contDiff := τ.contDiff_cutStrand δ
  framing_contDiff := τ.contDiff_cutFraming δ
  plaque_contDiff c := c.elim0
  framing_independent := fun (r : Fin D.graph.ribbons) _ hs => linearIndependent_cutStrand hf r hs
  plaque_immersion c := c.elim0
  annular_periodic := fun (r : Fin D.graph.ribbons) hr => by
    have hr' : D.graph.annular r = true := hr
    rw [τ.cutStrand_of_annular δ hr', τ.cutFraming_of_annular δ hr']
    exact D.annular_periodic r hr'
  strand_injective := fun (r r' : Fin D.graph.ribbons) s s' hs hs' h => by
    obtain ⟨rfl, h1⟩ := cutPath_inj hτ hf (τ.cutParam_mem r hs) (τ.cutParam_mem r' hs') h
    refine ⟨rfl, ?_⟩
    rcases h1 with h1 | ⟨hr, h1⟩
    · exact Or.inl (τ.cutParam_injective r h1)
    · rw [τ.cutParam_of_annular hr, τ.cutParam_of_annular hr] at h1
      exact Or.inr ⟨hr, h1⟩
  plaque_injective c := c.elim0
  strand_plaque r c := c.elim0
  legs_attached c := c.elim0
  strand_mem_openCube := fun (r : Fin D.graph.ribbons) s hs h => by
    refine cutStrand_mem_openCube hf r hs fun hr => ?_
    have h0 := h false ((D.graph.cut_isFree_iff (r, false)).2 hr)
    have h1 := h true ((D.graph.cut_isFree_iff (r, true)).2 hr)
    simp only [level, Bool.false_eq_true, if_false, if_true] at h0 h1
    exact ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube c := c.elim0
  free_end := fun (b : Fin D.graph.ribbons × Bool) hb => by
    have hann : D.graph.annular b.1 = false := (D.graph.cut_isFree_iff b).1 hb
    cases hleg : D.graph.legOf b with
    | none =>
      obtain ⟨top, a, ha, hcol, hdir, hv⟩ := D.free_end b ((D.graph.isFree_iff_legOf hann).2 hleg)
      refine ⟨top, a, ?_, hcol, hdir, isVerticalEnd_cut_of_none hf.pos hleg hv⟩
      cases top
      · simp only [Bool.false_eq_true, if_false] at ha ⊢
        rw [hA']
        exact Or.inl ha
      · exact ha
    | some ℓ =>
      obtain rfl := D.graph.legOf_eq_some_iff.1 hleg
      refine ⟨false, τ.foot ℓ, ?_, rfl, rfl, isVerticalEnd_cut_legEnd hf ℓ⟩
      simp only [Bool.false_eq_true, if_false]
      rw [hA']
      exact Or.inr ⟨ℓ, rfl⟩

/-- The graph of the cut diagram is the graph of the diagram without its coupons, and its
ribbons are the cut ribbons with their framings. -/
theorem hasStrands_cutDiagram (hτ : τ.IsSeparated) (hf : τ.IsFine δ η) (A' : Boundary C)
    (hA' : A'.pts = A.pts ∪ τ.feet) :
    (τ.cutDiagram hτ hf A' hA').HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

@[simp]
theorem cutDiagram_graph (hτ : τ.IsSeparated) (hf : τ.IsFine δ η) (A' : Boundary C)
    (hA' : A'.pts = A.pts ∪ τ.feet) : (τ.cutDiagram hτ hf A' hA').graph = D.graph.cut := rfl

/-- The ribbons of the cut diagram keep their colours. -/
@[simp]
theorem cutDiagram_colouring_ribbon (hτ : τ.IsSeparated) (hf : τ.IsFine δ η) (A' : Boundary C)
    (hA' : A'.pts = A.pts ∪ τ.feet) (r : Fin D.graph.ribbons) :
    (τ.cutDiagram hτ hf A' hA').colouring.ribbon r = D.colouring.ribbon r := rfl

end TailSystem

end Diagram

end RibbonGraphB

end
