/-
The figure of a diagram whose ribbons are the ribbons of a diagram cut along tails.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Bridge
import Canon.Lemmas.RibbonGraph.Tail.CutFigure

/-!
# The figure of a diagram with the cut ribbons

A diagram `G` has the ribbons of a diagram `D` cut along a system of tails when its graph is
the graph of `D` without the coupons and its ribbons are the cut ribbons
(`RibbonGraphB.Diagram.HasStrands`). This file describes the ribbons of such a diagram as a set
of jets, without the assumptions that make the cut ribbons a diagram: they are the ribbons of
`D` and the spliced curves of the legs.

## Main results

* `RibbonGraphB.jetSet_eq_of_deriv_eq`: the jets of a framed curve after a change of parameter.
* `RibbonGraphB.Diagram.HasStrands.mem_figure_fst_iff`: the ribbons of a diagram with given
  curves, framings and colours.
* `RibbonGraphB.Diagram.TailSystem.colouring_ribbon_of_hasStrands`: over the bottom of the
  diagram and the feet, the ribbons that are not annuli keep their colours.
* `RibbonGraphB.Diagram.TailSystem.figure_fst_of_hasStrands`: the ribbons of a diagram with the
  cut ribbons are the ribbons of the diagram and the spliced curves of the legs.
* `RibbonGraphB.Diagram.TailSystem.splice_ne_strand_of_hasStrands`: the spliced curves of the
  legs do not meet the ribbons of the diagram after the time `0`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- **The jets of a framed curve after a change of parameter.** If two framed curves have the
same point and the same framing vector at two parameters, and the velocity of the first is a
positive multiple of `σ` times the velocity of the second, where `σ` is a sign, then the jets
of the first for the sense `ε` are the jets of the second for the sense `ε * σ`. -/
theorem jetSet_eq_of_deriv_eq {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} {ε k σ : ℝ} (X : C) {s s' : ℝ}
    (hγ : γ s = γ' s') (hν : ν s = ν' s') (hd : deriv γ s = (k * σ) • deriv γ' s')
    (hk : 0 < k) (hσ : σ * σ = 1) : jetSet γ ν ε X s = jetSet γ' ν' (ε * σ) X s' := by
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨a * k, mul_pos ha hk, b, hb, c * (k * σ), ?_⟩
    have e1 : a * ε * (k * σ) = a * k * (ε * σ) := by ring
    rw [hγ, hν, hd, smul_smul, smul_smul, e1]
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨a / k, div_pos ha hk, b, hb, c * σ / k, ?_⟩
    have e1 : a / k * ε * (k * σ) = a * (ε * σ) := by
      field_simp
    have e2 : c * σ / k * (k * σ) = c := by
      have : c * σ / k * (k * σ) = c * (σ * σ) := by
        field_simp
      rw [this, hσ, mul_one]
    rw [hγ, hν, hd, smul_smul, smul_smul, e1, e2]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A A' B : Boundary C}

/-- **The ribbons of a diagram with given curves, framings and colours**, as a set of jets. -/
theorem HasStrands.mem_figure_fst_iff {G : Diagram A B} {Γ : RibbonGraphB}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} (h : G.HasStrands Γ γ ν) {col : Fin Γ.ribbons → C}
    (hcol : ∀ r, G.colouring.ribbon (h.ribbon r) = col r)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ G.figure.1 ↔ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
      z ∈ jetSet (γ r) (ν r) (outward (Γ.dir r)) (col r) s := by
  rw [Diagram.mem_figure_fst_iff]
  constructor
  · rintro ⟨r, s, hs, hz⟩
    obtain ⟨r', rfl⟩ := h.exists_ribbon_eq r
    refine ⟨r', s, hs, ?_⟩
    rwa [h.strand_ribbon, h.framing_ribbon, h.dir_ribbon, hcol] at hz
  · rintro ⟨r, s, hs, hz⟩
    refine ⟨h.ribbon r, s, hs, ?_⟩
    rwa [h.strand_ribbon, h.framing_ribbon, h.dir_ribbon, hcol]

namespace TailSystem

variable {D : Diagram A B} (τ : D.TailSystem) {δ : ℝ}

/-- The spliced curve of a leg after the time `0`, as a set of jets. -/
theorem mem_spliceFigure_iff {ℓ : D.graph.Leg}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ τ.spliceFigure δ ℓ ↔ ∃ t ∈ Ioc 0 (τ.lead ℓ),
      z ∈ jetSet (τ.splice δ ℓ) (τ.spliceFrame δ ℓ)
        (outward (D.graph.dir (D.graph.legEnd ℓ).1) * outward (D.graph.legEnd ℓ).2)
        (D.colouring.ribbon (D.graph.legEnd ℓ).1) t :=
  Iff.rfl

/-- There is a splicing width below half the times that the continuations of the legs take to
reach the bottom face. -/
theorem exists_pos_forall_le_lead : ∃ δ₀ > (0 : ℝ), ∀ ℓ, 2 * δ₀ ≤ τ.lead ℓ := by
  rcases isEmpty_or_nonempty D.graph.Leg with h | h
  · exact ⟨1, one_pos, fun ℓ => isEmptyElim ℓ⟩
  · obtain ⟨ℓ₀, h₀⟩ := Finite.exists_min fun ℓ => τ.lead ℓ
    exact ⟨τ.lead ℓ₀ / 2, half_pos (τ.lead_pos ℓ₀), fun ℓ => by linarith [h₀ ℓ]⟩

/-- The parameter of the prolonged ribbon of a leg at a time up to the time at which the
continuation reaches the bottom face. -/
theorem level_add_mem (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t ∈
      Icc (-τ.endLead ((D.graph.legEnd ℓ).1, false))
        (1 + τ.endLead ((D.graph.legEnd ℓ).1, true)) := by
  have hL : τ.endLead ((D.graph.legEnd ℓ).1, (D.graph.legEnd ℓ).2) = τ.lead ℓ :=
    τ.endLead_legEnd ℓ
  have h0 := τ.endLead_nonneg ((D.graph.legEnd ℓ).1, false)
  have h1 := τ.endLead_nonneg ((D.graph.legEnd ℓ).1, true)
  revert hL
  cases (D.graph.legEnd ℓ).2
  · intro hL
    simp only [level, outward, Bool.false_eq_true, if_false]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro hL
    simp only [level, outward, if_true]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **The jets of a cut ribbon on the ribbon of the diagram**: at a parameter of the ribbon of
the diagram they are the jets of that ribbon. -/
theorem jetSet_cutStrand_of_mem (hδ : 0 < δ) (r : Fin D.graph.ribbons) {s : ℝ}
    (hu : τ.cutParam r s ∈ Icc (0 : ℝ) 1) (ε : ℝ) (X : C) :
    jetSet (τ.cutStrand δ r) (τ.cutFraming δ r) ε X s =
      jetSet (D.strand r) (D.framing r) ε X (τ.cutParam r s) := by
  have h := jetSet_eq_of_deriv_eq (ε := ε) (σ := 1) X (γ := τ.cutStrand δ r)
    (ν := τ.cutFraming δ r) (γ' := D.strand r) (ν' := D.framing r) (s := s)
    (s' := τ.cutParam r s) (k := τ.cutScale r)
    (τ.cutPath_eq_strand hδ r (by linarith [hu.1]) (by linarith [hu.2]))
    (τ.cutFramePath_eq_framing hδ r (by linarith [hu.1]) (by linarith [hu.2]))
    (by rw [τ.deriv_cutStrand, τ.deriv_cutPath_of_mem hδ r hu, mul_one])
    (τ.cutScale_pos r) (one_mul 1)
  rwa [mul_one] at h

/-- **The jets of a cut ribbon beyond an end attached at a leg**: at the time `t` after the
ribbon has reached the coupon they are the jets of the spliced curve of the leg. -/
theorem jetSet_cutStrand_leg (hδ : 0 < δ) (ℓ : D.graph.Leg) {s t : ℝ} (ht : -1 < t)
    (hs : τ.cutParam (D.graph.legEnd ℓ).1 s =
      level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) (ε : ℝ) (X : C) :
    jetSet (τ.cutStrand δ (D.graph.legEnd ℓ).1) (τ.cutFraming δ (D.graph.legEnd ℓ).1) ε X s =
      jetSet (τ.splice δ ℓ) (τ.spliceFrame δ ℓ) (ε * outward (D.graph.legEnd ℓ).2) X t := by
  refine jetSet_eq_of_deriv_eq (k := τ.cutScale (D.graph.legEnd ℓ).1) X ?_ ?_ ?_
    (τ.cutScale_pos _) (outward_mul_self _)
  · rw [cutStrand, hs, τ.cutPath_eq_splice hδ ℓ ht.le]
  · rw [cutFraming, hs, τ.cutFramePath_eq_spliceFrame hδ ℓ ht.le]
  · rw [τ.deriv_cutStrand, hs, τ.deriv_cutPath_leg hδ ℓ ht, smul_smul]

variable {G : Diagram A' B}

/-- **The ribbons of a diagram with the cut ribbons** that keep their colours are the ribbons
of the diagram and the spliced curves of the legs after the time `0`. -/
theorem figure_fst_of_hasStrands (hδ : 0 < δ)
    (hG : G.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    (hcol : ∀ r, G.colouring.ribbon (hG.ribbon r) = D.colouring.ribbon r) :
    G.figure.1 = D.figure.1 ∪ ⋃ ℓ, τ.spliceFigure δ ℓ := by
  ext z
  rw [hG.mem_figure_fst_iff hcol]
  constructor
  · rintro ⟨r, s, hs, hz⟩
    rcases τ.cutPath_cases r (τ.cutParam_mem r hs) with h01 | ⟨ℓ, rfl, t, ht, hpar⟩
    · rw [τ.jetSet_cutStrand_of_mem hδ r h01] at hz
      exact Or.inl ⟨r, _, h01, hz⟩
    · rw [τ.jetSet_cutStrand_leg hδ ℓ (by linarith [ht.1]) hpar] at hz
      exact Or.inr (mem_iUnion.2 ⟨ℓ, t, ht, hz⟩)
  · rintro (⟨r, u, hu, hz⟩ | hz)
    · obtain ⟨s, hs, hsu⟩ := τ.exists_cutParam_eq r (u := u)
        ⟨by linarith [hu.1, τ.endLead_nonneg (r, false)],
          by linarith [hu.2, τ.endLead_nonneg (r, true)]⟩
      refine ⟨r, s, hs, ?_⟩
      rw [τ.jetSet_cutStrand_of_mem hδ r (by rw [hsu]; exact hu), hsu]
      exact hz
    · obtain ⟨ℓ, t, ht, hz⟩ := mem_iUnion.1 hz
      obtain ⟨s, hs, hsu⟩ := τ.exists_cutParam_eq _ (τ.level_add_mem ℓ ⟨ht.1.le, ht.2⟩)
      refine ⟨(D.graph.legEnd ℓ).1, s, hs, ?_⟩
      rw [τ.jetSet_cutStrand_leg hδ ℓ (by linarith [ht.1]) hsu]
      exact hz

/-- The cut ribbon of a leg ends at the foot of the leg, for a splicing width of at most half
the time that the continuation takes to reach the bottom face. -/
theorem cutStrand_level_legEnd_of_le (hδ : 0 < δ) (ℓ : D.graph.Leg) (h : 2 * δ ≤ τ.lead ℓ) :
    τ.cutStrand δ (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) =
      (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ, 0) := by
  have hL : τ.endLead ((D.graph.legEnd ℓ).1, (D.graph.legEnd ℓ).2) = τ.lead ℓ :=
    τ.endLead_legEnd ℓ
  rw [cutStrand, τ.cutParam_level, hL, τ.cutPath_eq_splice hδ ℓ (by linarith [τ.lead_pos ℓ]),
    τ.splice_of_ge hδ ℓ h, τ.cont_lead]

/-- **The cut ribbons keep their colours.** Let `G` have the ribbons of the diagram `D` cut
along the tails `τ`, over a bottom that consists of the bottom of `D` and of the feet. Then a
ribbon that is not an annulus has in `G` the colour that it has in `D`. -/
theorem colouring_ribbon_of_hasStrands (hδ : 0 < δ)
    (hG : G.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    (hpts : A'.pts = A.pts ∪ τ.feet) (hlead : ∀ ℓ, 2 * δ ≤ τ.lead ℓ)
    {r : Fin D.graph.ribbons} (hr : D.graph.annular r = false) :
    G.colouring.ribbon (hG.ribbon r) = D.colouring.ribbon r := by
  have key : ∀ b : Fin D.graph.ribbons × Bool, D.graph.annular b.1 = false →
      G.colouring.ribbon (hG.ribbon b.1) = D.colouring.ribbon b.1 := by
    intro b hb
    have hann : G.graph.annular (hG.ribbon b.1) = false := (annular_cast hG.1 _).trans hb
    have hfree : G.graph.IsFree (hG.ribbon b.1, b.2) := by
      refine ⟨hann, fun c => ?_⟩
      have h0 : G.graph.coupons = 0 := by rw [hG.1]; rfl
      exact (Fin.cast h0 c).elim0
    obtain ⟨top, a, ha, hcol, -, hend, -, -⟩ := G.free_end _ hfree
    have hs : G.strand (hG.ribbon b.1) = τ.cutStrand δ b.1 := hG.strand_ribbon _
    rw [hs] at hend
    have hsub : ∀ a' ∈ A.pts, a' ∈ A'.pts := fun a' ha' => by
      rw [hpts]
      exact Or.inl ha'
    cases hleg : D.graph.legOf b with
    | none =>
      obtain ⟨top', a', ha', hcol', -, hend', -, -⟩ :=
        D.free_end b ((D.graph.isFree_iff_legOf hb).2 hleg)
      rw [cutStrand_level_of_none hδ hleg, hend'] at hend
      have htop : top' = top := by
        have h1 : level top' = level top := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hend
        revert h1
        cases top' <;> cases top <;> simp [level]
      subst htop
      have hpos : a.1 = a'.1 :=
        Prod.ext (congrArg Prod.fst hend).symm
          (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hend).symm
      have haa : a = a' := by
        cases top'
        · exact A'.position_injective a ha a' (hsub a' ha') hpos
        · exact B.position_injective a ha a' ha' hpos
      rw [hcol, hcol', haa]
    | some ℓ =>
      obtain rfl := D.graph.legOf_eq_some_iff.1 hleg
      rw [τ.cutStrand_level_legEnd_of_le hδ ℓ (hlead ℓ)] at hend
      have htop : top = false := by
        have h1 : (0 : ℝ) = level top := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hend
        cases top
        · rfl
        · simp [level] at h1
      subst htop
      have hfoot : τ.foot ℓ ∈ A'.pts := by
        rw [hpts]
        exact Or.inr ⟨ℓ, rfl⟩
      have hpos : a.1 = (τ.foot ℓ).1 :=
        Prod.ext (congrArg Prod.fst hend).symm
          (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hend).symm
      rw [hcol, A'.position_injective a ha _ hfoot hpos]
      rfl
  exact key (r, false) hr

/-- **The spliced curves do not meet the ribbons of the diagram after the time `0`**, if some
diagram has the cut ribbons. -/
theorem splice_ne_strand_of_hasStrands (hδ : 0 < δ)
    (hG : G.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : t ∈ Ioc 0 (τ.lead ℓ)) (r : Fin D.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    τ.splice δ ℓ t ≠ D.strand r u := by
  intro h
  obtain ⟨s₁, hs₁, hsu₁⟩ := τ.exists_cutParam_eq _ (τ.level_add_mem ℓ ⟨ht.1.le, ht.2⟩)
  obtain ⟨s₂, hs₂, hsu₂⟩ := τ.exists_cutParam_eq r (u := u)
    ⟨by linarith [hu.1, τ.endLead_nonneg (r, false)],
      by linarith [hu.2, τ.endLead_nonneg (r, true)]⟩
  have e₁ : G.strand (hG.ribbon (D.graph.legEnd ℓ).1) s₁ = τ.splice δ ℓ t := by
    have hs : G.strand (hG.ribbon (D.graph.legEnd ℓ).1) = τ.cutStrand δ (D.graph.legEnd ℓ).1 :=
      hG.strand_ribbon _
    rw [hs, cutStrand, hsu₁, τ.cutPath_eq_splice hδ ℓ (by linarith [ht.1])]
  have e₂ : G.strand (hG.ribbon r) s₂ = D.strand r u := by
    have hs : G.strand (hG.ribbon r) = τ.cutStrand δ r := hG.strand_ribbon _
    rw [hs, cutStrand, hsu₂, τ.cutPath_eq_strand hδ r (by linarith [hu.1]) (by linarith [hu.2])]
  obtain ⟨hrr, hss⟩ := G.strand_injective _ _ s₁ s₂ hs₁ hs₂ (by rw [e₁, e₂, h])
  have hrr' : (D.graph.legEnd ℓ).1 = r := Fin.cast_injective _ hrr
  subst hrr'
  have hann : G.graph.annular (hG.ribbon (D.graph.legEnd ℓ).1) = false :=
    (annular_cast hG.1 _).trans (D.graph.annular_legEnd ℓ)
  rcases hss with hss | ⟨hss, -⟩
  · rw [hss, hsu₂] at hsu₁
    have h1 := ht.1
    revert hsu₁
    cases (D.graph.legEnd ℓ).2
    · simp only [level, outward, Bool.false_eq_true, if_false]
      intro hsu₁
      linarith [hu.1]
    · simp only [level, outward, if_true]
      intro hsu₁
      linarith [hu.2]
  · rw [hann] at hss
    exact absurd hss (by simp)

end TailSystem

end Diagram

end RibbonGraphB

end
