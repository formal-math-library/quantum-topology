/-
The figure of a ribbon diagram cut along a system of tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.CutDiagram

/-!
# The figure of a cut diagram

A ribbon of the diagram cut along a system of tails is the ribbon of the diagram, prolonged
beyond every end that is attached to a coupon by the spliced curve of the leg, up to the foot of
the leg. So the ribbons of the cut diagram are, as a set of coloured points with tangent and
framing directions, the ribbons of the diagram and the spliced curves of the legs after the
time `0`.

* `RibbonGraphB.Diagram.TailSystem.spliceFigure`: the spliced curve of a leg after the time `0`,
  as a set of coloured points with directions.
* `RibbonGraphB.Diagram.TailSystem.figure_cutDiagram`: the ribbons of the cut diagram.
* `RibbonGraphB.Diagram.TailSystem.spliceFigure_congr`: the set depends only on the spliced
  curve and its framing after the time `0`, on the time to the foot, and on the colour and the
  direction of the ribbon.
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

/-- Every parameter of a ribbon of the diagram between the ends of the prolonged ribbon is the
parameter of a point of the ribbon of the cut diagram. -/
theorem exists_cutParam_eq (r : Fin D.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (-τ.endLead (r, false)) (1 + τ.endLead (r, true))) :
    ∃ s ∈ Icc (0 : ℝ) 1, τ.cutParam r s = u := by
  have hk := τ.cutScale_pos r
  have hk' : τ.cutScale r = 1 + τ.endLead (r, false) + τ.endLead (r, true) := rfl
  refine ⟨(u + τ.endLead (r, false)) / τ.cutScale r, ⟨div_nonneg (by linarith [hu.1]) hk.le,
    (div_le_one hk).2 (by linarith [hu.2])⟩, ?_⟩
  rw [cutParam, ← hk', div_mul_cancel₀ _ hk.ne']
  ring

/-- **The spliced curve of a leg after the time `0`**, up to the foot of the leg, as a set of
coloured points with tangent directions and framing directions: the points of the curve with the
positive multiples of its velocity in the direction of the ribbon, the positive multiples of its
framing up to multiples of the velocity, and the colour of the ribbon. -/
def spliceFigure (δ : ℝ) (ℓ : D.graph.Leg) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ t ∈ Ioc 0 (τ.lead ℓ), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (τ.splice δ ℓ t,
      (a * (outward (D.graph.dir (D.graph.legEnd ℓ).1) * outward (D.graph.legEnd ℓ).2)) •
        deriv (τ.splice δ ℓ) t,
      b • τ.spliceFrame δ ℓ t + c • deriv (τ.splice δ ℓ) t,
      D.colouring.ribbon (D.graph.legEnd ℓ).1)}

variable {τ}

/-- **The ribbons of a cut diagram** are the ribbons of the diagram and the spliced curves of
the legs after the time `0`. -/
theorem figure_cutDiagram (hτ : τ.IsSeparated) (hf : τ.IsFine δ η) (A' : Boundary C)
    (hA' : A'.pts = A.pts ∪ τ.feet) :
    (τ.cutDiagram hτ hf A' hA').figure.1 = D.figure.1 ∪ ⋃ ℓ, τ.spliceFigure δ ℓ := by
  have hδ := hf.pos
  have key : ∀ (x y : ℝ) (v : ℝ × ℝ × ℝ), x = y → x • v = y • v := fun _ _ _ h => by rw [h]
  have key' : ∀ (x y : ℝ) (w v : ℝ × ℝ × ℝ), x = y → w + x • v = w + y • v :=
    fun _ _ _ _ h => by rw [h]
  ext z
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    have hr : ∃ r' : Fin D.graph.ribbons, r' = r := ⟨r, rfl⟩
    obtain ⟨r', rfl⟩ := hr
    have hk := τ.cutScale_pos r'
    have hu := τ.cutParam_mem r' hs
    show (τ.cutStrand δ r' s, (a * outward (D.graph.dir r')) • deriv (τ.cutStrand δ r') s,
      b • τ.cutFraming δ r' s + c • deriv (τ.cutStrand δ r') s, D.colouring.ribbon r') ∈ _
    rw [τ.deriv_cutStrand, cutStrand, cutFraming]
    rcases τ.cutPath_cases r' hu with h01 | ⟨ℓ, rfl, t, ht, hpar⟩
    · refine Or.inl ⟨r', τ.cutParam r' s, h01, a * τ.cutScale r', mul_pos ha hk, b, hb,
        c * τ.cutScale r', ?_⟩
      rw [τ.cutPath_eq_strand hδ r' (by linarith [h01.1]) (by linarith [h01.2]),
        τ.cutFramePath_eq_framing hδ r' (by linarith [h01.1]) (by linarith [h01.2]),
        τ.deriv_cutPath_of_mem hδ r' h01, smul_smul, smul_smul]
      exact Prod.ext rfl (Prod.ext (key _ _ _ (by ring)) rfl)
    · refine Or.inr (mem_iUnion.2 ⟨ℓ, t, ht, a * τ.cutScale (D.graph.legEnd ℓ).1, mul_pos ha hk,
        b, hb, c * τ.cutScale (D.graph.legEnd ℓ).1 * outward (D.graph.legEnd ℓ).2, ?_⟩)
      rw [hpar, τ.cutPath_eq_splice hδ ℓ (by linarith [ht.1]),
        τ.cutFramePath_eq_spliceFrame hδ ℓ (by linarith [ht.1]),
        τ.deriv_cutPath_leg hδ ℓ (by linarith [ht.1]), smul_smul, smul_smul, smul_smul,
        smul_smul]
      exact Prod.ext rfl (Prod.ext (key _ _ _ (by ring)) rfl)
  · rintro (⟨r, u, hu, a, ha, b, hb, c, rfl⟩ | hz)
    · have hk := τ.cutScale_pos r
      obtain ⟨s, hs, hsu⟩ := τ.exists_cutParam_eq r (u := u)
        ⟨by linarith [hu.1, τ.endLead_nonneg (r, false)],
          by linarith [hu.2, τ.endLead_nonneg (r, true)]⟩
      refine ⟨r, s, hs, a / τ.cutScale r, div_pos ha hk, b, hb, c / τ.cutScale r, ?_⟩
      show _ = (τ.cutStrand δ r s, (a / τ.cutScale r * outward (D.graph.dir r)) •
        deriv (τ.cutStrand δ r) s,
        b • τ.cutFraming δ r s + (c / τ.cutScale r) • deriv (τ.cutStrand δ r) s,
        D.colouring.ribbon r)
      rw [τ.deriv_cutStrand, cutStrand, cutFraming, hsu,
        τ.cutPath_eq_strand hδ r (by linarith [hu.1]) (by linarith [hu.2]),
        τ.cutFramePath_eq_framing hδ r (by linarith [hu.1]) (by linarith [hu.2]),
        τ.deriv_cutPath_of_mem hδ r hu, smul_smul, smul_smul]
      exact Prod.ext rfl (Prod.ext (key _ _ _ (by field_simp))
        (Prod.ext (key' _ _ _ _ (by rw [div_mul_cancel₀ _ hk.ne'])) rfl))
    · obtain ⟨ℓ, t, ht, a, ha, b, hb, c, rfl⟩ := mem_iUnion.1 hz
      have hk := τ.cutScale_pos (D.graph.legEnd ℓ).1
      have ho := outward_mul_self (D.graph.legEnd ℓ).2
      have hL : τ.endLead ((D.graph.legEnd ℓ).1, (D.graph.legEnd ℓ).2) = τ.lead ℓ :=
        τ.endLead_legEnd ℓ
      have hu : level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t ∈
          Icc (-τ.endLead ((D.graph.legEnd ℓ).1, false))
            (1 + τ.endLead ((D.graph.legEnd ℓ).1, true)) := by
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
      obtain ⟨s, hs, hsu⟩ := τ.exists_cutParam_eq _ hu
      refine ⟨(D.graph.legEnd ℓ).1, s, hs, a / τ.cutScale (D.graph.legEnd ℓ).1, div_pos ha hk,
        b, hb, c * outward (D.graph.legEnd ℓ).2 / τ.cutScale (D.graph.legEnd ℓ).1, ?_⟩
      show _ = (τ.cutStrand δ (D.graph.legEnd ℓ).1 s,
        (a / τ.cutScale (D.graph.legEnd ℓ).1 * outward (D.graph.dir (D.graph.legEnd ℓ).1)) •
          deriv (τ.cutStrand δ (D.graph.legEnd ℓ).1) s,
        b • τ.cutFraming δ (D.graph.legEnd ℓ).1 s +
          (c * outward (D.graph.legEnd ℓ).2 / τ.cutScale (D.graph.legEnd ℓ).1) •
            deriv (τ.cutStrand δ (D.graph.legEnd ℓ).1) s,
        D.colouring.ribbon (D.graph.legEnd ℓ).1)
      rw [τ.deriv_cutStrand, cutStrand, cutFraming, hsu,
        τ.cutPath_eq_splice hδ ℓ (by linarith [ht.1]),
        τ.cutFramePath_eq_spliceFrame hδ ℓ (by linarith [ht.1]),
        τ.deriv_cutPath_leg hδ ℓ (by linarith [ht.1]), smul_smul, smul_smul, smul_smul,
        smul_smul]
      exact Prod.ext rfl (Prod.ext (key _ _ _ (by field_simp))
        (Prod.ext (key' _ _ _ _ (by rw [div_mul_cancel₀ _ hk.ne', mul_assoc, ho, mul_one]))
          rfl))

/-- Every point of the spliced curve of a leg after the time `0`, with directions and colour,
is a point of the curve at a time up to the time to the foot. -/
theorem exists_of_mem_spliceFigure {ℓ : D.graph.Leg}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ τ.spliceFigure δ ℓ) :
    ∃ t ∈ Ioc 0 (τ.lead ℓ), z.1 = τ.splice δ ℓ t := by
  obtain ⟨t, ht, a, -, b, -, c, rfl⟩ := hz
  exact ⟨t, ht, rfl⟩

/-- **The spliced curve of a leg after the time `0` depends only on local data.** Let `ℓ` and
`ℓ'` be legs of two diagrams with systems of tails. If after the time `0` the spliced curves and
their framings agree, the times to the feet agree, the ribbons have the same colour, and they
are directed in the same way with respect to the coupons, then the two spliced curves are the
same set of coloured points with directions. -/
theorem spliceFigure_congr {A' B' : Boundary C} {D' : Diagram A' B'} {τ' : D'.TailSystem}
    {ℓ : D.graph.Leg} {ℓ' : D'.graph.Leg}
    (hs : ∀ t, 0 < t → τ'.splice δ ℓ' t = τ.splice δ ℓ t)
    (hfr : ∀ t, 0 < t → τ'.spliceFrame δ ℓ' t = τ.spliceFrame δ ℓ t)
    (hlead : τ'.lead ℓ' = τ.lead ℓ)
    (hcol : D'.colouring.ribbon (D'.graph.legEnd ℓ').1 = D.colouring.ribbon (D.graph.legEnd ℓ).1)
    (hdir : outward (D'.graph.dir (D'.graph.legEnd ℓ').1) * outward (D'.graph.legEnd ℓ').2 =
      outward (D.graph.dir (D.graph.legEnd ℓ).1) * outward (D.graph.legEnd ℓ).2) :
    τ'.spliceFigure δ ℓ' = τ.spliceFigure δ ℓ := by
  have hd : ∀ t, 0 < t → deriv (τ'.splice δ ℓ') t = deriv (τ.splice δ ℓ) t := by
    intro t ht
    have : τ'.splice δ ℓ' =ᶠ[𝓝 t] τ.splice δ ℓ := by
      filter_upwards [Ioi_mem_nhds ht] with t' ht'
      exact hs t' ht'
    exact this.deriv_eq
  ext z
  constructor
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    rw [hlead] at ht
    exact ⟨t, ht, a, ha, b, hb, c, by rw [hs t ht.1, hfr t ht.1, hd t ht.1, hcol, hdir]⟩
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    rw [← hlead] at ht
    exact ⟨t, ht, a, ha, b, hb, c, by rw [hs t ht.1, hfr t ht.1, hd t ht.1, hcol, hdir]⟩

end TailSystem

end Diagram

end RibbonGraphB

end
