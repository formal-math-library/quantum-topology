/-
A chart of space along an annulus.
-/
import Canon.Lemmas.RibbonGraph.Bands.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Charts along annuli

* `RibbonGraphB.circleMap`: a map that is periodic in its first argument, as a map of the circle.
* `RibbonGraphB.Diagram.IsBands.exists_chart_annular`: a chart of space along an annulus, whose
  first coordinate is a point of the circle.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- A map that is periodic in its first argument, as a map of the circle. -/
def circleMap {G Y : Type*} {F : ℝ × G → Y} (hF : ∀ g, Periodic (fun t => F (t, g)) 1)
    (p : AddCircle (1 : ℝ) × G) : Y :=
  (hF p.2).lift p.1

/-- If a periodic map is a chart near a point, so is the map of the circle. -/
theorem exists_chart_circleMap {G Y : Type*} [TopologicalSpace G] [TopologicalSpace Y]
    {F : ℝ × G → Y} (hF : ∀ g, Periodic (fun t => F (t, g)) 1) {t : ℝ} {g : G}
    (c : OpenPartialHomeomorph (ℝ × G) Y) (hc : (t, g) ∈ c.source) (hcF : ⇑c = F) :
    ∃ c' : OpenPartialHomeomorph (AddCircle (1 : ℝ) × G) Y, (↑t, g) ∈ c'.source ∧
      EqOn (circleMap hF) c' c'.source := by
  let k := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t - 1 / 2)).prod (.refl G)
  have ht : (t, g) ∈ k.source := ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hkt : k.symm (↑t, g) = (t, g) := k.left_inv ht
  refine ⟨k.symm.trans c, ⟨k.map_source ht, ?_⟩, fun p hp => ?_⟩
  · show k.symm (↑t, g) ∈ c.source
    rwa [hkt]
  · show _ = c (k.symm p)
    rw [hcF]
    conv_lhs => rw [← k.right_inv hp.1]
    rfl

end RibbonGraphB

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {β : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **A chart along an annulus.**  Its first coordinate runs along the circle. -/
theorem IsBands.exists_chart_annular (h : D.IsBands β) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) :
    ∃ c : OpenPartialHomeomorph (AddCircle (1 : ℝ) × ℝ × ℝ) (ℝ × ℝ × ℝ),
      univ ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ c.source ∧ ∀ t s : ℝ, c (↑t, s, 0) = β r (t, s) := by
  have hβ := h.contDiff r
  have hadd (q : ℝ × ℝ) : q + (1, 0) = (q.1 + 1, q.2) := Prod.ext rfl (add_zero _)
  have hper (s : ℝ) : Periodic (fun t => fderiv ℝ (β r) (t, s)) 1 := fun t => by
    have h1 : (fun q : ℝ × ℝ => β r (q + (1, 0))) = β r := funext fun q => by
      rw [hadd]
      exact h.periodic r hr q.2 q.1
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := β r) (x := (t, s)) (1, 0)
    rw [h1, hadd] at h2
    exact h2.symm
  have hF (g : ℝ × ℝ) :
      Periodic (fun t => thicken (β r) (chartNormal (β r)) (t, g)) 1 := fun t => by
    have h1 := h.periodic r hr g.1 t
    have h2 := hper g.1 t
    simp only at h1 h2
    simp only [thicken, chartNormal, h1, h2]
  have hf (t s : ℝ) : circleMap hF (↑t, s, 0) = β r (t, s) := by
    show thicken (β r) _ _ = _
    simp [thicken]
  obtain ⟨c, hc, hcf⟩ := exists_openPartialHomeomorph_of_injOn (f := circleMap hF)
    (K := univ ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0})
    (isCompact_univ.prod (isCompact_Icc.prod isCompact_singleton)) (fun p hp p' hp' hpp => by
      obtain ⟨z, s, u⟩ := p
      obtain ⟨z', s', u'⟩ := p'
      obtain ⟨-, hs, rfl : u = 0⟩ := hp
      obtain ⟨-, hs', rfl : u' = 0⟩ := hp'
      obtain ⟨t, ht, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ z
      obtain ⟨t', ht', rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ z'
      rw [zero_add] at ht ht'
      rw [hf, hf] at hpp
      rcases (h.injective r r _ _ ⟨Ico_subset_Icc_self ht, hs⟩ ⟨Ico_subset_Icc_self ht', hs'⟩ hpp).2
        with h1 | ⟨-, h1, -⟩
      · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
      · rcases abs_eq one_pos.le |>.1 h1 with h1 | h1 <;> simp only at h1 <;>
          linarith [ht.1, ht.2, ht'.1, ht'.2]) fun ⟨z, s, u⟩ ⟨_, hs, hu⟩ => by
      obtain rfl : u = 0 := hu
      obtain ⟨t, ht, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ mem_univ z
      rw [zero_add] at ht
      obtain ⟨c, hc, hcf⟩ := exists_chart_thicken (hβ.contDiffAt.hasStrictFDerivAt (by simp))
        (h.immersion r (t, s) ⟨Ico_subset_Icc_self ht, hs⟩) (contDiff_chartNormal hβ) rfl
      exact exists_chart_circleMap hF c hc hcf
  exact ⟨c, hc, fun t s => by rw [hcf, hf]⟩

end RibbonGraphB.Diagram
