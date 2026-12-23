/-
Ribbon diagrams over a surface with other normals.
-/
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.Fields
import Canon.Published5.RibbonIsotopy

/-!
# Ribbon diagrams over a surface with other normals

The normals of the ribbons of a diagram over a surface may be replaced by other vectors that are
nowhere tangent to the cores, lie in front of the coupons and agree with the old ones near the free
ends. When all vectors between the old and the new ones are such vectors too, the new diagram is
isotopic to the old one.

## Main definitions and results

* `Links5.SurfaceSkein.IsNormalField`: vectors that may replace the normals of a diagram.
* `Links5.SurfaceSkein.IsNormalField.ribbonIsotopyStep_diagram`: the new diagram is isotopic to the
  old one.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace Function
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Published5 (RibbonIsotopyStep)
open RibbonGraphB (SurfaceBoundary SurfaceDiagram IsOrientedAtlas spaceDeriv det3 level
  IsSurfaceLegAt)
open FurtherNotions.RibbonGraphB.SurfaceDiagram (Data data_injective)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Vectors along the ribbons of a diagram over a surface that may replace its normals. -/
structure IsNormalField (S : SurfaceDiagram U A B)
    (ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ) : Prop where
  smooth (r : Fin S.graph.ribbons) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(S.strand r s).1, ((ν r s).1, (ν r s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
      ContDiff ℝ ∞ fun s => (ν r s).2.2
  independent (r : Fin S.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![spaceDeriv (S.strand r) s 1, ν r s]
  periodic (r : Fin S.graph.ribbons) (hr : S.graph.annular r = true) : Periodic (ν r) 1
  front (c : Fin S.graph.coupons) (b : Fin S.graph.ribbons × Bool) (top : Bool) (x : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : IsSurfaceLegAt (S.strand b.1) (S.framing b.1) (S.plaque c) b.2 top x) :
    0 < det3 (spaceDeriv (S.plaque c) (x, level top) (1, 0))
      (spaceDeriv (S.plaque c) (x, level top) (0, 1)) (ν b.1 (level b.2))
  free (b : Fin S.graph.ribbons × Bool) (hb : S.graph.IsFree b) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), ν b.1 s = S.framing b.1 s

namespace IsNormalField

variable {S : SurfaceDiagram U A B} {ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ}

/-- The diagram with the new normals. -/
def diagram (h : IsNormalField S ν) : SurfaceDiagram U A B where
  __ := S
  framing := ν
  framing_contMDiff := h.smooth
  framing_independent := h.independent
  annular_periodic r hr := ⟨(S.annular_periodic r hr).1, h.periodic r hr⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
    refine ⟨xs, h1, h2, (((List.forall₂_and_left ..).2 ⟨h2, h3.flip⟩).imp ?_).flip⟩
    exact fun x b hx => ⟨hx.2.1, hx.2.2.1, h.front c b top x hx.1 hx.2⟩
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := S.free_end b hb
    have h0 := (h.free b hb).self_of_nhdsWithin (RibbonGraphB.level_mem_Icc b.2)
    refine ⟨top, a, ha, h1, h2, h3, h0.trans h4, ?_⟩
    filter_upwards [h5, h.free b hb] with s hs hs'
    exact ⟨hs.1, hs'.trans (hs.2.trans h0.symm)⟩

/-- **The diagram with the new normals is isotopic to the old one** when all vectors between the old
and the new normals may replace the old ones. -/
theorem ribbonIsotopyStep_diagram (h : IsNormalField S ν) (hl : ∀ l ∈ Icc (0 : ℝ) 1,
    IsNormalField S fun r s => (1 - l) • S.framing r s + l • ν r s) :
    RibbonIsotopyStep S h.diagram := by
  refine ⟨fun t => (hl t t.2).diagram, ⟨S.graph, S.colouring, fun r p => S.strand r p.2,
    fun r p => (1 - p.1) • S.framing r p.2 + p.1 • ν r p.2, fun c p => S.plaque c p.2,
    fun r => ⟨?_, ?_, ?_⟩, fun c => ?_, fun t => rfl⟩, ?_, ?_⟩
  · exact ((S.contMDiff_strand r).comp contDiff_snd.contMDiff).contMDiffOn
  · have hs : ∀ {n : ℝ → ℝ × ℝ}, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
        (⟨(S.strand r s).1, n s⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) → ContMDiff 𝓘(ℝ, ℝ × ℝ)
          𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p : ℝ × ℝ =>
            (⟨(S.strand r p.2).1, n p.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) := fun hn =>
      hn.comp contDiff_snd.contMDiff
    exact (Canon.contMDiff_smul_add_smul (hs (S.framing_contMDiff r).1) (hs (h.smooth r).1)
      (contDiff_const.sub contDiff_fst).contMDiff contDiff_fst.contMDiff).contMDiffOn
  · exact (((contDiff_const.sub contDiff_fst).smul
      ((S.framing_contMDiff r).2.comp contDiff_snd)).add
        (contDiff_fst.smul ((h.smooth r).2.comp contDiff_snd))).contDiffOn
  · exact ((S.contMDiff_plaque c).comp contDiff_snd.contMDiff).contMDiffOn
  · refine data_injective ?_
    have e : (fun r s => (1 - (0 : ℝ)) • S.framing r s + (0 : ℝ) • ν r s) = S.framing := by
      simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact congrArg (fun n => (⟨S.graph, S.colouring, S.strand, n, S.plaque⟩ :
      Data C M)) e
  · refine data_injective ?_
    have e : (fun r s => (1 - (1 : ℝ)) • S.framing r s + (1 : ℝ) • ν r s) = ν := by
      simp only [sub_self, one_smul, zero_smul, zero_add]
    exact congrArg (fun n => (⟨S.graph, S.colouring, S.strand, n, S.plaque⟩ :
      Data C M)) e

end IsNormalField

end Links5.SurfaceSkein

end
