/-
The plane diagram of the bands of a standard crossing with the crossing changed.
-/
import Canon.Lemmas.Diagram.ColumnCrossing
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic

/-!
# The diagram of a changed crossing

Let a family of bands `b₁` of `ℝ³` be in standard position at a crossing, over a plane diagram
`D₁` of its cores, and let `bm` be a family of bands whose cores have the same vertical
projection, are the cores of `b₁` outside the box of the crossing and have the opposite height
over the centre of the chart inside.  Then the cores of `bm` project onto the diagram `D₁` with
the crossing under the centre changed.  If moreover `D₁` is the image of a plane diagram `D`
under a plane isotopy, the diagram `D` with the corresponding crossing changed is a diagram of
the cores of `bm`.

## Main results

* `Skein.KauffmanSphere.IsStandardCrossing.isDiagramOf_crossingChange`: the diagram with the
  crossing changed is a diagram of the cores of the changed bands.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

namespace IsStandardCrossing

/-- **The diagram of the changed crossing.**  Let the family of bands `b₁` be in standard
position at a crossing over the plane diagram `D₁`, and let the cores of the family of bands
`bm` have the same vertical projection as the cores of `b₁`, be equal to them outside the box of
the crossing and have the opposite height over the centre `q₀` of the chart inside.  Let `D₁`
be the image of the plane diagram `D` under the end `ψ 1` of a smooth family of diffeomorphisms
of the plane starting at the identity, with the same overcrossings, and let `D'` be the diagram
with the curves of `D` and the overcrossings of `D` except at the point `x` which `ψ 1` sends
under `q₀`, where they are exchanged.  Then `D'` is a plane diagram of the cores of `bm`. -/
theorem isDiagramOf_crossingChange {n : ℕ} {b₁ : Fin n → ℝ × ℝ → E3}
    {hb₁ : IsBandFamily 𝓘(ℝ, E3) b₁} {D₁ : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b₁ hb₁ D₁ q₀ ε η) {bm : Fin n → ℝ × ℝ → E3}
    (hbm : IsBandFamily 𝓘(ℝ, E3) bm)
    (hprojm : ∀ i s, vertProj (bm i (s, 0)) = vertProj (b₁ i (s, 0)))
    (houtm : ∀ i s, b₁ i (s, 0) ∉ boxChart q₀ ε η '' crossBox → bm i (s, 0) = b₁ i (s, 0))
    (hinm : ∀ i s, b₁ i (s, 0) ∈ boxChart q₀ ε η '' crossBox →
      bm i (s, 0) 2 - q₀ 2 = -(b₁ i (s, 0) 2 - q₀ 2))
    {D D' : PlaneDiagram n}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)}
    (hψs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞)
    (hD₁ : ∀ i t, D₁ i t = ψ 1 (D i t)) (hov₁ : ∀ i t, D₁.IsOver i t ↔ D.IsOver i t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ψ 1 x = vertProj q₀) (hc' : ∀ i t, D' i t = D i t)
    (hov' : ∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ x)) :
    D'.IsDiagramOf (coreLink bm hbm) := by
  obtain ⟨P₁, o₁, comp₁, par₁, c₁, hm₁, hc₁⟩ := hs.exists_isMarking
  obtain ⟨D₁', hfun, hovD, -⟩ := hm₁.exists_crossingChange c₁
  have hproj' : D₁'.IsProjectionOf (coreLink bm hbm) := by
    refine ⟨fun i t => ?_, fun i j s t hst hne' => ?_⟩
    · rw [hfun, hs.proj.1]
      exact (hprojm i _).symm
    · rw [hfun, hfun] at hst
      rw [hovD, hc₁, hs.lt_crossingChange_iff hbm houtm hinm hst hne',
        hs.proj.2 i j s t hst hne']
  have hiso : D'.NumberedIsotopic D₁' := by
    refine ⟨fun _ => id, fun _ => isCircleReparam_id,
      ⟨inferInstance, inferInstance, ψ, hψs, hψ0, funext fun p => ?_⟩, fun i t => ?_⟩
    · show ψ 1 (D' p.1 (id p.2)) = D₁' p.1 p.2
      rw [hfun, hD₁, hc', id]
    · show D₁'.IsOver i t ↔ D'.IsOver i t
      rw [hovD, hov', hov₁, hc₁, ← hx, hD₁]
      exact iff_congr Iff.rfl ((ψ 1).injective.ne_iff)
  exact hiso.symm.isDiagramOf hproj'.isDiagramOf

end IsStandardCrossing

end KauffmanSphere

end Skein
