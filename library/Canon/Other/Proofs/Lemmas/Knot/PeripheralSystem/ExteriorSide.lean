import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Manifold.SmoothTube

/-!
# The exterior of a smooth tube as a side in space

Seen from a point of the core, the exterior of a smooth tube in the three-sphere is a connected
compact side whose edge is the boundary torus, and discs retreat to it from an open set of space
in which spheres bound balls.

## Main results

* `Canon.IsSmoothTube.exists_exteriorSide`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Canon

open Chartwise

/-- The exterior of a smooth tube as a compact side in space, with the boundary torus as edge. -/
theorem IsSmoothTube.exists_exteriorSide {σ : SolidTorus → SphereThree} (hs : IsSmoothTube σ)
    (hσ : IsTube σ) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 3))) (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (Θ : {x // 0 ≤ h x} ≃ₜ knotExterior σ) (ε : {x // h x = 0} ≃ₜ Torus),
      IsOpen O ∧ SpheresBoundBalls O ∧ {x | 0 ≤ h x} ⊆ O ∧ DiscsRetreat O {x | 0 ≤ h x} ∧
      IsCompactSide h ∧ IsConnected {x | 0 ≤ h x} ∧ SpheresBoundBalls {x | 0 < h x} ∧
      ∀ x, Θ (edgeIncl h x) = hσ.isTubeFamily.boundaryTorus () (ε x) := by
  obtain ⟨f, hf, hfs, hfd, hσf⟩ := hs
  have hext : knotExterior σ = (f '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ := by
    simp only [tubeExterior, iUnion_const]
    rw [← image_openPart_eq f]
    exact congrArg _ (image_congr fun q _ => hσf q)
  obtain ⟨O, hO, hOb, hside⟩ := exists_tubeExterior_sides hf hfs hfd
  obtain ⟨h, hh, hc, -, hsub, hb, ⟨ρ, hρ⟩, Θ₀, hΘ₀⟩ := hside 1 one_pos
  let Θ : {x // 0 ≤ h x} ≃ₜ knotExterior σ := Θ₀.trans (Homeomorph.setCongr hext.symm)
  let i : Torus → knotExterior σ := hσ.isTubeFamily.boundaryTorus ()
  have hi : ∀ t, h (Θ.symm (i t)).1 = 0 := fun t => by
    refine (hΘ₀ (Θ.symm (i t))).2 ?_
    rw [show (Θ₀ (Θ.symm (i t)) : SphereThree) = (Θ (Θ.symm (i t)) : SphereThree) from rfl,
      Θ.apply_symm_apply]
    exact ⟨(t.1, (t.2 : ℂ)), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe t.2)⟩,
      (hσf (SolidTorus.boundaryMap t)).symm⟩
  let g : Torus → {x // h x = 0} := fun t => ⟨(Θ.symm (i t)).1, hi t⟩
  have hg : Continuous g := (continuous_subtype_val.comp
    (Θ.symm.continuous.comp hσ.continuous_boundaryTorus)).subtype_mk _
  have hgΘ : ∀ t, Θ (edgeIncl h (g t)) = i t := fun t =>
    (congrArg Θ (show edgeIncl h (g t) = Θ.symm (i t) from Subtype.ext rfl)).trans
      (Θ.apply_symm_apply _)
  have hbij : Bijective g := by
    refine ⟨fun s t hst => ?_, fun x => ?_⟩
    · have h1 : i s = i t := 
        (hgΘ s).symm.trans ((congrArg (fun u => Θ (edgeIncl h u)) hst).trans (hgΘ t))
      have h2 : SolidTorus.boundaryMap s = SolidTorus.boundaryMap t :=
        hσ.isEmbedding.injective (congrArg Subtype.val h1 :)
      exact Prod.ext (congrArg Prod.fst h2 :)
        (Subtype.ext (congrArg (fun p : SolidTorus => (p.2 : ℂ)) h2 :))
    · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hx⟩ := (hΘ₀ (edgeIncl h x)).1 x.2
      refine ⟨(z, ⟨w, hw⟩), Subtype.ext ?_⟩
      have h1 : i (z, ⟨w, hw⟩) = Θ (edgeIncl h x) :=
        Subtype.ext ((hσf _).trans hx)
      exact congrArg (fun u => (u : EuclideanSpace ℝ (Fin 3)))
        (congrArg Subtype.val ((congrArg Θ.symm h1).trans (Θ.symm_apply_apply _)) :)
  let ε : {x // h x = 0} ≃ₜ Torus :=
    (hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij)).symm
  refine ⟨O, h, Θ, ε, hO, hOb, hsub, .of_retraction ρ hρ, hh, hc, hb, fun x => ?_⟩
  have hx : g (ε x) = x := ε.symm_apply_apply x
  conv_lhs => rw [← hx]
  exact hgΘ _

end Canon

end
