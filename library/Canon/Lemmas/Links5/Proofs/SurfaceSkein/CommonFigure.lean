/-
Ribbon diagrams over a surface with a common figure are isotopic.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.CouponChange
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.SameBands
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.SameCoupons

/-!
# Ribbon diagrams over a surface with a common figure are isotopic

A ribbon diagram given by normals determines the ribbon diagrams given by band vectors to whose
pictures its figure belongs, up to isotopy.

## Main results

* `Links5.SurfaceSkein.isIsotopic_of_isFigureOf`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram EmbeddedRibbonGraph)
open RibbonGraphB (SurfaceFigure unitSquare)
open RibbonSkein.OtherBridge (unitSquare_eq)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {T T' : SkeinDiagram X Y} {F : SurfaceFigure M V}

/-- **Ribbon diagrams given by band vectors to whose pictures one figure belongs are isotopic.** -/
theorem isIsotopic_of_isFigureOf [T2Space M] (h : IsFigureOf T.picture F)
    (h' : IsFigureOf T'.picture F) : T.IsIsotopic T' := by
  choose c' R hlab hR hp using exists_isSquareDiffeo h h'
  let T₁ : SkeinDiagram X Y := CouponChange.diagram ⟨R, hR⟩
  have hsurj : ∀ d, ∃ c, c' c = d := fun d => by
    obtain ⟨c, -, ρ, hρ, -⟩ := exists_isSameCoupon h' h d
    have hsq : unitSquare = Canon.paramSquare := unitSquare_eq
    have h0 : (0 : ℝ × ℝ) ∈ Canon.paramSquare := left_mem_Icc.2 zero_le_one
    let q : unitSquare := ⟨R c 0, hsq.superset ((hR c).bijOn.mapsTo h0)⟩
    exact ⟨c, congrArg Prod.fst (T'.graph.injOn_coupon (x₁ := (c' c, 0)) (x₂ := (d, (ρ q : ℝ × ℝ)))
      h0 (hsq.subset (ρ q).2) ((hp c 0 h0).trans (hρ q)))⟩
  have hcp : ∀ c, ((fun p : Icc (0 : ℝ × ℝ) 1 => T.graph.coupon c (R c p)), T.graph.label c) =
      ((fun p : Icc (0 : ℝ × ℝ) 1 => T'.graph.coupon (c' c) p), T'.graph.label (c' c)) := fun c =>
    Prod.ext (funext fun p => (hp c p p.2).symm) (hlab c).symm
  have hc : T₁.picture.coupons = T'.picture.coupons := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact ⟨c' c, (hcp c).symm⟩
    · rintro _ ⟨d, rfl⟩
      obtain ⟨c, rfl⟩ := hsurj d
      exact ⟨c, hcp c⟩
  refine .trans _ _ _ (CouponChange.isIsotopic ⟨R, hR⟩) (isIsotopic_of_coupons_eq (F := F)
    (T := T₁) ⟨h.exists_ribbon, h.exists_normal, ?_⟩ h' hc)
  rw [couponsOf, hc]
  exact h'.coupons_eq

end Links5.SurfaceSkein

end
