/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreLoop
import Canon.Lemmas.NormalSurfaces.SeifertClass.SectionGroup
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.OfBasis

/-!
# The group over the punctured base from a section with its directions

Over the base less the centres a section makes the group twisted free on a basis whose loops keep
the direction of the fibres exactly as the generators keep the orientation. The round fibre and
the fibre of the chart are injective loops in one fibre, so the loops of the part over the disc
are such generators.

## Main results

* `NormalSurfaces.SeifertClass.DiscPart.exists_twistedFree_of_section`: the generators.
-/

open Set Manifold3 FundamentalGroup
open Canon.AxisPunctures (complement base lasso)
open scoped Manifold

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {J : ℂ → Quotient S.fibres} {s : Quotient S.fibres → M} {T : Set (ℂ × Circle → M)}

/-- **The generators of the part over the disc from a section with its directions.** -/
theorem DiscPart.exists_twistedFree_of_section {r : ℕ} {α : Fin (r + 1) → ℕ}
    {β : Fin (r + 1) → ℤ} (D : DiscPart o S J s α β) {R : Set (Quotient S.fibres)}
    [PathConnectedSpace ↥(bundleOver S R)] (hs : IsRoundSection S T R s)
    (Jc : C(complement (r + 1), R)) (hJc : ∀ z, (Jc z : Quotient S.fibres) = J z)
    (x₀ : directions S T R s) (hx₀ : Jc (base (r + 1)) = directionMap x₀) {ε : Bool} {g : ℕ}
    (ψ : FundamentalGroup R (directionMap x₀) ≃* FreeGroup (Gen ε g r))
    (hψcone : ∀ i : Fin r,
      ψ (mapOfEq Jc hx₀ (lasso (r + 1) i.castSucc)) = FreeGroup.of (cone i))
    (hψlast : ψ (mapOfEq Jc hx₀ (lasso (r + 1) (Fin.last r))) =
      surfaceWord ε g r * (baseWord ε g r)⁻¹ * (surfaceWord ε g r)⁻¹)
    (hkeep : ∀ a, KeepsDirection hs x₀ (ψ.symm (FreeGroup.of a)) ↔ baseSign a = 1)
    (hsub : discSpace S J (r + 1) ⊆ bundleOver S R) :
    ∃ y : Option (Gen ε g r) → FundamentalGroup ↥(bundleOver S R)
        (ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1)))),
      IsTwistedFree y ∧
      y none = FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass ∧
      (∀ i : Fin r, y (some (cone i)) =
        FundamentalGroup.map (ContinuousMap.inclusion hsub) _ (coneLoop D.sectionMap i.castSucc)) ∧
      FundamentalGroup.map (ContinuousMap.inclusion hsub) _
          (coneLoop D.sectionMap (Fin.last r)) =
        FreeGroup.lift y (liftWord (surfaceWord ε g r)) *
          (FreeGroup.lift y (liftWord (baseWord ε g r)))⁻¹ *
          (FreeGroup.lift y (liftWord (surfaceWord ε g r)))⁻¹ := by
  have hx := hs.isTwistedFree_sectionGen x₀ ψ hkeep
  have hD : ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1))) =
      SeifertClass.sectionMap hs (directionMap x₀) := Subtype.ext ((D.coe_sectionMap _).trans
        (congrArg s ((hJc _).symm.trans (congrArg Subtype.val hx₀))))
  -- the two fibres
  set G : C(Circle, ↥(bundleOver S R)) := (ContinuousMap.inclusion hsub).comp D.fibreMap with hG
  have hG1 : G 1 = ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1))) :=
    congrArg (ContinuousMap.inclusion hsub) D.fibreMap_one
  have hF1 : ((directionProdMap hs).comp (sliceRight x₀)) 1 =
      SeifertClass.sectionMap hs (directionMap x₀) := directionProd_one hs x₀
  have hclass : FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass =
      mapOfEq G hG1 (Circle.positiveGenerator 1) := by
    rw [eq_mapOfEq_of_commute D.fibreMap_one D.representsLoop_fibreClass D.fibreClass_commute,
      ← mapOfEq_rfl, mapOfEq_mapOfEq]
  have hfib : sectionFibre hs x₀ = mapOfEq ((directionProdMap hs).comp (sliceRight x₀)) hF1
      (Circle.positiveGenerator 1) := mapOfEq_mapOfEq _ _ _ _ _
  have hsign : mapOfEq (ContinuousMap.id _) hD.symm (sectionFibre hs x₀) =
      FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass ∨
      mapOfEq (ContinuousMap.id _) hD.symm (sectionFibre hs x₀) =
        (FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass)⁻¹ := by
    have e : mapOfEq (ContinuousMap.id _) hD.symm (sectionFibre hs x₀) =
        mapOfEq ((directionProdMap hs).comp (sliceRight x₀)) (hF1.trans hD.symm)
          (Circle.positiveGenerator 1) :=
      (congrArg _ hfib).trans ((mapOfEq_mapOfEq (ContinuousMap.id _)
        ((directionProdMap hs).comp (sliceRight x₀)) hF1 hD.symm _).trans
          (mapOfEq_congr (ContinuousMap.id_comp _) _ (hF1.trans hD.symm) _))
    suffices h : mapOfEq ((directionProdMap hs).comp (sliceRight x₀)) (hF1.trans hD.symm)
          (Circle.positiveGenerator 1) = mapOfEq G hG1 (Circle.positiveGenerator 1) ∨
        mapOfEq ((directionProdMap hs).comp (sliceRight x₀)) (hF1.trans hD.symm)
          (Circle.positiveGenerator 1) = (mapOfEq G hG1 (Circle.positiveGenerator 1))⁻¹ from
      h.imp (fun h => (e.trans h).trans hclass.symm)
        fun h => (e.trans h).trans (congrArg (·⁻¹) hclass).symm
    refine eq_or_eq_inv_of_fibre_loops (S := S) G _ hG1 (hF1.trans hD.symm) (fun u v h => ?_)
      (fun u v h => ?_) (fun u => ?_) fun u => ?_
    · exact D.injective_fibreMap (Subtype.ext (congrArg (fun z : ↥(bundleOver S R) => (z : M)) h))
    · exact hs.dirCoord_injective x₀ (congrArg (fun z : ↥(bundleOver S R) => (z : M)) h)
    · refine (D.fibreMk_fibreMap u).trans ?_
      refine ((congrArg S.fibreMk (congrArg Subtype.val hD)).trans ?_).symm
      exact (hs.fibreMk_eq _ (directionMap x₀).2).trans
        ((congrArg Subtype.val hx₀).symm.trans (hJc _))
    · refine (hs.fibreMk_dirCoord x₀ u).trans ?_
      exact ((congrArg S.fibreMk (congrArg Subtype.val hD)).trans
        (hs.fibreMk_eq _ (directionMap x₀).2)).symm
  -- everything at the base point of the chart
  suffices key : ∀ (b : R) (hb : Jc (base (r + 1)) = b)
      (ψ : FundamentalGroup R b ≃* FreeGroup (Gen ε g r))
      (x : Option (Gen ε g r) → FundamentalGroup ↥(bundleOver S R) (SeifertClass.sectionMap hs b))
      (heq : (ContinuousMap.id _) (SeifertClass.sectionMap hs b) =
        ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1)))),
      (∀ i : Fin r, ψ (mapOfEq Jc hb (lasso (r + 1) i.castSucc)) = FreeGroup.of (cone i)) →
      ψ (mapOfEq Jc hb (lasso (r + 1) (Fin.last r))) =
        surfaceWord ε g r * (baseWord ε g r)⁻¹ * (surfaceWord ε g r)⁻¹ →
      IsTwistedFree x →
      (∀ a, x (some a) =
        FundamentalGroup.map (SeifertClass.sectionMap hs) _ (ψ.symm (FreeGroup.of a))) →
      (mapOfEq (ContinuousMap.id _) heq (x none) =
        FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass ∨
      mapOfEq (ContinuousMap.id _) heq (x none) =
        (FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass)⁻¹) →
      ∃ y : Option (Gen ε g r) → FundamentalGroup ↥(bundleOver S R)
          (ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1)))),
        IsTwistedFree y ∧
        y none = FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass ∧
        (∀ i : Fin r, y (some (cone i)) = FundamentalGroup.map (ContinuousMap.inclusion hsub) _
          (coneLoop D.sectionMap i.castSucc)) ∧
        FundamentalGroup.map (ContinuousMap.inclusion hsub) _
            (coneLoop D.sectionMap (Fin.last r)) =
          FreeGroup.lift y (liftWord (surfaceWord ε g r)) *
            (FreeGroup.lift y (liftWord (baseWord ε g r)))⁻¹ *
            (FreeGroup.lift y (liftWord (surfaceWord ε g r)))⁻¹ from
    key _ hx₀ ψ _ hD.symm hψcone hψlast hx (fun a => rfl) hsign
  rintro _ rfl ψ x heq hc hl hx hsome hnone
  exact D.exists_twistedFree_of_basis (SeifertClass.sectionMap hs) (fun b => rfl) Jc hJc hsub
    ψ (fun i => by rw [← mapOfEq_rfl]; exact hc i) (by rw [← mapOfEq_rfl]; exact hl) hx hsome heq
    hnone

end NormalSurfaces.SeifertClass
