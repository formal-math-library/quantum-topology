import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CompanionAdjunction
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ConjointComposition
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ForwardLifting
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InvariantAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Transport

/-!
# Adjoints of modules with dualisable underlying objects

In a simplicial infinity-category with the Segal condition restriction along morphisms of level `0`
detects left adjoints at the first end, and at the last end if composition keeps totalisations.

## Main results

* `Supplements.hasRightAdjointArrow_of_isCartesianEdge`: restriction at the first end.
* `Supplements.hasRightAdjointArrow_of_restrictions`: restriction at the last end.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- **Restriction detects left adjoints**: a Cartesian edge `ψ` of level `1` that is an identity at
the last end.  The underlying objects of the arrows, given by `ev`, detect invertible 2-morphisms
and do not change under restriction. -/
theorem hasRightAdjointArrow_of_isCartesianEdge (hΦ : IsSegalFamily Φ) (hr : HasRealisations Φ)
    (h : IsCartesianFibration (segalFamilyEnds Φ)) {U : SSet.{u}} [SSet.Quasicategory U]
    (ev : Φ _⦋1⦌ ⟶ U)
    (hev : ∀ a b, IsConservative ((arrowsBetween Φ a b).ι ≫ ev))
    (hev' : ∀ ψ : Φ _⦋1⦌ _⦋1⦌, SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ →
      IsInvertibleEdge (SSet.Edge.mk' (ev.app _ ψ)))
    (ψ : Φ _⦋1⦌ _⦋1⦌) (hψ : SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ)
    (hi : (Φ.δ 0).app _ ψ = (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ((Φ _⦋1⦌).δ 0 ψ)))
    (hN : HasRightAdjointArrow ((Φ _⦋1⦌).δ 1 ψ)) : HasRightAdjointArrow ((Φ _⦋1⦌).δ 0 ψ) := by
  have := hΦ.isIsofibration_ends.1
  obtain ⟨K⟩ := nonempty_companion hΦ h 1 ((Φ.δ 1).app _ ψ)
  obtain ⟨K'⟩ := nonempty_companion hΦ h 0 ((Φ.δ 1).app _ ψ)
  obtain ⟨T, hT, hT'⟩ := hΦ.exists_composite (f := K.arrow) (g := (Φ _⦋1⦌).δ 0 ψ)
    (K.ends_arrow.2.trans (SSet.δ_naturality_apply (Φ.δ 1) 0 ψ).symm)
  obtain ⟨e, he⟩ := K.exists_isInvertibleEdge_of_isCartesianEdge hΦ ψ hψ rfl hi T hT hT'
  obtain ⟨I⟩ := he.nonempty_invStruct
  rw [← hT']
  refine hasRightAdjointArrow_of_comp hΦ hr.hasColimitsOfShape T
    (hr.preservesColimitsOfShape_after _) (fun a => hr.preservesColimitsOfShape_before a _) ?_ ?_
    (hN.of_isInvertibleEdge I.inv ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩)
  · rw [hT]
    exact K.isConservative_composeAfter hΦ h ev hev hev'
  · rw [hT]
    exact K.hasRightAdjointArrow hΦ K'

/-- **Adjoints of modules**: an arrow `N` that ends in the target of `v` has a right adjoint if
composition with `N` keeps totalisations and the restrictions of `N`, at its last end, and of the
identity, at both ends, have right adjoints.  The underlying objects of the arrows, given by `ev`,
detect invertible 2-morphisms and totalisations and do not change under restriction. -/
theorem hasRightAdjointArrow_of_restrictions (hΦ : IsSegalFamily Φ) (hr : HasRealisations Φ)
    (h : IsCartesianFibration (segalFamilyEnds Φ)) {U : SSet.{u}} [SSet.Quasicategory U]
    (ev : Φ _⦋1⦌ ⟶ U)
    (hev : ∀ a b, IsConservative ((arrowsBetween Φ a b).ι ≫ ev))
    (hev' : ∀ ψ : Φ _⦋1⦌ _⦋1⦌, SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ →
      IsInvertibleEdge (SSet.Edge.mk' (ev.app _ ψ)))
    (hl : ∀ a b, HasColimitsOfShape (NDelta.{u} 1)
      (SSet.opFunctor.obj (arrowsBetween Φ a b : SSet.{u})))
    (hl' : ∀ a b, PreservesColimitsOfShape (NDelta.{u} 1)
      (SSet.opFunctor.map ((arrowsBetween Φ a b).ι ≫ ev)))
    {v : Φ _⦋0⦌ _⦋1⦌} (ψ θ : Φ _⦋1⦌ _⦋1⦌) (hψ : SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ)
    (hψ₁ : (Φ.δ 1).app _ ψ = (Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ ((Φ _⦋1⦌).δ 0 ψ)))
    (hψ₀ : (Φ.δ 0).app _ ψ = v)
    (hN : ∀ b, PreservesColimitsOfShape (NDelta.{u} 1)
      (SSet.opFunctor.map (composeAfter Φ ((Φ _⦋1⦌).δ 0 ψ) b)))
    (hN' : HasRightAdjointArrow ((Φ _⦋1⦌).δ 1 ψ))
    (hθ : SSet.IsCartesianEdge (segalFamilyEnds Φ) θ) (hθ₁ : (Φ.δ 1).app _ θ = v)
    (hθ₀ : (Φ.δ 0).app _ θ = v)
    (hθ' : (Φ _⦋1⦌).δ 0 θ = (Φ.σ 0).app _ ((Φ _⦋0⦌).δ 0 v))
    (hS : HasRightAdjointArrow ((Φ _⦋1⦌).δ 1 θ)) :
    HasRightAdjointArrow ((Φ _⦋1⦌).δ 0 ψ) := by
  have := hΦ.isIsofibration_ends.1
  obtain ⟨K⟩ := nonempty_companion hΦ h 0 v
  -- the conjoint has a right adjoint
  have hκ : HasRightAdjointArrow K.arrow := by
    have hi (i : Fin 2) : (Φ.δ i).app _ ((Φ.σ 0).app _ ((Φ _⦋0⦌).δ 0 v)) = (Φ _⦋0⦌).δ 0 v := by
      fin_cases i
      · exact congrArg (fun f => f.app _ ((Φ _⦋0⦌).δ 0 v)) (Φ.δ_comp_σ_self (i := 0))
      · exact congrArg (fun f => f.app _ ((Φ _⦋0⦌).δ 0 v)) (Φ.δ_comp_σ_succ (i := 0))
    obtain ⟨ψ', hψ', hψ'₁, hψ'₂⟩ := h.2 ((Φ.σ 0).app _ ((Φ _⦋0⦌).δ 0 v))
      ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 0 v), v)
      (Prod.ext ((SSet.δ_comp_σ_self_apply 0 _).trans (hi 1).symm) (hi 0).symm)
    rw [← isCartesianEdge_iff_isCoCartesianEdge_op] at hψ'₂
    obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hψ'₂ θ (hθ'.trans hψ'.symm)
      ((Φ _⦋0⦌).σ 1 v, (Φ _⦋0⦌).σ 0 v)
      (hψ'₁.trans (Prod.ext (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl v).symm
        (SSet.δ_comp_σ_self_apply 0 v).symm)).symm
      (Prod.ext ((SSet.δ_comp_σ_self_apply 1 v).trans hθ₁.symm)
        ((SSet.δ_comp_σ_succ_apply 0 v).trans hθ₀.symm))
    have := hΦ.isIsofibration_ends.2.1
    have hχ := IsCartesianEdge.first_of_triangle h.1 σ (by rwa [hσ₀]) (by rwa [hσ₁])
    have hχ' : (Φ.δ 0).app _ ((Φ _⦋1⦌).δ 2 σ) = (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 v) :=
      (SSet.δ_naturality_apply (Φ.δ 0) 2 σ).trans ((congrArg _ (congrArg Prod.snd hσ)).trans
        (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) v))
    have hκ := hasRightAdjointArrow_of_isCartesianEdge hΦ hr h ev hev hev' _ hχ
      (hχ'.trans (congrArg _ (.symm ((SSet.δ_naturality_apply (Φ.δ 0) 0 _).trans
        ((congrArg _ hχ').trans (SSet.δ_comp_σ_self_apply 0 _))))))
      (((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).trans (congrArg _ hσ₁)) ▸ hS)
    have hκ : HasRightAdjointArrow ((Φ _⦋1⦌).δ 1 ψ') :=
      ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).trans (congrArg _ hσ₀)) ▸ hκ
    have h₁ : (Φ.δ 1).app _ ((Φ.σ 0).app _ K.arrow) = K.arrow :=
      congrArg (fun f => f.app _ K.arrow) (Φ.δ_comp_σ_succ (i := 0))
    have h₂ : (Φ.δ 2).app _ ((Φ.σ 0).app _ K.arrow) = (Φ.σ 0).app _ ((Φ _⦋0⦌).δ 0 v) :=
      (congrArg (fun f => f.app _ K.arrow) (Φ.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide))).trans
        (congrArg ((Φ.σ 0).app _) K.source_arrow)
    obtain ⟨e, he⟩ := K.exists_isInvertibleEdge_conjoint hΦ ev hev hev' ψ' hψ'₂
      ((congrArg Prod.fst hψ'₁).trans (congrArg _ (.trans (hi 1).symm (congrArg _ hψ'.symm))))
      (congrArg Prod.snd hψ'₁) _ (h₂.trans hψ'.symm)
      (congrArg (fun f => f.app _ K.arrow) (Φ.δ_comp_σ_self (i := 0)))
    obtain ⟨I⟩ := he.nonempty_invStruct
    have := hκ.of_isInvertibleEdge I.inv ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
    rwa [h₁] at this
  -- the triangle
  obtain ⟨T, hT, hT'⟩ := hΦ.exists_composite (f := (Φ _⦋1⦌).δ 0 ψ) (g := K.arrow) (by
    rw [SSet.δ_naturality_apply, hψ₀, K.source_arrow])
  obtain ⟨e, he⟩ := K.exists_isInvertibleEdge_conjoint hΦ ev hev hev' ψ hψ hψ₁ hψ₀ T hT hT'
  obtain ⟨I⟩ := he.nonempty_invStruct
  have := hasRightAdjointArrow_of_comp_before hΦ hl T (by
    rw [hT']
    exact fun a => K.preservesColimitsOfShape_op_composeBefore ev hΦ h hev' a hev hl hl') (by
    rw [hT]
    exact hN) (by
    rw [hT']
    exact fun a => K.isConservative_composeBefore ev hΦ h hev' a hev) (by rwa [hT'])
      (hN'.of_isInvertibleEdge I.inv ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩)
  rwa [hT] at this

end Supplements

end
