import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.FibreColimits
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.Stable.JointlyConservative
import Canon.Lemmas.RefinedNotions.ModuleComparison.OnePosition

/-!
# Conservative maps and realisations on the fibres over all positions

A map of symmetric monoidal infinity-categories that keeps the coCartesian edges over the maps
`ρ^i` is conservative, or keeps geometric realisations, on every fibre if it does so on the
underlying infinity-categories.

## Main results

* `RefinedNotions.isConservative_fibreMap_of_rho`
* `RefinedNotions.preservesColimitsOfShape_fibreMap_of_rho`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace RefinedNotions

variable {X Y : SSet.{u}} {p : X ⟶ NFin.{u}} {r : Y ⟶ NFin.{u}}

/-- The identity is cofinal. -/
theorem isCofinal_id (K : SSet.{u}) : InfinityCat.IsCofinal (𝟙 K) :=
  isCofinal_of_retraction _ (𝟙 _) (Category.comp_id _) (fst _ _) (ι₀_fst _)
    ((ι₁_fst _).trans (Category.comp_id _).symm) (by simp)

/-- The functors associated to the maps `ρ^i` are jointly conservative. -/
theorem isInvertibleEdge_of_segal {Z : SSet.{u}} {ι : Type} {D : ι → SSet.{u}} {G : ∀ i, Z ⟶ D i}
    (hG : IsEquivalence (Pi.lift G)) {x y : Z _⦋0⦌} (e : Edge x y)
    (he : ∀ i, IsInvertibleEdge (e.map (G i))) : IsInvertibleEdge e :=
  hG.isInvertibleEdge_of_map e (isInvertibleEdge_pi _ fun i => isInvertibleEdge_of_edge_eq
    (f := e.map (G i)) (congrArg (fun φ => φ.app _ e.edge) (Pi.lift_π G i)).symm (he i))

variable (hp : IsSymmetricMonoidal p) (hr : IsSymmetricMonoidal r) {F : X ⟶ Y} (hF : F ≫ r = p)
  (hi : ∀ (n : ℕ) (i : Fin n) (e : X _⦋1⦌), p.app _ e = (NFin.rho n i).edge →
    IsCoCartesianEdge p e → IsCoCartesianEdge r (F.app _ e))

include hp hr hi

/-- **Conservative at one position, conservative at all**. -/
theorem isConservative_fibreMap_of_rho (h₁ : IsConservative (fibreMap F hF (NFin.pt 1))) (n : ℕ) :
    IsConservative (fibreMap F hF (NFin.pt n)) := by
  intro x y e he
  have := hr.isCoCartesianFibration.1
  have := hp.isCoCartesianFibration.1
  have : ∀ s, Quasicategory (fibre r s : SSet.{u}) := quasicategory_fibre r
  have : ∀ s, Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p
  obtain ⟨G, hG, hGe⟩ := hp.segal n
  refine isInvertibleEdge_of_segal hGe e fun i => h₁ _ ?_
  obtain ⟨G', hG'⟩ := hr.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.rho n i)
  have h : AreNaturallyEquivalent (fibreMap F hF (NFin.pt n) ≫ G')
      (G i ≫ fibreMap F hF (NFin.pt 1)) :=
    areNaturallyEquivalent_fibreMap_of_edge hr.isCoCartesianFibration hF (hi n i) (hG i) hG'
  exact (isInvertibleEdge_map_iff_of_areNaturallyEquivalent h e).1 (he.map G')

/-- **Geometric realisations are kept at all positions** if they are at one. -/
theorem preservesColimitsOfShape_fibreMap_of_rho
    (hpK : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) p)
    (hrK : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) r)
    (h₁ : PreservesColimitsOfShape (NDelta.{u} 1) (fibreMap F hF (NFin.pt 1))) (n : ℕ) :
    PreservesColimitsOfShape (NDelta.{u} 1) (fibreMap F hF (NFin.pt n)) := by
  intro c x hc
  have := hr.isCoCartesianFibration.1
  have := hp.isCoCartesianFibration.1
  have : ∀ s, Quasicategory (fibre r s : SSet.{u}) := quasicategory_fibre r
  have : ∀ s, Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p
  have hK := isCofinal_id (NDelta.{u} 1)
  obtain ⟨G', hG', hGe'⟩ := hr.segal n
  obtain ⟨h, y, h₀, hh⟩ := hasColimitsOfShape_fibre_of_isCompatible hK hrK (NFin.pt n)
    (ι₀ ≫ c ≫ fibreMap F hF (NFin.pt n))
  refine (IsColimitCocone.iff_forall_comp (fun e he => isInvertibleEdge_of_segal hGe' e he) hh
    (fun i => preservesColimitsOfShape_associatedFunctor_of_isCompatible hK hrK (NFin.rho n i)
      (hG' i) h y hh) h₀.symm (ι₁_comp_comp_eq_const _ hc.1)).2 fun i => ?_
  obtain ⟨G, hG⟩ := hp.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.rho n i)
  have h' : AreNaturallyEquivalent (fibreMap F hF (NFin.pt n) ≫ G' i)
      (G ≫ fibreMap F hF (NFin.pt 1)) :=
    areNaturallyEquivalent_fibreMap_of_edge hr.isCoCartesianFibration hF (hi n i) hG (hG' i)
  have hGc : IsColimitCocone (c ≫ G) (G.app _ x) :=
    preservesColimitsOfShape_associatedFunctor_of_isCompatible hK hpK _ hG c x hc
  have := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h' hc.1).2
    ((Category.assoc c G _) ▸ h₁ _ _ hGc)
  rwa [← Category.assoc] at this

end RefinedNotions
