import Canon.Lemmas.StatementNotions.ChainPairing.SimplexPairing
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero

/-!
# Connected components of simplicial sets and chains

The homology of a simplicial set in degree zero is generated freely by the connected components.

## Main results

* `SSet.homologyMap_homology₀Iso_hom`: the map on homology in degree zero.
* `SSet.isIso_homologyMap_zero`: it is bijective if the map on connected components is so.
* `SSet.exists_d_eq_simplexChain_sub`: vertices in one component are homologous.
-/

open CategoryTheory Function Limits Simplicial StatementNotions.ChainPairing TypeCat

universe w v u

noncomputable section

namespace SSet

section

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] {S T : SSet.{w}} (φ : S ⟶ T) (M : C)

/-- The map on homology in degree zero is given by the map on connected components. -/
theorem homologyMap_homology₀Iso_hom : SSet.homologyMap φ M 0 ≫ (T.homology₀Iso M).hom =
    (S.homology₀Iso M).hom ≫ (sigmaConst.obj M).map (↾mapπ₀ φ) := by
  rw [← cancel_epi (S.homology₀Iso M).inv, Iso.inv_hom_id_assoc]
  refine Sigma.hom_ext _ _ fun c ↦ ?_
  induction c with | mk x => ?_
  have h : Sigma.ι (fun _ ↦ M) (π₀.mk x) ≫ (sigmaConst.obj M).map (↾mapπ₀ φ) =
    Sigma.ι (fun _ ↦ M) (π₀.mk (φ.app _ x)) := by simp
  rw [h, ← liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom,
    ← liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simp only [ι_chainComplexMap_f]

/-- A map that is bijective on connected components is an isomorphism on homology in degree zero. -/
theorem isIso_homologyMap_zero (h : Bijective (mapπ₀ φ)) : IsIso (SSet.homologyMap φ M 0) := by
  have := (isIso_iff_bijective (↾mapπ₀ φ)).2 h
  have : IsIso (SSet.homologyMap φ M 0 ≫ (T.homology₀Iso M).hom) := by
    rw [homologyMap_homology₀Iso_hom]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (T.homology₀Iso M).hom

end

/-- Two vertices in one connected component are homologous. -/
theorem exists_d_eq_simplexChain_sub (R : Type u) [CommRing R] {S : SSet.{u}} {x y : S _⦋0⦌}
    (h : π₀.mk x = π₀.mk y) :
    ∃ z, (S.chainComplex (ModuleCat.of R R)).d 1 0 z = simplexChain R x - simplexChain R y := by
  let d := ((S.chainComplex (ModuleCat.of R R)).d 1 0).hom
  refine (Submodule.Quotient.eq (LinearMap.range d)).1 (congrArg (π₀.lift
    (fun v ↦ (LinearMap.range d).mkQ (simplexChain R v)) fun x₀ x₁ e ↦ ?_) h)
  refine (Submodule.Quotient.eq _).2 ⟨-simplexChain R e.edge, ?_⟩
  rw [map_neg, d_simplexChain]
  simp [Fin.sum_univ_two, e.src_eq, e.tgt_eq, sub_eq_add_neg]

end SSet

end
