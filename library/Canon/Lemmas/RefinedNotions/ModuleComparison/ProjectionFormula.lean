import Canon.Lemmas.DerivedGeometry.SimplicialModules.QuasiIsoCartesian
import Canon.Lemmas.RefinedNotions.ModuleComparison.ProjectionPairs
import Canon.Lemmas.RefinedNotions.ModuleComparison.ProjectionSquare
import Canon.Lemmas.RefinedNotions.ModuleComparison.TupleEdges

/-!
# The projection formula in the family of modules

Let `A ⟶ B` be a map of simplicial algebras, `N` a module over `B` and `M` one over `A`.  The tensor
product over `A` of `N` and `M` is that over `B` of `N` and the base change of `M`.

## Main results

* `RefinedNotions.hasProjectionFormula_simplicialModuleFamilyProj`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.SimplicialModuleTuple
open SSet.Truncated (HomotopyCategory)

namespace RefinedNotions

variable {k : Type u} [CommRing k]

/-- A strongly coCartesian map of tuples gives a coCartesian edge. -/
theorem isCoCartesianEdge_tupleEdge {i j : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}}
    (f : i ⟶ j) {Y Z : SimplicialModuleTuple k} (h : Y ⟶ Z)
    [hh : (base k).IsStronglyCocartesian f h] :
    IsCoCartesianEdge (simplicialModuleFamilyProj k) (tupleEdge h).edge :=
  isCoCartesianEdge_unit_app h (RelativeLocalization.isStronglyCocartesian_map_self hh)

/-- **The projection formula for modules over simplicial algebras.** -/
theorem hasProjectionFormula_simplicialModuleFamilyProj (k : Type u) [CommRing k]
    (f : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋1⦌) :
    HasProjectionFormula (simplicialModuleFamilyProj k) f := by
  let S : SSet.{u + 1} := nerve (SimplicialObject (CommAlgCat.{u} k))
  let p := simplicialModuleFamilyProj k
  have hp : IsCoCartesianFamily p := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := quasicategory_tensor_NFin S
  have hp₁ : InnerFibration p := hp.1.1
  have : Quasicategory (simplicialModuleFamily k) := quasicategory_of_innerFibration p
  obtain ⟨A, B, φ, rfl⟩ := ComposableArrows.mk₁_surjective f
  have hσ (C : SimplicialObject (CommAlgCat.{u} k)) :
      (ComposableArrows.mk₁ (𝟙 C) : S _⦋1⦌) = S.σ 0 (nerveEquiv.symm C) :=
    (nerve.σ_zero_nerveEquiv_symm C).symm
  have hτ (n : ℕ) : (ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} n)) : NFin.{u + 1} _⦋1⦌) =
      NFin.{u + 1}.σ 0 (NFin.pt n) := (nerve.σ_zero_nerveEquiv_symm _).symm
  have hlift {i j : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (g : i ⟶ j)
      {Y Z : SimplicialModuleTuple k} (h : Y ⟶ Z) (_ : (base k).IsHomLift g h) :
      p.app _ (tupleEdge h).edge = (ComposableArrows.mk₁ g.1, ComposableArrows.mk₁ g.2) :=
    proj_tupleEdge g h
  refine hasProjectionFormula_of_exists hp (f := nerve.edgeMk φ) fun N' M' hN' hM' => ?_
  obtain ⟨N, u₀, hu₀, hi₀⟩ := exists_tuple_edge N' hN'
  obtain ⟨M, g, hg, hgi⟩ := exists_tuple_edge M' hM'
  have hg' := hg.trans (congrArg ((S ⊗ NFin.{u + 1}).σ 0) (proj_tupleVertex M).symm :)
  -- the pair of tuples
  let W := (tupleOf B 2).obj ![N, pushObj φ M]
  let j₀ : fibreMember W 0 ≅ N := (tupleOfMemberIso B (0 : Fin 2)).app ![N, pushObj φ M]
  let j₁ : fibreMember W 1 ≅ pushObj φ M := (tupleOfMemberIso B (1 : Fin 2)).app ![N, pushObj φ M]
  have hj₀ := j₀.hom.2
  have hj₁ := j₁.inv.2
  have : IsIso j₀.hom.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map j₀.hom))
  have : IsIso j₁.inv.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map j₁.inv))
  have := isStronglyCocartesian_pushLift φ M
  let c₁ : M.1 ⟶ (fibreMember W 1).1 := pushLift φ M ≫ j₁.inv.1
  have hφ : pushBase φ ≫ 𝟙 (singleBase B) = pushBase φ := Category.comp_id _
  have hc₁ : (base k).IsStronglyCocartesian (pushBase φ) c₁ :=
    hφ ▸ (inferInstance : (base k).IsStronglyCocartesian (pushBase φ ≫ 𝟙 (singleBase B)) c₁)
  obtain ⟨W', c₂, hc₂⟩ := exists_fibre_lift W (positionBase B (FinPtd.fold 2))
  obtain ⟨Z, Z', h, a₀, a₁, a₂, h', hh, ha₀, ha₁, ha₂, hh', e₀, e₁, e₂, hq⟩ :=
    exists_projection_square (φ := φ) W M c₁ W' c₂
  have hw₀ := isStronglyCocartesian_fibreMember W 0
  have hw₁ := isStronglyCocartesian_fibreMember W 1
  let w₀ := W.1.projMember (fibrePos W 0)
  let w₁ := W.1.projMember (fibrePos W 1)
  -- the members of the pair
  obtain ⟨v₀, hv₀, -, hcv₀, -⟩ := exists_comp_vertical hp₁ (tupleEdge j₀.hom.1) u₀
    (hu₀.trans (congrArg ((S ⊗ NFin.{u + 1}).σ 0) (proj_tupleVertex N).symm :)) hi₀
  have hpv₀ : p.app _ v₀.edge = (S ⊗ NFin.{u + 1}).σ 0 (nerveEquiv.symm B, NFin.pt 1) :=
    hv₀.trans ((hlift (𝟙 (singleBase B)) j₀.hom.1 hj₀).trans (congrArg₂ Prod.mk (hσ B) (hτ 1)))
  have hiv₀ := (hcv₀ (isCoCartesianEdge_tupleEdge (𝟙 (singleBase B))
    j₀.hom.1)).invStruct_of_degenerate hpv₀
  replace hpv₀ := hpv₀.trans
    (congrArg ((S ⊗ NFin.{u + 1}).σ 0) (proj_tupleVertex (fibreMember W 0)).symm :)
  obtain ⟨e, he₁, hpe, he⟩ := hp.1.2 M' (ComposableArrows.mk₁ φ, NFin.{u + 1}.σ 0 (NFin.pt 1)) (by
    rw [hM']
    exact congrArg₂ Prod.mk (nerve.edgeMk φ).src_eq (δ_comp_σ_succ_apply 0 (NFin.pt 1)))
  obtain ⟨v₁, hv₁, hvi₁, hcv₁⟩ := exists_vertical_comparison hp₁ (c := tupleEdge c₁)
    (c' := Edge.mk e he₁ rfl)
    (isCoCartesianEdge_tupleEdge (i := singleBase A) (j := singleBase B) (pushBase φ) c₁) he
    ((hlift (i := singleBase A) (j := singleBase B) (pushBase φ) c₁ hc₁.toIsHomLift).trans
      (Eq.trans (congrArg₂ Prod.mk rfl (hτ 1)) hpe.symm)) g hg' hgi
  obtain ⟨b₀, hpb₀, hb₀, hcb₀, -⟩ := exists_comp_vertical hp₁ (tupleEdge w₀) v₀ hpv₀ hiv₀
  obtain ⟨b₁, hpb₁, hb₁, hcb₁, -⟩ := exists_comp_vertical hp₁ (tupleEdge w₁) v₁ hv₁ hvi₁
  obtain ⟨r₀, hpr₀, hr₀, -, hcr₀⟩ := exists_comp_vertical hp₁
    (tupleEdge (restrictCounit φ (fibreMember W 0))) v₀ hpv₀ hiv₀
  obtain ⟨l, hpl, hl, hcl, -⟩ := exists_comp_vertical hp₁ (tupleEdge a₁) g hg' hgi
  have hr₁ : (base k).IsHomLift (pushBase φ) (restrictCounit φ (fibreMember W 0)) :=
    isHomLift_restrictCounit φ (fibreMember W 0)
  refine ⟨_, _, _, _, _, _, tupleEdge h, b₀, b₁, tupleEdge c₂, tupleEdge a₀, l, tupleEdge a₂, r₀,
    Edge.mk e he₁ rfl, tupleEdge h', ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨hpe, he⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (hlift (tupleBase φ 2) h hh).trans (congrArg₂ Prod.mk rfl (hτ 2))
  · exact hpb₀.trans ((hlift (positionBase B (FinPtd.rho 2 0)) w₀ hw₀.toIsHomLift).trans
      (congrArg₂ Prod.mk (hσ B) rfl))
  · exact hcb₀ (isCoCartesianEdge_tupleEdge (positionBase B (FinPtd.rho 2 0)) w₀)
  · exact hpb₁.trans ((hlift (positionBase B (FinPtd.rho 2 1)) w₁ hw₁.toIsHomLift).trans
      (congrArg₂ Prod.mk (hσ B) rfl))
  · exact hcb₁ (isCoCartesianEdge_tupleEdge (positionBase B (FinPtd.rho 2 1)) w₁)
  · exact (hlift (positionBase B (FinPtd.fold 2)) c₂ hc₂.toIsHomLift).trans
      (congrArg₂ Prod.mk (hσ B) rfl)
  · exact isCoCartesianEdge_tupleEdge (positionBase B (FinPtd.fold 2)) c₂
  · exact (hlift (positionBase A (FinPtd.rho 2 0)) a₀ ha₀.toIsHomLift).trans
      (congrArg₂ Prod.mk (hσ A) rfl)
  · exact isCoCartesianEdge_tupleEdge (positionBase A (FinPtd.rho 2 0)) a₀
  · exact hpl.trans ((hlift (positionBase A (FinPtd.rho 2 1)) a₁ ha₁.toIsHomLift).trans
      (congrArg₂ Prod.mk (hσ A) rfl))
  · exact hcl (isCoCartesianEdge_tupleEdge (positionBase A (FinPtd.rho 2 1)) a₁)
  · exact (hlift (positionBase A (FinPtd.fold 2)) a₂ ha₂.toIsHomLift).trans
      (congrArg₂ Prod.mk (hσ A) rfl)
  · exact isCoCartesianEdge_tupleEdge (positionBase A (FinPtd.fold 2)) a₂
  · exact hpr₀.trans ((hlift (pushBase φ) _ hr₁).trans (congrArg₂ Prod.mk rfl (hτ 1)))
  · exact hcr₀ (isCartesianEdge_restrictCounit φ (fibreMember W 0))
  · exact (hlift (pushBase φ) h' hh').trans (congrArg₂ Prod.mk rfl (hτ 1))
  · exact isCartesianEdge_of_isTotalQuasiIso (φ := φ) h' hq
  · rw [← hb₀, ← hr₀, ← Category.assoc, ← Category.assoc, homMk_tupleEdge_comp,
      homMk_tupleEdge_comp, e₀]
  · rw [← hb₁, ← Category.assoc, homMk_tupleEdge_comp, ← e₁, ← homMk_tupleEdge_comp,
      Category.assoc, hcv₁, ← Category.assoc, hl]
  · rw [homMk_tupleEdge_comp, homMk_tupleEdge_comp, e₂]

end RefinedNotions
