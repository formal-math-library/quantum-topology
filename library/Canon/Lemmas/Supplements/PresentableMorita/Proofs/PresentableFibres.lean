import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.TensorColimits

/-!
# The objects of a presentable infinity-category have small colimits

## Main result

* `Supplements.PrLModel.hasSmallColimits_op_fibre`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace Supplements

/-- A family of one presentable infinity-category has small colimits. -/
theorem PrLModel.hasSmallColimits_categories (S : PrLModel) {v : S.V _⦋0⦌}
    (hv : S.proj.app _ v = NFin.pt 1) :
    HasSmallColimits.{0} (CatInfty.obj (S.categories.app _ ⟨v⟩)).obj := by
  have h : PrLTensor.proj.app _ (S.toPrL.app _ ⟨v⟩) = NFin.pt 1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app S.comp_proj (op ⦋0⦌)) ⟨v⟩).trans
      ((congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) hv).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨⟨m, C⟩, hC⟩ := CoherentNerve.exists_eq_vertexOf (S.toPrL.app _ ⟨v⟩)
  rw [hC] at h
  have h' : nerveEquiv.symm (FinPtd.of m) = NFin.pt 1 := (ComposableArrows.ext₀ rfl).trans h
  obtain rfl : m = 1 := congrArg FinPtd.card (nerveEquiv.symm.injective h')
  have e : (CatInfty.obj (S.categories.app _ ⟨v⟩)).obj =
      piSSet fun i : Fin 1 => (C i).carrier :=
    congrArg (fun z => (CatInfty.obj ((PrLTensor.inclusion ≫ CatInftyTimes.product).app _ z)).obj)
      hC
  rw [e]
  have (d : SimplexCategoryᵒᵖ) :
      IsIso ((piSSetProj (X := fun i : Fin 1 => (C i).carrier) 0).app d) :=
    (isIso_iff_bijective _).2 ⟨fun x y hxy => funext fun j => by
      obtain rfl := Subsingleton.elim (0 : Fin 1) j
      exact hxy, fun z => ⟨fun j => Subsingleton.elim (0 : Fin 1) j ▸ z, rfl⟩⟩
  have : IsIso (piSSetProj (X := fun i : Fin 1 => (C i).carrier) 0) :=
    NatIso.isIso_of_isIso_app _
  obtain ⟨_, hp⟩ := (C 0).2
  have : Quasicategory (piSSet fun i : Fin 1 => (C i).carrier) :=
    quasicategory_of_iso (asIso (piSSetProj (X := fun i : Fin 1 => (C i).carrier) 0)).symm
  exact (isEquivalence_of_isIso
    (piSSetProj (X := fun i : Fin 1 => (C i).carrier) 0)).hasSmallColimits_iff.2 hp.1

/-- **The objects of a presentable infinity-category have small colimits.** -/
theorem PrLModel.hasSmallColimits_op_fibre {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)
    (S : PrLModel) {v : S.V _⦋0⦌} (hv : S.proj.app _ v = NFin.pt 1) :
    HasSmallColimits.{0} (SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1})) := by
  obtain ⟨ψ, hψ, -⟩ := hT.exists_isEquivalence_fibre S.categories
  have := (hψ v).1
  have := (hψ v).2.1
  exact (hψ v).hasSmallColimits_iff.2 (S.hasSmallColimits_categories hv)

end Supplements

end
