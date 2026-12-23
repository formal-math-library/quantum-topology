import Canon.Lemmas.LanglandsTheory.RepresentationObject.FieldValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.BasePoint

/-!
# Points of the de Rham prestack of a scheme over a field

The points over the ground field are the rational points of the scheme.

## Main results

* `SatakeTheory.CoarseFunctor.exists_toPoint_comp_eq`: the rational point.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack Opposite Simplicial
  InfinityCat SSet
open LanglandsStatement (testScheme)
open LanglandsTheory.FieldValues (deRhamVertex exists_deRhamVertex_eq reducedRing δ_zero_eq)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Points of the de Rham prestack** of a scheme over the ground field are rational points. -/
theorem exists_toPoint_comp_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (z : point k ⟶ (schemeDeRham k).obj X) :
    ∃ x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      toPoint _ ≫ z = (schemeDeRham k).map x₀ := by
  let B := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  obtain ⟨y, hy⟩ := exists_deRhamVertex_eq ((Hom.points z).app _ B)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj z) (op ⦋0⦌)) B)
  obtain ⟨e⟩ := Tori.nonempty_reducedPiZero_ground_iso k
  have : IsIso (testScheme (reducedRing B)).hom := by
    let f := ((algSpec (CommRingCat.of k)).mapIso e.op).inv
    have h : IsIso (testScheme (CommAlgCat.of k k)).hom :=
      inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
    exact (Over.w f) ▸ IsIso.comp_isIso' (inferInstanceAs (IsIso ((Over.forget _).map f))) h
  let t : testScheme (reducedRing B) ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    Over.isoMk (asIso (testScheme (reducedRing B)).hom) (Category.comp_id _)
  refine ⟨t.inv ≫ y, ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isDiscreteLeftFibration_functorDeRham _).hom_ext
      ((Hom.points_proj _).trans (Hom.points_proj _).symm) fun v => ?_))⟩
  obtain ⟨A, hA⟩ : ∃ A, (LanglandsStatement.schemeDeRham _).proj.app (op ⦋0⦌) v = A := ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := exists_deRhamVertex_eq v hA
  obtain ⟨E⟩ := (isStronglyInitial_ofAlgebraFunctor_ground k).nonempty_edge A
  have h := δ_zero_eq E ((Hom.points z).app (op ⦋1⦌) E.edge)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj z) (op ⦋1⦌)) E.edge) y
    ((SSet.δ_naturality_apply (Hom.points z) 1 E.edge).symm.trans
      ((congrArg ((Hom.points z).app (op ⦋0⦌)) E.src_eq).trans hy))
  have h' := (congrArg ((Hom.points z).app (op ⦋0⦌)) E.tgt_eq).symm.trans
    ((SSet.δ_naturality_apply (Hom.points z) 0 E.edge).trans h)
  exact h'.trans (congrArg (deRhamVertex A) ((congrArg (· ≫ y) ((Iso.eq_comp_inv t).2
    (Over.mkIdTerminal.hom_ext _ _))).trans (Category.assoc _ _ _)))

end SatakeTheory.CoarseFunctor

end
