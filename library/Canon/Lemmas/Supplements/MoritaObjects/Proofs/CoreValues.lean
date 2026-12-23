import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.AlgebraFamilies
import Canon.Lemmas.InfinityCat.SpacesTimes.Proofs.CartesianStructure
import Canon.Lemmas.Supplements.MoritaObjects.EquivalentFamilies
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.AlgebraObjects
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.GoodTensorProducts

/-!
# Algebras in pointed spaces are monoid diagrams

For `n ≥ 1` the algebras with `n` compatible multiplications in pointed spaces are those in spaces,
as the unit of an algebra is a pointing.  For the product of spaces they are the monoid diagrams, so
that the space of objects of the Morita category of pointed spaces is that of the monoid diagrams.

## Main results

* `InfinityCat.IsPointedObjects.exists_isEquivalence_algebraSections`: algebras in pointed objects.
* `Supplements.MoritaPair.exists_core_values`: the space of algebras in pointed spaces.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat

noncomputable section

namespace InfinityCat

variable {n : ℕ} {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- **Iterated algebras of pointed objects are iterated algebras.** -/
theorem IsPointedObjects.exists_isEquivalence_algebraSections (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) (hn : 1 ≤ n) :
    ∃ f : (algebraSections ⟨V', q', h.1⟩ n : SSet.{u}) ⟶ (algebraSections ⟨V, q, hq⟩ n : SSet.{u}),
      f ≫ (algebraSections _ n).ι = (algebraSections _ n).ι ≫ (ihom _).map U ∧ IsEquivalence f := by
  let A : Set (NDelta.{u} n ⟶ V) :=
    {A | ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A.app _ e)}
  have hA : algebraSections ⟨V', q', h.1⟩ n = mapsOver (NDelta.cut n) q' {a | a ≫ U ∈ A} := by
    change mapsOver (NDelta.cut n) q'
      {A | ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q' (A.app _ e)} = _
    refine congrArg (mapsOver (NDelta.cut n) q') (Set.ext fun a =>
      ⟨fun ha e he => h.2.1.2 _ (ha e he), fun ha e he => ?_⟩)
    exact (congrArg (fun φ => IsCoCartesianEdge φ (a.app _ e)) h.2.1.1).mp
      ((h.2.2.2.1 (a.app _ e)).comp_of_app (q := q) (ha e he))
  rw [hA]
  refine ⟨_, (mapsOverMap_ι (A' := A) ..).trans ?_, h.isEquivalence_mapsOverMap hq
    (o := NDelta.pt fun _ => ⦋0⦌)
    (fun m σ hσ => nerve_boundary_extension_of_isInitial (deltaNInitial n) m σ hσ)
    (cut_app_pt_zero hn) A⟩
  rw [ihomMap, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]

end InfinityCat

namespace Supplements

/-- **Algebras in pointed spaces are the monoid diagrams**, with their equivalences. -/
theorem MoritaPair.exists_core_values {n : ℕ} (hn : 1 ≤ n) (P : MoritaPair n) :
    ∃ c : P.pointedCells.core ⟶
        (core ((ihom (NDelta.{1} n)).obj (SimplicialNerve Kan.{0})) : SSet.{1}),
      c ▷ _ ≫ coreFamily = P.values ∧ IsComponentEquivalence c ∧
      ∀ v, SSet.π₀.mk v ∈ Set.range (SSet.mapπ₀ c) ↔
        IsMonoidDiagram ((homVertexEquiv _ _).symm v.1) := by
  have h := SpacesTimes.isPointedObjects_memberProduct.{0}
  have hS := SpacesTimes.isSymmetricMonoidal_proj.{0}
  obtain ⟨f, hf, hf'⟩ := h.exists_isEquivalence_algebraSections hS hn
  obtain ⟨⟨V, a, j, haj, ha, hj⟩, hc⟩ := isComponentEquivalence_algebraSections
    (C := ⟨_, _, hS⟩) n SpacesTimes.isCartesianStructure_memberProduct
  rw [← haj] at hc
  obtain ⟨g, hg, hgv⟩ : ∃ g : P.pointedCells.core ⟶
      (core (algebraSections ⟨_, _, hS⟩ n : SSet.{1}) : SSet.{1}),
      IsWeakEquivalence g ∧ (g ≫ a ≫ j) ≫ (core _).ι = (P.pointedι.app (1 : ℕ)).app _ ≫
        algValue (PointedTimes.forget ≫ SpacesTimes.memberProduct) n _ := by
    obtain ⟨w, hw, hwv⟩ := exists_isWeakEquivalence_core_algebraSections h.1
      (fun _ _ => PointedTimes.hasGoodRelativeTensorProducts) P.isEmbedding_pointedι
      (K := (appendZeroFunctor n 1).obj (zeroIndex n)) (funext (Fin.lastCases
        (appendZeroFunctor_obj_last n _) (appendZeroFunctor_obj_castSucc n _)))
    refine ⟨w ≫ coreMap f, hw.comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_coreMap_of_isEquivalence hf')), Eq.trans ?_ (hwv _).symm⟩
    have e : (coreMap f ≫ a ≫ j) ≫ (core _).ι = (core _).ι ≫
        (algebraSections ⟨_, _, h.1⟩ n).ι ≫
          (ihom _).map (PointedTimes.forget ≫ SpacesTimes.memberProduct) := by
      rw [haj, ← coreMap_comp, coreMap_ι, reassoc_of% hf, (ihom _).map_comp]
    exact congrArg (w ≫ ·) e
  refine ⟨g ≫ a ≫ j, ?_, ⟨V, g ≫ a, j, Category.assoc _ _ _, hg.comp ha, hj⟩, fun v => ?_⟩
  · rw [whiskerRight_comp_coreFamily, hgv]
    rfl
  · rw [← hc v, ← hg.bijective_mapπ₀.2.range_comp (SSet.mapπ₀ (a ≫ j))]
    exact Iff.of_eq (congrArg (fun F => _ ∈ Set.range F)
      (funext fun x => SSet.mapπ₀_comp_apply g (a ≫ j) x))

end Supplements

end
