import Canon.Lemmas.InfinityCat.BarExistence.ElementsMap
import Canon.Lemmas.InfinityCat.CatInftyTimes.Raise
import Canon.Lemmas.InfinityCat.FamilyTriangles
import Canon.Lemmas.Supplements.PresentableMorita.Duals.ModulePoints

/-!
# The objects of empty families

A family without members has one object, up to equivalence.

## Main results

* `Supplements.exists_empty_arrows`
* `Supplements.exists_smallPoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace Supplements

section Empty

/-- The product of a family without members has one simplex in each dimension. -/
theorem nonempty_unique_product {v : CatInftyTimes.{u} _⦋0⦌}
    (hv : CatInftyTimes.proj.app _ v = NFin.pt 0) (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((CatInfty.obj (CatInftyTimes.product.app (op ⦋0⦌) v)).obj.obj n)) := by
  have h : CatFamily.card (EnrichedFunctor.obj v ⟨⟨0⟩⟩) = 0 :=
    congrArg (fun x : NFin.{u + 1} _⦋0⦌ => (nerveEquiv x).card) hv
  have : IsEmpty (Fin (CatFamily.card (EnrichedFunctor.obj v ⟨⟨0⟩⟩))) :=
    ⟨fun i => (Fin.cast h i).elim0⟩
  exact ⟨Pi.uniqueOfIsEmpty _⟩

variable {V K : SSet.{u}} [Quasicategory V] {D : SSet.uliftFunctor.{u + 1, u}.obj V ⟶ CatInfty.{u}}
  {v : V _⦋0⦌}

omit [Quasicategory V] in
/-- The maps to an infinity-category with one object are equivalent. -/
theorem areNaturallyEquivalent_of_unique
    (hv : ∀ n, Nonempty (Unique ((CatInfty.obj (D.app _ ⟨v⟩)).obj.obj n)))
    (c c' : K ⟶ (fibre (catElements.proj D) v : SSet.{u})) : AreNaturallyEquivalent c c' := by
  obtain ⟨_, _, g, -, hg⟩ := isEquivalence_fibreInclusion D v
  have h : c ≫ g = c' ≫ g := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    have := (hv n).some
    Subsingleton.elim (α := (CatInfty.obj (D.app _ ⟨v⟩)).obj.obj n) _ _
  let i := elements.fibreInclusion CatObj.forget D v
  have e (c : K ⟶ (fibre (catElements.proj D) v : SSet.{u})) :
      AreNaturallyEquivalent ((c ≫ g) ≫ i) c :=
    (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm (Category.comp_id c)).mp
      (hg.comp_left c)
  exact (e c).symm.trans ((congrArg (fun f => AreNaturallyEquivalent (f ≫ i) c') h).mpr (e c'))

/-- Over a vertex with one object all families of objects are joined by coCartesian arrows. -/
theorem exists_arrows_of_unique
    (hv : ∀ n, Nonempty (Unique ((CatInfty.obj (D.app _ ⟨v⟩)).obj.obj n)))
    {c c' : K ⟶ catElements D} (hc : c ≫ catElements.proj D = SSet.const v)
    (hc' : c' ≫ catElements.proj D = SSet.const v) :
    ∃ Z : K ⊗ Δ[1] ⟶ catElements D, Z ≫ catElements.proj D = SSet.const v ∧ ι₀ ≫ Z = c ∧
      ι₁ ≫ Z = c' ∧ IsCoCartesianArrows (catElements.proj D) Z := by
  have hq := (isCoCartesianFibration_catElementsProj D).1
  have : Quasicategory (catElements D) := quasicategory_of_innerFibration (catElements.proj D)
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_unique hv
    (Subcomplex.lift c (range_le_fibre _ _ _ hc)) (Subcomplex.lift c' (range_le_fibre _ _ _ hc'))
  refine ⟨H ≫ (fibre _ _).ι, ?_, ?_, ?_, fun x => ?_⟩
  · rw [Category.assoc, fibre_ι_comp, comp_const]
  · rw [reassoc_of% h₀, Subcomplex.lift_ι]
  · rw [reassoc_of% h₁, Subcomplex.lift_ι]
  · exact isCoCartesianEdge_of_isInvertibleEdge hq _
      ((isInvertibleEdge_iff_edge _).1 ((hH x).map (fibre (catElements.proj D) v).ι))

end Empty

variable {S : PrLModel}

/-- **A family without members has one object**, up to equivalence. -/
theorem exists_empty_arrows {v : S.V _⦋0⦌} (hv : S.proj.app _ v = NFin.pt 0) {K : SSet.{1}}
    {c c' : K ⟶ S.total} (hc : c ≫ S.totalProj = SSet.const v)
    (hc' : c' ≫ S.totalProj = SSet.const v) :
    ∃ Z : K ⊗ Δ[1] ⟶ S.total, Z ≫ S.totalProj = SSet.const v ∧ ι₀ ≫ Z = c ∧ ι₁ ≫ Z = c' ∧
      IsCoCartesianArrows S.totalProj Z := by
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V := quasicategory_of_innerFibration S.proj
  refine exists_arrows_of_unique (nonempty_unique_product
    (v := (S.toPrL ≫ PrLTensor.inclusion).app _ ⟨v⟩) ?_) hc hc'
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app S.comp_proj _) ⟨v⟩).trans
    (congrArg (fun x => NFin.ofULift.app (op ⦋0⦌) ⟨x⟩) hv)

/-- A family without members has an object. -/
theorem exists_smallPoint (v : CatInftyTimes.{0} _⦋0⦌)
    (hv : CatInftyTimes.proj.app _ v = NFin.pt 0) : ∃ o : smallPoints _⦋0⦌,
      smallPointsProj.app _ o = v := by
  have h := nonempty_unique_product (v := CatInftyTimes.raise.app _ ⟨v⟩)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app CatInftyTimes.raise_comp_proj _) ⟨v⟩).trans
      (congrArg (fun x => NFin.ofULift.app (op ⦋0⦌) ⟨x⟩) hv)) (op ⦋0⦌)
  let o := (elements.fibreInclusion CatObj.forget
    (CatInftyTimes.raise.{0} ≫ CatInftyTimes.product) v).app (op ⦋0⦌) h.some.default
  exact ⟨o.1, (vertex_mem_fibre_iff _ _ _).1 o.2⟩

end Supplements

end
