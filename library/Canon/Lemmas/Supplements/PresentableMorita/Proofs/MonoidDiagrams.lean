import Canon.Lemmas.FurtherTheory.PrLAlgebra.Segal
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.AlgebraFamilies
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.CartesianStructure
import Canon.Lemmas.InfinityCat.CatInftyTimes.Raise
import Canon.Lemmas.InfinityCat.NDeltaUlift
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.Members
import Canon.Lemmas.InfinityCat.TraceFunctor.Unique
import Canon.Lemmas.Supplements.PresentableMorita.Presentable

/-!
# Algebras give monoids of infinity-categories in the next universe

An algebra in presentable infinity-categories, or in small infinity-categories with their products,
gives a monoid diagram of infinity-categories: at every family of simplices its value is the product
of the values at the cells.

## Main results

* `InfinityCat.isMonoidDiagram_comp_of_cells`, `InfinityCat.IsMonoidDiagram.comp_isEquivalence`
* `Supplements.PrLModel.isMonoidDiagram_categories`: for presentable infinity-categories.
* `Supplements.isMonoidDiagram_raise`: for small infinity-categories.
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory Opposite Limits HigherCat

noncomputable section

namespace InfinityCat

section Cells

variable (C : SymmetricMonoidalInfinityCategory.{u}) {n : ℕ} {D : SSet.{u}} {π : C.total ⟶ D}

/-- The values of a map over the cut functor form a monoid diagram if it sends the edges of cells to
coCartesian ones. -/
theorem isMonoidDiagram_comp_of_cells (h : IsCartesianStructure (C.proj ≫ nfinIso.hom) π)
    {A : NDelta.{u} n ⟶ C.total} (hA : A ≫ C.proj = NDelta.cut n)
    (hA' : ∀ I c, IsCoCartesianEdge C.proj (A.app _ (NDelta.cellEdge I c).edge)) :
    IsMonoidDiagram (A ≫ π) := by
  let B : NDelta.{u} n ⟶ pullback C.proj (NDelta.cut n) :=
    pullback.lift A (𝟙 _) (hA.trans (Category.id_comp _).symm)
  have hB : B ≫ pullback.fst _ _ = A := pullback.lift_fst _ _ _
  have hB' : B ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  rw [← hB, Category.assoc]
  refine fun I => sendsCellsToProducts_cut C h n (fun c => (NDelta.cellEdge I c).map B)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hB' _) _)
    (fun _ => ConcreteCategory.congr_hom (NatTrans.congr_app hB' _) _)
    fun c => IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have := hA' I c
  rwa [← hB] at this

/-- An equivalence takes monoid diagrams to monoid diagrams. -/
theorem IsMonoidDiagram.comp_isEquivalence [Quasicategory D] {E : SSet.{u}} {M : NDelta.{u} n ⟶ D}
    (hM : IsMonoidDiagram M) {T : D ⟶ E} (hT : IsEquivalence T) : IsMonoidDiagram (M ≫ T) := by
  obtain ⟨_, hE, G, hTG, hGT⟩ := hT
  have h := hM.of_areNaturallyEquivalent (hTG.comp_left M)
  exact fun I => ComplementaryLemmas.CartesianStructure.isProductCone_of_isEquivalence
    (φ := G) ⟨hE, ‹_›, T, hGT.symm, hTG.symm⟩
    ((ComplementaryLemmas.isProductCone_mapCone_edgeFan_iff
      (fun c => (NDelta.cellEdge I c).map (M ≫ T)) G).2 (h I))

end Cells

section Members

/-- A product with one factor is that factor. -/
theorem isIso_piSSetProj_of_forall_eq {ι : Type} (X : ι → SSet.{u}) (i : ι) (h : ∀ j, i = j) :
    IsIso (piSSetProj (X := X) i) := by
  have (d : SimplexCategoryᵒᵖ) : IsIso ((piSSetProj (X := X) i).app d) :=
    (isIso_iff_bijective _).2 ⟨fun x y hxy => funext fun j => by obtain rfl := h j; exact hxy,
      fun z => ⟨fun j => h j ▸ z, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

open FurtherTheory.PrLAlgebra in
/-- In the Cartesian operad the projection to a member of a family is coCartesian. -/
theorem PrLTensor.isCoCartesianEdge_inclusion_of_rho {n : ℕ} (i : Fin n)
    {e : PrLTensor.{w, u} _⦋1⦌} (he : IsCoCartesianEdge PrLTensor.proj e)
    (hp : PrLTensor.proj.app _ e = (NFin.rho n i).edge) :
    IsCoCartesianEdge CatInftyTimes.proj (PrLTensor.inclusion.app _ e) := by
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) := fun X Y =>
    MeetAlgebra.kanComplex_fullSubcomplex (K := sHom (PresentableFamily.toCatFamily X)
      (PresentableFamily.toCatFamily Y)) _
  have : PrLTensor.{w, u}.Quasicategory := inferInstanceAs
    (SSet.Quasicategory (SimplicialNerve PresentableFamily.subcategory.{w, u}.Obj))
  have : Quasicategory CatInftyTimes.{u} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{u}))
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : PresentableFamily.subcategory.{w, u}.Obj) (f : X ⟶ Y),
      e = (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  obtain ⟨m, C⟩ := X
  obtain rfl : m = n := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 0).card)
    ((proj_homEdge f).symm.trans hp)
  have hmem : PrLTensor.proj.app (op ⦋1⦌) ((CoherentNerve.ofNerve _).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (memberHom C i))) = (NFin.rho.{u + 1} m i).edge :=
    (proj_homEdge _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  refine IsCoCartesianEdge.app_of_same_source
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _)
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _) PrLTensor.inclusion he
    (isCoCartesianEdge_memberHom C i) ((δ_one_homEdge f).trans (δ_one_homEdge _).symm)
    (hmem.trans hp.symm) ?_
  rw [inclusion_homEdge]
  refine CatInftyTimes.isCoCartesianEdge_of_isIso _ fun k => ?_
  refine (congrArg (fun t => IsIso t) (CatFamily.operation_homMk _ _ k)).mpr ?_
  exact isIso_piSSetProj_of_forall_eq _ _ fun l =>
    Subtype.ext ((keep_eq_some_iff i l.1 k).1 l.2).symm

end Members

end InfinityCat

namespace Supplements

open InfinityCat

variable {n : ℕ} {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : InfinityCat.IsEquivalence T)

include hT

/-- Algebras give monoid diagrams in the next universe if projections to members are kept. -/
theorem isMonoidDiagram_of_algebraSections {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    (hq : InfinityCat.IsSymmetricMonoidal q)
    {F : SSet.uliftFunctor.{2, 1}.obj V ⟶ CatInftyTimes.{1}}
    (hF : F ≫ CatInftyTimes.proj = SSet.uliftFunctor.{2, 1}.map q ≫ NFin.ofULift)
    (hc : ∀ {m : ℕ} (i : Fin m) {e : V _⦋1⦌}, IsCoCartesianEdge q e →
      CatInftyTimes.proj.app _ (F.app _ ⟨e⟩) = (NFin.rho m i).edge →
        IsCoCartesianEdge CatInftyTimes.proj (F.app _ ⟨e⟩))
    (x : (algebraSections ⟨V, q, hq⟩ n : SSet.{1}) _⦋0⦌) :
    IsMonoidDiagram ((NDelta.uliftIso n).inv ≫ SSet.uliftFunctor.{2, 1}.map
      ((homVertexEquiv _ _).symm x.1) ≫ F ≫ CatInftyTimes.product ≫ T) := by
  have : Quasicategory CatInfty.{1} := Straightening.quasicategory_catInfty
  obtain ⟨hA, hA'⟩ := sectionsWith_vertex (m := NDelta.cut n) (P := fun A =>
    ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A.app _ e)) x
  let A := (homVertexEquiv _ _).symm x.1
  have hB : ((NDelta.uliftIso n).inv ≫ SSet.uliftFunctor.{2, 1}.map A ≫ F) ≫
      CatInftyTimes.proj = NDelta.cut n := by
    rw [Category.assoc, Category.assoc, hF, ← Functor.map_comp_assoc, hA]
    exact NDelta.uliftIso_inv_comp_cut n
  have key := (isMonoidDiagram_comp_of_cells
    ⟨CatInftyTimes.{1}, CatInftyTimes.proj, inferInstance⟩
      CatInftyTimes.isCartesianStructure_product hB fun I c => ?_).comp_isEquivalence hT
  · simpa only [Category.assoc] using key
  · have e : ((NDelta.uliftIso n).inv ≫ SSet.uliftFunctor.{2, 1}.map A ≫ F).app _
        (NDelta.cellEdge I c).edge = F.app _ ⟨A.app _ (NDelta.cellEdge I c).edge⟩ :=
      congrArg (fun t => F.app _ ((SSet.uliftFunctor.{2, 1}.map A).app _ t))
        (NDelta.uliftIso_inv_app_cellEdge I c)
    have hp := (ConcreteCategory.congr_hom (NatTrans.congr_app hB _) _).trans
      (NDelta.cut_cellEdge_edge I c)
    refine (congrArg (IsCoCartesianEdge CatInftyTimes.proj) e).mpr
      (hc (DeltaN.cellEquiv I c) (hA' _ (NDelta.isInertEdge_cellEdge I c)) ?_)
    exact (congrArg (CatInftyTimes.proj.app _) e).symm.trans hp

/-- **Algebras in presentable infinity-categories** give monoids of infinity-categories. -/
theorem PrLModel.isMonoidDiagram_categories (S : PrLModel)
    (x : (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ n : SSet.{1}) _⦋0⦌) :
    IsMonoidDiagram ((NDelta.uliftIso n).inv ≫
      SSet.uliftFunctor.{2, 1}.map ((homVertexEquiv _ _).symm x.1) ≫ S.categories ≫ T) := by
  obtain ⟨hs, hS⟩ := isSymmetricMonoidal_ulift_of_prLTensor S.isSymmetricMonoidal.1
    S.isEquivalence S.comp_proj
  have key := isMonoidDiagram_of_algebraSections hT S.isSymmetricMonoidal
    (F := S.toPrL ≫ PrLTensor.inclusion) S.comp_proj
    (fun i _ he hp => PrLTensor.isCoCartesianEdge_inclusion_of_rho i
      (hS.isCoCartesianEdge_app hs.isCoCartesianFibration
        ((isCoCartesianEdge_ulift_comp_iff S.proj NFin.uliftIso.{2, 1} _).2 he)) hp) x
  simpa only [PrLModel.categories, Category.assoc] using key

/-- **Algebras in small infinity-categories** give monoids of infinity-categories. -/
theorem isMonoidDiagram_raise
    (x : (algebraSections ⟨CatInftyTimes.{0}, CatInftyTimes.proj, inferInstance⟩ n : SSet.{1})
      _⦋0⦌) :
    IsMonoidDiagram ((NDelta.uliftIso n).inv ≫ SSet.uliftFunctor.{2, 1}.map
      ((homVertexEquiv _ _).symm x.1) ≫ CatInftyTimes.raise ≫ CatInftyTimes.product ≫ T) :=
  isMonoidDiagram_of_algebraSections hT inferInstance CatInftyTimes.raise_comp_proj
    (fun _ _ he _ => CatInftyTimes.isCoCartesianEdge_raise he) x

end Supplements

end
