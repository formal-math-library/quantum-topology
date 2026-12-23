import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.InvertedEdges
import Canon.Lemmas.InfinityCat.PrLTensor.PresheafFunctor
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletion
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletionInvariance
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal

/-!
# The map from small infinity-categories to their presheaves

Presheaves are a symmetric monoidal functor with a natural map from each small infinity-category.
The map from the product of a family of small infinity-categories to the product of their presheaves
is fully faithful, and for a single infinity-category it is a free cocompletion.

## Main results

* `InfinityCat.PresheafFunctor.isFullyFaithful_yonedaMember`
* `InfinityCat.PresheafFunctor.isFreeCocompletion_yonedaMember`
-/

universe w u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- A product of fully faithful functors is fully faithful. -/
theorem isFullyFaithful_piSSetLift {n : ℕ} {A B : Fin n → SSet.{u}} [∀ i, Quasicategory (A i)]
    [∀ i, Quasicategory (B i)] {f : ∀ i, A i ⟶ B i} (hf : ∀ i, IsFullyFaithful (f i)) :
    IsFullyFaithful (piSSetLift fun i => piSSetProj i ≫ f i) := by
  choose g hg hge using fun i => exists_isEquivalence_lift (hf i)
  have hi : IsFullInclusion (piSSetLift fun i => piSSetProj i ≫ (fullSubcomplex (B i)
      {d | ∃ (c : (A i) _⦋0⦌) (e : Edge ((f i).app _ c) d), IsInvertibleEdge e}).ι) := by
    refine ⟨⟨fun {K} a b h => piSSet_hom_ext fun i => ?_⟩, fun {K} k hk => ?_⟩
    · exact (cancel_mono (fullSubcomplex (B i) _).ι).1 (congrArg (· ≫ piSSetProj i) h)
    · refine ⟨piSSetLift fun i => Subcomplex.lift (k ≫ piSSetProj i)
        (range_le_fullSubcomplex _ fun v => ?_), rfl⟩
      obtain ⟨s, hs⟩ := hk v
      exact (congrArg (· ∈ {d | ∃ (c : (A i) _⦋0⦌) (e : Edge ((f i).app _ c) d),
        IsInvertibleEdge e}) (congrFun hs i)).mp ((vertex_mem_fullSubcomplex_iff _).1 (s i).2)
  have he := isEquivalence_piSSetLift_reindex (Equiv.refl _) g hge
  have := he.2.1
  have := isFullyFaithful_comp_of_quasicategory he.isFullyFaithful_mapSpace
    (LanglandsSpectral.isFullyFaithful_of_isFullInclusion hi)
  exact (congrArg IsFullyFaithful (piSSet_hom_ext fun i => congrArg (piSSetProj i ≫ ·) (hg i))).mp
    this

open Supplements

/-- A small infinity-category is a full part of its free cocompletion. -/
theorem _root_.Supplements.IsFreeCocompletion.isFullyFaithful {C X : SSet.{w + 1}}
    [Quasicategory C] [∀ n, Small.{w} (C.obj n)] [Quasicategory X] {j : C ⟶ X}
    (hj : IsFreeCocompletion.{w} j) (hX : HasSmallColimits.{w} X) : IsFullyFaithful j := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{w} C) := inferInstance
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨F, hF, eF⟩ := (isFreeCocompletion_of_isYonedaEmbedding hy).exists_isEquivalence hj
    (isPresentable_presheaves_small C ‹_›).1 hX
  exact (isFullyFaithful_comp_of_quasicategory
    (InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding_small hy)
    hF.isFullyFaithful_mapSpace).of_areNaturallyEquivalent
      (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv eF)

/-- The functor that an edge is, as an arrow. -/
theorem CatInfty.mk_functor_hom {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y) :
    Arrow.mk (CatInfty.functor e).hom = Arrow.mk (CatInfty.mapOf e.edge).hom := by
  obtain ⟨s, rfl, rfl⟩ := e
  exact congrArg Arrow.mk
    (congrArg InducedCategory.Hom.hom ((Category.id_comp _).trans (Category.comp_id _)))

/-- The functor of products under the edge of a morphism of families. -/
theorem CatInftyTimes.mk_mapOf_product {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    Arrow.mk (CatInfty.mapOf (CatInftyTimes.product.app (op ⦋1⦌)
      ((CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))).hom =
      Arrow.mk (CatFamily.productHom f) :=
  congrArg Arrow.mk ((CatInftyTimes.mapOf_product _).trans (congrArg CatFamily.productHom
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)))

namespace PresheafFunctor

variable {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
  {φ : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}} (F : PresheafFunctor q φ)

/-- The map from a small infinity-category, the product of a family, to the product of the
categories of presheaves. -/
def yonedaMember (X : CatInftyTimes.{w} _⦋0⦌) :=
  CatInfty.functor (MapEdge.component (F.yoneda ≫ CatInftyTimes.product) rfl rfl ⟨X⟩)

/-- The map is the product of free cocompletions of the members. -/
theorem exists_yonedaMember (X : CatFamily.{w}) :
    ∃ (Y : Fin X.card → CatObj.{w + 1})
      (j : ∀ i, SSet.uliftFunctor.{w + 1}.obj (X.member i) ⟶ (Y i).carrier),
      Arrow.mk (F.yonedaMember (CoherentNerve.vertexOf X)).hom =
        Arrow.mk (piSSetLift fun i => piSSetProj i ≫ j i) ∧
      ∀ i, IsFreeCocompletion.{w} (j i) ∧ HasSmallColimits.{w} (Y i).carrier := by
  obtain ⟨Y, j, hj, hfree⟩ := F.isFreeCocompletion X
  have hY : (⟨X.card, Y⟩ : CatFamily.{w + 1}) = PresentableFamily.toCatFamily (EnrichedFunctor.obj
      (φ.app (op ⦋0⦌) ⟨F.functor.app _ (CoherentNerve.vertexOf X)⟩) ⟨⟨0⟩⟩ :
        PresentableFamily.subcategory.{w, w + 1}.Obj) :=
    congrArg (fun v : CatInftyTimes.{w + 1} _⦋0⦌ =>
      (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatFamily.{w + 1}))
      ((congrArg (CatInftyTimes.{w + 1}.δ 0) hj.symm).trans
        (MapEdge.component F.yoneda rfl F.ι₁_yoneda (ULift.up (CoherentNerve.vertexOf X))).tgt_eq)
  have hc (Z : CatFamily.{w + 1}) (hZ : Z = PresentableFamily.toCatFamily (EnrichedFunctor.obj
      (φ.app (op ⦋0⦌) ⟨F.functor.app _ (CoherentNerve.vertexOf X)⟩) ⟨⟨0⟩⟩ :
        PresentableFamily.subcategory.{w, w + 1}.Obj)) (i : Fin Z.card) :
      HasSmallColimits.{w} (Z.member i) := by
    subst hZ
    exact (PresentableObj.isPresentable _).1
  exact ⟨Y, j, (CatInfty.mk_functor_hom _).trans ((congrArg (fun s => Arrow.mk
    (CatInfty.mapOf (CatInftyTimes.product.app (op ⦋1⦌) s)).hom) hj).trans
      (CatInftyTimes.mk_mapOf_product _)), fun i => ⟨hfree i, hc _ hY i⟩⟩

/-- The map from a product of small infinity-categories to the product of the categories of
presheaves is fully faithful. -/
theorem isFullyFaithful_yonedaMember (X : CatInftyTimes.{w} _⦋0⦌) :
    IsFullyFaithful (F.yonedaMember X).hom := by
  obtain ⟨X, rfl⟩ := CoherentNerve.exists_eq_vertexOf X
  obtain ⟨y, g, hg, h⟩ := F.exists_yonedaMember X
  refine (congrArg (fun a : Arrow SSet => IsFullyFaithful a.hom) hg).mpr
    (isFullyFaithful_piSSetLift fun i => ?_)
  have (d : SimplexCategoryᵒᵖ) : Small.{w} ((SSet.uliftFunctor.{w + 1}.obj (X.member i)).obj d) :=
    small_ulift _
  exact (h i).1.isFullyFaithful (h i).2

/-- The map from a small infinity-category to its presheaves is a free cocompletion. -/
theorem isFreeCocompletion_yonedaMember (X : CatInftyTimes.{w} _⦋0⦌)
    (hX : CatInftyTimes.proj.app _ X = NFin.pt 1) :
    IsFreeCocompletion.{w} (F.yonedaMember X).hom := by
  obtain ⟨⟨n, x⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf X
  obtain rfl : n = 1 := congrArg (fun v => (nerveEquiv v).card) hX
  obtain ⟨y, g, hg, h⟩ := F.exists_yonedaMember ⟨1, x⟩
  refine (congrArg (fun a : Arrow SSet => IsFreeCocompletion.{w} a.hom) hg).mpr ?_
  have hp (A : Fin 1 → SSet.{w + 1}) : IsIso (piSSetProj (X := A) 0) := by
    refine ⟨piSSetLift fun i => eqToHom (congrArg A (Subsingleton.elim 0 i)),
      piSSet_hom_ext fun i => ?_, rfl⟩
    obtain rfl := Subsingleton.elim 0 i
    rfl
  have h₀ : (piSSetLift fun i => piSSetProj i ≫ g i) =
      piSSetProj 0 ≫ g 0 ≫ inv (piSSetProj (X := fun i => (y i).carrier) 0) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    rfl
  rw [h₀]
  exact (IsFreeCocompletion.comp_left_iff (isEquivalence_of_isIso
    (piSSetProj (X := fun i => SSet.uliftFunctor.{w + 1}.obj (x i).carrier) 0))).2
      ((h 0).1.comp_right (isEquivalence_of_isIso _))

end PresheafFunctor

end InfinityCat
