import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointFamilies
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialPoints
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.PointsTotal
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpacesColimit

/-!
# Colimits of animated algebras from families of points

Let `c` be a family of points of a diagram of polynomial algebras in a semifree dg algebra `R` over
a `ℚ`-algebra. Its cocone becomes a colimit of animated algebras as soon as, for every polynomial
algebra `a`, the pairs of a simplex of the diagram and a map from `a` to its first algebra give the
points of `R` at `a`: colimits of presheaves are formed at each object, and there the cocone is that
of a labelling in Kan complexes.

## Main results

* `SatakeTheory.AnimatedEquivalence.isColimitCocone_pointsCocone_comp_toAnimated`
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory CoherentNerve
  DerivedGeometry CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {R : SemifreeObj k} (c : PointsFamily p (cycleAlgebra R.1)) (a : PolynomialAlgebraCat k)

/-- The labelling of the shape of a family of points in spaces, at a polynomial algebra. -/
abbrev valueLabelling :
    PointsLabelling (polynomialInclusion k ⋙ underlying (enrichedPointsAt a))
      ((enrichedPointsAt a).obj R) K :=
  (pointsLabelling c).mapFunctor (enrichedPointsAt a)

/-- The value at `a` of the cocone of a family is the cocone of the labelling there. -/
theorem pointsCocone_comp_evalAt :
    (pointsCocone c ≫ toPresheaves k) ≫ SSet.evalAt _ (opVertex a) =
      (valueLabelling c a).toStrictCocone.cylinder := by
  refine Eq.trans (congrArg (fun f : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ DGAlgebra k =>
    (f ≫ toPresheaves k) ≫ SSet.evalAt _ (opVertex a))
      (PointsLabelling.cylinder_toStrictCocone (pointsLabelling c)))
    (Eq.trans ?_ (PointsLabelling.cylinder_toStrictCocone (valueLabelling c a)).symm)
  ext d x
  refine (toPresheaves_evalAt a d _).trans ?_
  exact (((pointsLabelling c).comap (fst K Δ[1])).nerveMap_mapFunctor_app (snd K Δ[1])
    _ (enrichedPointsAt a)).symm

theorem constantPoints_comp {b b' : PolynomialAlgebraCat k} (f : b ⟶ b') (u : a ⟶ b)
    (d : SimplexCategoryᵒᵖ) : (constantPoints b' a).hom.app d (u ≫ f) =
      ((polynomialInclusion k ⋙ underlying (enrichedPointsAt a)).map f).hom.app d
        ((constantPoints b a).hom.app d u) := by
  have h := congrArg (fun f => InducedCategory.Hom.hom f)
    ((polynomialPointsOut a).naturality f)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h d) u
  refine Eq.trans ?_ h'
  have h₀ : (((coyoneda.obj (op a) ⋙ discreteKanComplex).map f).hom.app d :
    (a ⟶ b) → (a ⟶ b')) u = u ≫ f := rfl
  exact congrArg ((constantPoints b' a).hom.app d) h₀.symm

theorem map_constantPoints (b : PolynomialAlgebraCat k) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (u : a ⟶ b) :
    ((polynomialInclusion k ⋙ underlying (enrichedPointsAt a)).obj b).obj.map θ
      ((constantPoints b a).hom.app d u) = (constantPoints b a).hom.app d' u := by
  have h := NatTrans.naturality_apply (constantPoints b a).hom θ u
  have h₀ : ((discreteKanComplex.obj (a ⟶ b)).obj.map θ : (a ⟶ b) → (a ⟶ b)) u = u := rfl
  exact h.symm.trans (congrArg ((constantPoints b a).hom.app d') h₀)

/-- A simplex with a map to the algebra of its first vertex, as a value of the labelling. -/
def pointsTotalToValues : diagramPointsTotal p a ⟶
    shapeValues (polynomialInclusion k ⋙ underlying (enrichedPointsAt a))
      (labelledShape (valueLabelling c a)) where
  app d := ↾fun z => valueOver (labelledShape (valueLabelling c a)) z.1
    ((constantPoints (diagramSource p z.1) a).hom.app d z.2)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    refine Eq.trans ?_ (map_valueOver (labelledShape (valueLabelling c a)) θ z.1 _
      (PointsLabelling.chain_left (valueLabelling c a) θ z.1)).symm
    refine congrArg (valueOver (G := polynomialInclusion k ⋙ underlying (enrichedPointsAt a))
      (labelledShape (valueLabelling c a)) (K.map θ z.1)) ?_
    refine (constantPoints_comp a (diagramTransition p θ z.1) z.2 d').trans ?_
    exact congrArg (((polynomialInclusion k ⋙ underlying (enrichedPointsAt a)).map
      (diagramTransition p θ z.1)).hom.app d') (map_constantPoints a _ θ z.2).symm

theorem isIso_pointsTotalToValues [Algebra ℚ k] : IsIso (pointsTotalToValues c a) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  have hb : ∀ b : PolynomialAlgebraCat k, Function.Bijective ((constantPoints b a).hom.app d) :=
    fun b => by
      have := isIso_constantPoints b a
      exact (isIso_iff_bijective _).1 inferInstance
  refine ⟨?_, fun z => ?_⟩
  · rintro ⟨x, u⟩ ⟨x', u'⟩ h
    obtain rfl : x = x' := congrArg (fun z : (shapeValues _ _).obj d => z.1.1) h
    refine congrArg (Sigma.mk x) ((hb (diagramSource p x)).1 ?_)
    exact eq_of_heq (Sigma.mk.inj_iff.1
      (congrArg (fun z : (shapeValues _ _).obj d => z.1.2) h)).2
  · obtain ⟨x, g, rfl⟩ := exists_eq_valueOver z
    obtain ⟨u, rfl⟩ := (hb (diagramSource p x)).2 g
    exact ⟨⟨x, u⟩, rfl⟩

theorem pointsTotalToValues_labelledValues :
    pointsTotalToValues c a ≫ labelledValues (valueLabelling c a) = pointsTotal c a := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine AlgHom.ext fun y => Subtype.ext ?_
  refine (congrArg (fun f : (polynomialDGAlgebra k (diagramSource p z.1).arity).1 ⟶
    (tensorForms R.1).obj d => f.hom.toAlgHom ((show a.Ring →ₐ[k] (diagramSource p z.1).Ring from
      z.2) y)) (constants_descForms (CommDGAlgCat.ofZeroCyclesHom (c.point z.1) ≫
        (tensorForms R.1).map (𝟙 d)) ((formsIncl R.1).app d))).trans ?_
  rw [(tensorForms R.1).map_id, Category.comp_id]
  rfl

/-- **A family of points gives a colimit of animated algebras if its pairs give the points of
the algebra.** -/
theorem isColimitCocone_pointsCocone_comp_toAnimated [Algebra ℚ k]
    (h : ∀ a, HigherCat.IsWeakEquivalence (pointsTotal c a)) :
    InfinityCat.IsColimitCocone (pointsCocone c ≫ toAnimated k)
      ((toAnimated k).app (op ⦋0⦌) (CoherentNerve.vertexOf R)) := by
  have : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  refine InfinityCat.isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_
  change InfinityCat.IsColimitCocone (pointsCocone c ≫ toPresheaves k)
    ((toPresheaves k).app (op ⦋0⦌) (CoherentNerve.vertexOf R))
  refine InfinityCat.isColimitCocone_of_evalAt
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun f : SSet.uliftFunctor.{u + 1, u}.obj K ⟶
      DGAlgebra k => f ≫ toPresheaves k) (ι₁_pointsCocone c)).trans (const_comp _ _))) fun v => ?_
  obtain ⟨a, rfl⟩ : ∃ a, opVertex a = v :=
    ⟨(AsSmall.down.obj (nerveEquiv v)).unop, ComposableArrows.ext₀ rfl⟩
  rw [pointsCocone_comp_evalAt, toPresheaves_evalAt_vertexOf]
  refine isColimitCocone_labelling (valueLabelling c a) ?_
  have := isIso_pointsTotalToValues c a
  refine (HigherCat.isWeakEquivalence_of_isIso (pointsTotalToValues c a)).of_comp_left ?_
  rw [pointsTotalToValues_labelledValues]
  exact h a

end SatakeTheory.AnimatedEquivalence
