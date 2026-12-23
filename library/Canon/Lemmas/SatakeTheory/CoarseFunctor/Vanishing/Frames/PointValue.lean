import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.SubsetFamily

/-!
# Values at a point of the subset

A map to `W` from the de Rham stack of the neighbourhood of a finite subset of a curve has a value
at each point of the subset, and restriction to smaller subsets with this point keeps the value.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.markValue`: the value at a marked point, for families of subsets.
* `SatakeTheory.CoarseFunctor.map_markValue`: restriction keeps it.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat InfinityCat.mappingFibration
  DerivedGeometry LanglandsSpectral FurtherNotions SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

section Values

variable {K : SSet.{u + 1}} {τ τ' : K ⟶ (Prestack.ranSpace X).points}

/-- A point in the graphs of a family of finite subsets, with constant arrows. -/
def markTriple (e : K ⟶ (ranIncidence X).left) (h : e ≫ (ranIncidence X).hom = τ) :
    K ⟶ arrowTriples τ (ranIncidence X).hom :=
  triplesLift τ _ (𝟙 K) (τ ≫ constArrow _) e
    (by rw [Category.assoc, constArrow_source, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, constArrow_target, Category.comp_id, h])

theorem markTriple_point (e : K ⟶ (ranIncidence X).left) (h : e ≫ (ranIncidence X).hom = τ) :
    markTriple e h ≫ triplePoint τ _ = 𝟙 K :=
  triplesLift_point _ _ _ _ _ _ _

theorem markTriple_arrow (e : K ⟶ (ranIncidence X).left) (h : e ≫ (ranIncidence X).hom = τ) :
    markTriple e h ≫ tripleArrow τ _ = τ ≫ constArrow _ :=
  triplesLift_arrow _ _ _ _ _ _ _

theorem markTriple_end (e : K ⟶ (ranIncidence X).left) (h : e ≫ (ranIncidence X).hom = τ) :
    markTriple e h ≫ tripleEnd τ _ = e :=
  triplesLift_end _ _ _ _ _ _ _

/-- **Restrictions have the same values.** -/
theorem markTriple_graphValues {f f' : K ⟶ (ranSpread X W).points} (h : IsRestriction f f')
    (hf : f ≫ Prestack.Hom.points (ranSpreadProj X W) = τ)
    (hf' : f' ≫ Prestack.Hom.points (ranSpreadProj X W) = τ')
    (hτ : τ ≫ (Prestack.ranSpace X).proj = τ' ≫ (Prestack.ranSpace X).proj)
    {e e' : K ⟶ (ranIncidence X).left} (he : e ≫ (ranIncidence X).hom = τ)
    (he' : e' ≫ (ranIncidence X).hom = τ')
    (hp : e ≫ (ranIncidencePoint X).left = e' ≫ (ranIncidencePoint X).left) :
    markTriple e' he' ≫ graphValues f' hf' = markTriple e he ≫ graphValues f hf := by
  obtain ⟨c, c₁, c₂, c₃, hc⟩ := h.exists_triples hf hf'
  rw [hc, ← Category.assoc]
  refine congrArg (· ≫ graphValues f hf) (ranTriples_hom_ext ?_ ?_ ?_)
  · rw [Category.assoc, c₁, markTriple_point, markTriple_point]
  · rw [Category.assoc, c₂, ← Category.assoc, ← Category.assoc (markTriple e he), markTriple_arrow,
      markTriple_arrow]
    refine toHomotopy_injective ?_
    rw [toHomotopy_comp_ihom_map, toHomotopy_comp_ihom_map, toHomotopy_comp_constArrow,
      toHomotopy_comp_constArrow, Category.assoc, Category.assoc, hτ]
  · rw [Category.assoc, c₃, ← Category.assoc, ← Category.assoc (markTriple e he), markTriple_end,
      markTriple_end, hp]

/-- The value at a point in the graphs is natural in the family. -/
theorem comp_markTriple_graphValues {K' : SSet.{u + 1}} (k : K' ⟶ K)
    {f : K ⟶ (ranSpread X W).points} (hf : f ≫ Prestack.Hom.points (ranSpreadProj X W) = τ)
    {e : K ⟶ (ranIncidence X).left} (he : e ≫ (ranIncidence X).hom = τ) :
    k ≫ markTriple e he ≫ graphValues f hf =
      markTriple (τ := k ≫ τ) (k ≫ e) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) he)) ≫
        graphValues (k ≫ f) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hf)) := by
  let i : Over.mk (k ≫ τ) ⟶ Over.mk τ := Over.homMk k rfl
  have hg : graphValues (k ≫ f) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hf)) =
      arrowTriplesMap k rfl (ranIncidence X).hom ≫ graphValues f hf :=
    (congrArg (· ≫ pullback.fst _ _) (adjunctMap_comp i (Over.homMk f hf : Over.mk τ ⟶
      mappingFibration (ranIncidence X) (targetOverRan X W)))).trans (Category.assoc _ _ _)
  rw [hg, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ graphValues f hf) (triples_ext ?_ ?_ ?_)
  · rw [Category.assoc, Category.assoc, arrowTriplesMap_point, markTriple_point, ← Category.assoc,
      markTriple_point, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, arrowTriplesMap_arrow, markTriple_arrow, markTriple_arrow,
      Category.assoc]
  · rw [Category.assoc, Category.assoc, arrowTriplesMap_end, markTriple_end, markTriple_end]

/-- The values lie over the algebras of the points in graphs. -/
theorem graphValues_proj {f : K ⟶ (ranSpread X W).points}
    (hf : f ≫ Prestack.Hom.points (ranSpreadProj X W) = τ) :
    graphValues f hf ≫ W.proj =
      tripleEnd τ _ ≫ (ranIncidence X).hom ≫ (Prestack.ranSpace X).proj :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Prestack.ranSpace X).proj)
      (adjunctMap_hom _)).trans (Category.assoc _ _ _))))

end Values

variable (A : SubsetFamily X) (q : A.index ⟶ Prestack.algebraPoints X)
  (hq : ∀ R n, q.app R n ∈ (A.subset.app R n).1)

/-- The subset of an index with its marked point. -/
def markedIndex : A.index ⟶ (markedInGraphs X).toFunctor where
  app R := ↾fun n => ⟨(A.subset.app R n, fun _ => q.app R n), fun _ =>
    ⟨⟨q.app R n, hq R n⟩, congrArg (_ ≫ ·) (Category.id_comp _).symm⟩⟩
  naturality R R' f := by
    ext n
    refine Subtype.ext (Prod.ext ?_ (funext fun _ => ?_))
    · exact NatTrans.naturality_apply A.subset f n
    · exact NatTrans.naturality_apply q f n

/-- The marked point of a point of a spread prestack, in the graphs of its subset. -/
def markSection : ((spreads X W).obj A).points ⟶ (ranIncidence X).left :=
  Prestack.Hom.points (spreadOver.toBase X W (familyMap X A.subset) ≫
    (functorDeRham k).map (markedIndex A q hq))

theorem markSection_hom :
    markSection A q hq ≫ (ranIncidence X).hom =
      Prestack.Hom.points (spreadOver.toRan X W (familyMap X A.subset)) ≫
        Prestack.Hom.points (ranSpreadProj X W) :=
  congrArg Prestack.Hom.points ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((functorDeRham k).map_comp (markedIndex A q hq)
      ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst)).symm).trans
        (spreadOver.toRan_proj X W (familyMap X A.subset)).symm))

theorem markSection_point :
    markSection (W := W) A q hq ≫ (ranIncidencePoint X).left =
      Prestack.Hom.points (spreadOver.toBase X W (familyMap X A.subset)) ≫
        Prestack.Hom.points ((functorDeRham k).map q) :=
  let mark : marks (Prestack.algebraPoints X) PUnit.{u + 1} ⟶ Prestack.algebraPoints X :=
    { app _ := ↾fun y => y PUnit.unit }
  congrArg Prestack.Hom.points ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((functorDeRham k).map_comp (markedIndex A q hq)
      ((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd ≫ mark)).symm))

/-- The value in `W` at a marked point. -/
def markValue : (spreads X W).obj A ⟶ W :=
  ObjectProperty.homMk (Over.homMk (markTriple (markSection A q hq) (markSection_hom A q hq) ≫
    graphValues (Prestack.Hom.points (spreadOver.toRan X W _)) rfl) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphValues_proj _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (markTriple_end _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (markSection_hom A q hq)).trans ?_)))
      exact Prestack.Hom.points_proj (spreadOver.toRan X W _ ≫ ranSpreadProj X W)))

/-- **Restriction keeps the value at a marked point.** -/
theorem map_markValue {A B : SubsetFamily X} (f : A ⟶ B) (q : B.index ⟶ Prestack.algebraPoints X)
    (hq : ∀ R n, q.app R n ∈ (B.subset.app R n).1)
    (hq' : ∀ R n, (f.index ≫ q).app R n ∈ (A.subset.app R n).1) :
    (spreads X W).map f ≫ markValue B q hq = markValue A (f.index ≫ q) hq' := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  have h := spreadOver.isRestriction_shrink W f.index f.subset_le (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h
  refine (comp_markTriple_graphValues (Prestack.Hom.points ((spreads X W).map f)) rfl
    (markSection_hom B q hq)).trans (markTriple_graphValues h rfl _ ?_ (markSection_hom A _ hq')
      _ ?_)
  · exact (Prestack.Hom.points_proj (spreadOver.toRan X W _ ≫ ranSpreadProj X W)).trans
      (Prestack.Hom.points_proj ((spreads X W).map f ≫ spreadOver.toRan X W _ ≫
        ranSpreadProj X W)).symm
  · have e : spreadOver.toBase X W (familyMap X A.subset) ≫ (functorDeRham k).map (f.index ≫ q) =
        (spreads X W).map f ≫ spreadOver.toBase X W _ ≫ (functorDeRham k).map q := by
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ (functorDeRham k).map q) (spreadOver.shrink_toBase W _ f.subset_le)).trans
          (Category.assoc _ _ _))).symm
      exact congrArg (_ ≫ ·) ((functorDeRham k).map_comp f.index q)
    exact (markSection_point A _ hq').trans ((congrArg Prestack.Hom.points e).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (markSection_point B q hq))).symm)

end SatakeTheory.CoarseFunctor

end
