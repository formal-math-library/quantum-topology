import Canon.Lemmas.LanglandsTheory.ModuleLabels.Restriction

/-!
# Restriction of spectral points to families of points of the curve

A spectral point over a tuple is a map to a prestack from the points of the curve that count at the
tuple.  When a family of points of the curve counts there, the map restricts to this family.  We
take the restriction strictly natural in the spectral points and their tuples, for any family of
points over the same algebras; so it also restricts paths of spectral points along which the
operation changes, as long as the family counts at all of them.

## Main definitions and results

* `SatakeTheory.SeesPoints`: the points of a family count at a family of tuples.
* `SatakeTheory.restrictToGraphs`: the restriction, natural by `SatakeTheory.restrictToGraphs_natural`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction
  LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (Triples supportPoints tupleAlgebras tupleChains
  tupleChains_algebras triples_hom_ext tupleArrow_ext exists_tupleArrow tripleEnd_hom
  pairPointFunctor)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K M : SSet.{u + 1}}
  {T : Over (animatedAlgebras k)} {N : Over T.left}

/-- The points of a family `τ` of subsets of the curve count at a family `σ` of tuples over the same
algebras: all points of the curve that lie over `τ`, also after a change of the algebra. -/
structure SeesPoints (i : (Over.map T.hom).obj N ⟶ (schemeDeRham X).obj)
    (σ : K ⟶ (heckeTuples X).left) (τ : K ⟶ T.left) : Prop where
  /-- The algebras agree. -/
  algebras : τ ≫ T.hom = σ ≫ heckeTuples.toAlgebras X
  /-- The points count. -/
  counts (r : arrowTriples τ N.hom ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (heckeTuples X).left)
    (h₀ : r ≫ source _ = triplePoint τ N.hom ≫ σ)
    (h : toHomotopy r ≫ (heckeTuples X).hom = lift (startOperations σ (triplePoint τ N.hom))
        (toHomotopy (tripleArrow τ N.hom) ≫ T.hom)) (m : (arrowTriples τ N.hom) _⦋0⦌) :
    ∃ e : (heckePairFunctor X).Elements, heckeSupportProperty X e ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e =
        nerveEquiv (((r ≫ target _) ≫ tupleChains X).app _ m) ∧
      (pairPointFunctor X).obj e =
        nerveEquiv ((tripleEnd τ N.hom ≫ i.left ≫ curvePoints X).app _ m)

variable {i : (Over.map T.hom).obj N ⟶ (schemeDeRham X).obj} {σ : K ⟶ (heckeTuples X).left}
  {τ : K ⟶ T.left}

/-- The arrows of tuples along the arrows of a family over the same algebras, of constant
operation. -/
theorem exists_graphArrow (N : Over T.left) (h : τ ≫ T.hom = σ ≫ heckeTuples.toAlgebras X) :
    ∃ r : arrowTriples τ N.hom ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (heckeTuples X).left,
      r ≫ source _ = triplePoint τ N.hom ≫ σ ∧
      toHomotopy r ≫ (heckeTuples X).hom = lift (startOperations σ (triplePoint τ N.hom))
        (toHomotopy (tripleArrow τ N.hom) ≫ T.hom) := by
  refine exists_tupleArrow _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, Category.assoc ι₀, lift_fst, ι₀_fst_assoc, Category.assoc]
  · rw [Category.assoc, Category.assoc ι₀, lift_snd, ← Category.assoc ι₀, ← comp_source,
      ← triplePoint_comp, Category.assoc]
    exact (congrArg (triplePoint τ N.hom ≫ ·) h.symm).trans (Category.assoc _ _ _).symm

/-- The points of the curve of the triples lie over the algebras at the ends of their arrows. -/
theorem triplePoints_π (i : (Over.map T.hom).obj N ⟶ (schemeDeRham X).obj)
    {r : arrowTriples τ N.hom ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (heckeTuples X).left}
    (hr : toHomotopy r ≫ (heckeTuples X).hom = lift (startOperations σ (triplePoint τ N.hom))
      (toHomotopy (tripleArrow τ N.hom) ≫ T.hom)) :
    (tripleEnd τ N.hom ≫ i.left ≫ curvePoints X) ≫ nerveMap (CategoryOfElements.π _) =
      (r ≫ target _) ≫ tupleChains X ≫ tupleAlgebras X := by
  rw [Category.assoc, Category.assoc, curvePoints_π, comp_target, Category.assoc,
    tupleChains_algebras, reassoc_of% hr, lift_snd_assoc, Category.assoc]
  refine (congrArg (fun t => tripleEnd τ N.hom ≫ t) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ animatedAlgebras.reducedPiZero k) (Over.w i)).trans
      (Category.assoc _ _ _)))).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom ≫ _)
    ((tripleArrow_comp τ N.hom).symm.trans (comp_target _)))).trans (Category.assoc _ _ _)

namespace SeesPoints

/-- The condition restricts to families of points of the family. -/
theorem comp (h : SeesPoints i σ τ) (c : M ⟶ K) : SeesPoints i (c ≫ σ) (c ≫ τ) where
  algebras := by
    rw [Category.assoc, h.algebras, Category.assoc]
  counts r h₀ hr m := by
    obtain ⟨s, hs₀, hs⟩ := exists_graphArrow N h.algebras
    let a := arrowTriplesMap (q := τ) c rfl N.hom
    have hp : a ≫ triplePoint τ N.hom = triplePoint _ _ ≫ c := arrowTriplesMap_point _ _ _
    have ha : a ≫ tripleArrow τ N.hom = tripleArrow _ _ := arrowTriplesMap_arrow _ _ _
    have e : r = a ≫ s := by
      refine tupleArrow_ext (h₀.trans (Eq.trans ?_
        ((Category.assoc a s _).trans (congrArg (a ≫ ·) hs₀)).symm)) (hr.trans (Eq.trans ?_
          ((congrArg (· ≫ (heckeTuples X).hom) (toHomotopy_comp a s)).trans
            ((Category.assoc _ _ _).trans (congrArg (a ▷ Δ[1] ≫ ·) hs))).symm))
      · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) hp.symm)).trans
          (Category.assoc _ _ _)
      · refine Eq.trans (congrArg₂ lift ?_ ?_) (comp_lift _ _ _).symm
        · refine Eq.trans (congrArg (fst _ _ ≫ ·) ?_) (whiskerRight_fst_assoc _ _ _).symm
          refine ((congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) ?_).trans (Category.assoc _ _ _))
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) hp.symm)).trans
            (Category.assoc _ _ _)
        · exact (congrArg (· ≫ T.hom) ((congrArg toHomotopy ha.symm).trans
            (toHomotopy_comp _ _))).trans (Category.assoc _ _ _)
    subst e
    obtain ⟨e, he, he₁, he₂⟩ := h.counts s hs₀ hs (a.app _ m)
    refine ⟨e, he, he₁, he₂.trans ?_⟩
    exact congrArg (fun f => nerveEquiv ((f ≫ i.left ≫ curvePoints X).app _ m))
      (arrowTriplesMap_end (q := τ) c rfl N.hom)

/-- The triples of the points of the family as triples of constant operation. -/
theorem exists_triples (h : SeesPoints i σ τ) :
    ∃ P : arrowTriples τ N.hom ⟶ Triples σ, P ≫ triplePoint σ _ = triplePoint _ _ ∧
      toHomotopy (P ≫ tripleArrow σ _) ≫ (heckeTuples X).hom =
        lift (startOperations σ (triplePoint _ _)) (toHomotopy (tripleArrow _ _) ≫ T.hom) ∧
      P ≫ tripleEnd σ _ ≫ supportPoints X = tripleEnd _ _ ≫ i.left ≫ curvePoints X := by
  obtain ⟨r, hr₀, hr⟩ := exists_graphArrow N h.algebras
  obtain ⟨P, hP₁, hP₂, hP₃⟩ := LanglandsTheory.SpectralFibration.exists_triples σ
    (triplePoint τ N.hom) r hr₀.symm (tripleEnd τ N.hom ≫ i.left ≫ curvePoints X)
    (triplePoints_π i hr) (h.counts r hr₀ hr)
  exact ⟨P, hP₁, by rw [hP₂]; exact hr, hP₃⟩

variable (h : SeesPoints i σ τ)

/-- The triples of the points of the family as triples of constant operation. -/
def triples : arrowTriples τ N.hom ⟶ Triples σ :=
  h.exists_triples.choose

/-- They keep the points. -/
theorem triples_point : h.triples ≫ triplePoint σ _ = triplePoint _ _ :=
  h.exists_triples.choose_spec.1

/-- Their operations are constant, and their arrows of algebras are the given ones. -/
theorem triples_arrow :
    toHomotopy (h.triples ≫ tripleArrow σ _) ≫ (heckeTuples X).hom =
      lift (startOperations σ (triplePoint _ _)) (toHomotopy (tripleArrow _ _) ≫ T.hom) :=
  h.exists_triples.choose_spec.2.1

/-- Their ends are the points of the curve. -/
theorem triples_end :
    h.triples ≫ tripleEnd σ _ ≫ supportPoints X = tripleEnd _ _ ≫ i.left ≫ curvePoints X :=
  h.exists_triples.choose_spec.2.2

/-- A map into triples of constant operation is determined by its points, arrows of algebras and
points of the curve. -/
theorem eq_comp_triples {a : M ⟶ Triples σ} (b : M ⟶ arrowTriples τ N.hom)
    (h₁ : a ≫ triplePoint σ _ = b ≫ triplePoint _ _)
    (h₂ : toHomotopy (a ≫ tripleArrow σ _) ≫ (heckeTuples X).hom =
      lift (startOperations σ (b ≫ triplePoint _ _))
        (toHomotopy (b ≫ tripleArrow _ _) ≫ T.hom))
    (h₃ : a ≫ tripleEnd σ _ ≫ supportPoints X = b ≫ tripleEnd _ _ ≫ i.left ≫ curvePoints X) :
    a = b ≫ h.triples := by
  have hp : (b ≫ h.triples) ≫ triplePoint σ _ = b ≫ triplePoint _ _ :=
    (Category.assoc _ _ _).trans (congrArg (b ≫ ·) h.triples_point)
  refine triples_hom_ext (h₁.trans hp.symm) (tupleArrow_ext ?_ (h₂.trans ?_))
    (h₃.trans ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) h.triples_end)).symm)
  · exact ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (triplePoint_comp σ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (h₁.trans hp.symm)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (triplePoint_comp σ _)).trans
          (Category.assoc _ _ _).symm))))))
  · refine Eq.trans ?_ ((congrArg (· ≫ (heckeTuples X).hom) ((congrArg toHomotopy
      (Category.assoc _ _ _)).trans (toHomotopy_comp _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (b ▷ Δ[1] ≫ ·) h.triples_arrow).trans (comp_lift _ _ _)))).symm
    refine congrArg₂ lift ?_ ?_
    · refine Eq.trans (congrArg (fst _ _ ≫ ·) ?_) (whiskerRight_fst_assoc _ _ _).symm
      exact (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) (Category.assoc _ _ _)).trans
        (Category.assoc _ _ _)
    · exact (congrArg (· ≫ T.hom) (toHomotopy_comp _ _)).trans (Category.assoc _ _ _)

/-- The triples of constant operation are natural in the family. -/
theorem triples_natural (c : M ⟶ K) :
    (h.comp c).triples ≫ arrowTriplesMap c rfl (heckeSupport X).hom =
      arrowTriplesMap (q := τ) c rfl N.hom ≫ h.triples := by
  refine h.eq_comp_triples _ ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowTriplesMap_point _ _ _)).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (h.comp c).triples_point)).trans
      (arrowTriplesMap_point _ _ _).symm
  · refine (congrArg (fun t => toHomotopy t ≫ (heckeTuples X).hom) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (arrowTriplesMap_arrow _ _ _)))).trans ((h.comp c).triples_arrow.trans ?_)
    refine congrArg₂ lift (congrArg (fst _ _ ≫ ·) (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) ?_))
      (congrArg (fun t => toHomotopy t ≫ T.hom) (arrowTriplesMap_arrow _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) (arrowTriplesMap_point _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ supportPoints X) (arrowTriplesMap_end _ _ _)))).trans ?_)
    exact (h.comp c).triples_end.trans ((congrArg (· ≫ i.left ≫ curvePoints X)
      (arrowTriplesMap_end _ _ _).symm).trans (Category.assoc _ _ _))

/-- The ends of these triples lie over the algebras of the points. -/
theorem triples_end_algebras :
    h.triples ≫ tripleEnd σ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X =
      tripleEnd τ N.hom ≫ N.hom ≫ T.hom := by
  have e : toHomotopy (h.triples ≫ tripleArrow σ _) ≫ heckeTuples.toAlgebras X =
      toHomotopy (tripleArrow τ N.hom) ≫ T.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) h.triples_arrow).trans (lift_snd _ _))
  rw [← Category.assoc (tripleEnd σ _), tripleEnd_hom, Category.assoc, ← ι₁_comp_assoc,
    ← Category.assoc (_ ▷ _), ← toHomotopy_comp, e]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) ((comp_target _).symm.trans
    (tripleArrow_comp τ N.hom))).trans (Category.assoc _ _ _))

end SeesPoints

variable {W : Prestack k}

/-- **The restriction of a spectral point to a family of points of the curve**, when these points
count at the tuples of the spectral point. -/
def restrictToGraphs (h : SeesPoints i σ τ) (f : Over.mk σ ⟶ localSystemPoints X W) :
    Over.mk τ ⟶ mappingFibration N ((Over.pullback T.hom).obj W.obj) :=
  mappingFibration.ofAdjunct (Over.homMk
    (pullback.lift (h.triples ≫ mappingFibration.adjunctMap f ≫ pullback.fst _ _)
      (tripleEnd τ N.hom ≫ N.hom) (by
        exact (Category.assoc _ _ _).trans ((congrArg (h.triples ≫ ·) (adjunctMap_fst_proj f)).trans
          (h.triples_end_algebras.trans (Category.assoc _ _ _).symm))))
    (pullback.lift_snd _ _ _))

/-- Its map out of the triples is the restricted one. -/
theorem adjunctMap_restrictToGraphs (h : SeesPoints i σ τ)
    (f : Over.mk σ ⟶ localSystemPoints X W) :
    mappingFibration.adjunctMap (restrictToGraphs h f) ≫ pullback.fst _ _ =
      h.triples ≫ mappingFibration.adjunctMap f ≫ pullback.fst _ _ :=
  (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_ofAdjunct _)).trans
    (pullback.lift_fst _ _ _)

/-- Maps to the mapping object agree if their maps to the target do. -/
theorem hom_ext_adjunctMap_fst
    {a b : Over.mk τ ⟶ mappingFibration N ((Over.pullback T.hom).obj W.obj)}
    (h : mappingFibration.adjunctMap a ≫ pullback.fst _ _ =
      mappingFibration.adjunctMap b ≫ pullback.fst _ _) : a = b :=
  mappingFibration.hom_ext_adjunctMap (pullback.hom_ext h
    ((mappingFibration.adjunctMap_hom a).trans (mappingFibration.adjunctMap_hom b).symm))

/-- Restriction is strictly natural in the family of tuples. -/
theorem restrictToGraphs_natural (h : SeesPoints i σ τ) (c : M ⟶ K)
    (f : Over.mk σ ⟶ localSystemPoints X W) :
    restrictToGraphs (h.comp c) ((Over.homMk c rfl : Over.mk (c ≫ σ) ⟶ Over.mk σ) ≫ f) =
      (Over.homMk c rfl : Over.mk (c ≫ τ) ⟶ Over.mk τ) ≫ restrictToGraphs h f := by
  refine hom_ext_adjunctMap_fst ((adjunctMap_restrictToGraphs _ _).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ pullback.fst _ _)
    (mappingFibration.adjunctMap_comp _ _)).trans (Category.assoc _ _ _)).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (adjunctMap_restrictToGraphs h f)).symm
  refine (congrArg (fun g => (h.comp c).triples ≫ g ≫ pullback.fst _ _)
    (mappingFibration.adjunctMap_comp (Over.homMk c rfl : Over.mk (c ≫ σ) ⟶ Over.mk σ) f)).trans ?_
  refine (congrArg ((h.comp c).triples ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ mappingFibration.adjunctMap f ≫
    pullback.fst _ _) (h.triples_natural c))).trans (Category.assoc _ _ _)

end SatakeTheory

end
