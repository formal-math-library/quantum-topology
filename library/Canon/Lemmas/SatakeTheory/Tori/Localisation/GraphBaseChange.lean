import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphTriples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PushAdjunct

/-!
# Restriction to families of points of the curve, along maps of families

The restriction of spectral points to families of points of the curve commutes with maps of the
families that have unique lifts, as from tuples to their sets of entries.  The condition that points
count is one on single spectral points.

## Main results

* `SatakeTheory.SeesPoints.pushBase`, `SatakeTheory.restrictToGraphs_pushBase`: maps of families.
* `SatakeTheory.SeesPoints.of_vertices`: single spectral points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction
  LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (tupleChains tupleArrow_ext)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K : SSet.{u + 1}}
  {T T' : Over (animatedAlgebras k)} {N : Over T.left} {N' : Over T'.left}
  {i : (Over.map T.hom).obj N ⟶ (schemeDeRham X).obj}
  {i' : (Over.map T'.hom).obj N' ⟶ (schemeDeRham X).obj}

section PushBase

variable {s : T'.left ⟶ T.left} (hs : IsDiscreteLeftFibration s)
  (g : (Over.pullback s).obj N ⟶ N') (τ : K ⟶ T'.left)

/-- The triples over the old family as triples over the new one. -/
def pushTriples : arrowTriples (τ ≫ s) N.hom ⟶ arrowTriples τ N'.hom :=
  mappingFibration.triplesLift hs g τ (τ ≫ s) rfl

/-- Their points stay. -/
theorem pushTriples_point :
    pushTriples hs g τ ≫ triplePoint τ N'.hom = triplePoint (τ ≫ s) N.hom :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- Their arrows are lifted. -/
theorem pushTriples_arrow :
    (pushTriples hs g τ ≫ tripleArrow τ N'.hom) ≫ (ihom Δ[1]).map s =
      tripleArrow (τ ≫ s) N.hom := by
  refine (congrArg (· ≫ (ihom Δ[1]).map s) ((pullback.lift_fst_assoc _ _ _ _).trans
    (pullback.lift_snd _ _ _))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs.arrowsLift_map).trans ?_)
  exact pullback.lift_snd _ _ _

/-- Their ends are points of the same point of the curve. -/
theorem pushTriples_end (hi : g.left ≫ i'.left = pullback.fst _ _ ≫ i.left) :
    pushTriples hs g τ ≫ tripleEnd τ N'.hom ≫ i'.left = tripleEnd (τ ≫ s) N.hom ≫ i.left := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i'.left) (pullback.lift_snd _ _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans ?_)))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.left) (pullback.lift_fst _ _ _))

/-- The arrows of algebras of the lifted arrows. -/
theorem pushTriples_algebras (hT : s ≫ T.hom = T'.hom) :
    pushTriples hs g τ ▷ Δ[1] ≫ toHomotopy (tripleArrow τ N'.hom) ≫ T'.hom =
      toHomotopy (tripleArrow (τ ≫ s) N.hom) ≫ T.hom := by
  rw [← hT, ← Category.assoc, ← toHomotopy_comp, ← Category.assoc, ← toHomotopy_comp_ihom_map,
    pushTriples_arrow]

variable {σ : K ⟶ (heckeTuples X).left} {τ}

include hs g in
/-- **The condition that points count, along a map of families.** -/
theorem SeesPoints.pushBase (hT : s ≫ T.hom = T'.hom)
    (hi : g.left ≫ i'.left = pullback.fst _ _ ≫ i.left) (h : SeesPoints i' σ τ) :
    SeesPoints i σ (τ ≫ s) where
  algebras := by rw [Category.assoc, hT, h.algebras]
  counts r h₀ hr m := by
    obtain ⟨r', hr₀, hr'⟩ := exists_graphArrow N' h.algebras
    let a := pushTriples hs g τ
    have hp : triplePoint (τ ≫ s) N.hom ≫ σ = a ≫ triplePoint τ N'.hom ≫ σ :=
      (congrArg (· ≫ σ) (pushTriples_point hs g τ).symm).trans (Category.assoc _ _ _)
    have e : r = a ≫ r' := by
      refine tupleArrow_ext (h₀.trans (hp.trans
        ((Category.assoc a r' _).trans (congrArg (a ≫ ·) hr₀)).symm)) (hr.trans (Eq.trans
          (Eq.trans (congrArg₂ lift ?_ (pushTriples_algebras hs g τ hT).symm)
            (comp_lift _ _ _).symm) ((congrArg (· ≫ (heckeTuples X).hom)
              (toHomotopy_comp a r')).trans ((Category.assoc _ _ _).trans
                (congrArg (a ▷ Δ[1] ≫ ·) hr'))).symm))
      refine Eq.trans (congrArg (fst _ _ ≫ ·) ?_) (whiskerRight_fst_assoc _ _ _).symm
      exact (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) hp).trans (Category.assoc _ _ _)
    subst e
    obtain ⟨e, he, he₁, he₂⟩ := h.counts r' hr₀ hr' ((pushTriples hs g τ).app _ m)
    refine ⟨e, he, he₁, he₂.trans ?_⟩
    exact congrArg (fun f => nerveEquiv ((f ≫ curvePoints X).app _ m)) (pushTriples_end hs g τ hi)

/-- The triples of constant operation, along a map of families. -/
theorem SeesPoints.pushTriples_triples (hT : s ≫ T.hom = T'.hom)
    (hi : g.left ≫ i'.left = pullback.fst _ _ ≫ i.left) (h : SeesPoints i' σ τ)
    (h' : SeesPoints i σ (τ ≫ s)) : pushTriples hs g τ ≫ h.triples = h'.triples := by
  let a := pushTriples hs g τ
  have hp : a ≫ triplePoint τ N'.hom = triplePoint (τ ≫ s) N.hom := pushTriples_point hs g τ
  refine (h'.eq_comp_triples (𝟙 _) ?_ ?_ ?_).trans (Category.id_comp _)
  · refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h.triples_point).trans ?_)
    exact hp.trans (Category.id_comp _).symm
  · refine (congrArg (· ≫ (heckeTuples X).hom) ((congrArg toHomotopy (Category.assoc _ _ _)).trans
      (toHomotopy_comp a _))).trans ((Category.assoc _ _ _).trans ((congrArg (a ▷ Δ[1] ≫ ·)
        h.triples_arrow).trans ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_))))
    · refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) ?_)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ σ) (hp.trans (Category.id_comp _).symm))
    · exact (pushTriples_algebras hs g τ hT).trans
        (congrArg (fun t => toHomotopy t ≫ T.hom) (Category.id_comp _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h.triples_end).trans ?_)
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact congrArg (· ≫ curvePoints X) (pushTriples_end hs g τ hi)

variable {W : Prestack k}

/-- **Restriction to points of the curve commutes with maps of families.** -/
theorem restrictToGraphs_pushBase (hT : s ≫ T.hom = T'.hom)
    (hi : g.left ≫ i'.left = pullback.fst _ _ ≫ i.left) (h : SeesPoints i' σ τ)
    (h' : SeesPoints i σ (τ ≫ s)) (f : Over.mk σ ⟶ localSystemPoints X W)
    (w : (Over.map s).obj ((Over.pullback T'.hom).obj W.obj) ⟶ (Over.pullback T.hom).obj W.obj)
    (hw : w.left ≫ pullback.fst _ _ = pullback.fst _ _) :
    (Over.map s).map (restrictToGraphs h f) ≫ mappingFibration.pushBase hs g w =
      restrictToGraphs h' f := by
  refine hom_ext_adjunctMap_fst ((congrArg (· ≫ pullback.fst _ _)
    (adjunctMap_pushBase hs g w (restrictToGraphs h f))).trans ?_)
  refine Eq.trans ?_ (adjunctMap_restrictToGraphs h' f).symm
  refine ((Category.assoc _ _ _).trans (congrArg (pushTriples hs g τ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans
      (adjunctMap_restrictToGraphs h f))))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (SeesPoints.pushTriples_triples hs g hT hi h h'))

end PushBase

section Vertices

variable {σ : K ⟶ (heckeTuples X).left} {τ : K ⟶ T.left}

/-- **The condition that points count is one on single spectral points.** -/
theorem SeesPoints.of_vertices (h : τ ≫ T.hom = σ ≫ heckeTuples.toAlgebras X)
    (hv : ∀ v : Δ[0] ⟶ K, SeesPoints i (v ≫ σ) (v ≫ τ)) : SeesPoints i σ τ where
  algebras := h
  counts r h₀ hr m := by
    let m' : Δ[0] ⟶ arrowTriples τ N.hom := yonedaEquiv.symm m
    let v := m' ≫ triplePoint τ N.hom
    let a := arrowTriplesMap (q := τ) v rfl N.hom
    have hp : a ≫ triplePoint τ N.hom = triplePoint _ _ ≫ v := arrowTriplesMap_point _ _ _
    have ha : a ≫ tripleArrow τ N.hom = tripleArrow _ _ := arrowTriplesMap_arrow _ _ _
    have h₁ : (a ≫ r) ≫ source _ = triplePoint _ _ ≫ v ≫ σ :=
      (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h₀).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ σ) hp).trans (Category.assoc _ _ _))))
    have h₂ : toHomotopy (a ≫ r) ≫ (heckeTuples X).hom =
        lift (startOperations (v ≫ σ) (triplePoint (v ≫ τ) N.hom))
          (toHomotopy (tripleArrow (v ≫ τ) N.hom) ≫ T.hom) := by
      refine (congrArg (· ≫ (heckeTuples X).hom) (toHomotopy_comp a r)).trans
        ((Category.assoc _ _ _).trans ((congrArg (a ▷ Δ[1] ≫ ·) hr).trans
          ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_))))
      · refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hp).trans (Category.assoc _ _ _))))
      · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom)
          ((toHomotopy_comp _ _).symm.trans (congrArg toHomotopy ha)))
    let b : Δ[0] ⟶ arrowTriples (v ≫ τ) N.hom := SSet.ArrowRetraction.triplesLift (v ≫ τ) N.hom
      (𝟙 _) (m' ≫ tripleArrow τ N.hom) (m' ≫ tripleEnd τ N.hom)
      ((Category.id_comp _).trans ((Category.assoc _ _ _).trans ((congrArg (m' ≫ ·)
        (triplePoint_comp _ _)).trans (Category.assoc _ _ _).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (m' ≫ ·) (tripleArrow_comp _ _)).trans
        (Category.assoc _ _ _).symm))
    have hb : b ≫ a = m' := triples_ext
      ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) hp).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ v) (triplesLift_point _ _ _ _ _ _ _)).trans (Category.id_comp _)))))
      ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) ha).trans (triplesLift_arrow _ _ _ _ _ _ _)))
      ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (arrowTriplesMap_end _ _ _)).trans
        (triplesLift_end _ _ _ _ _ _ _)))
    obtain ⟨e, he, he₁, he₂⟩ := (hv v).counts (a ≫ r) h₁ h₂ (yonedaEquiv b)
    have hm : a.app _ (yonedaEquiv b) = m := by
      rw [← yonedaEquiv_comp, hb]
      exact yonedaEquiv.apply_symm_apply m
    refine ⟨e, he, he₁.trans ?_, he₂.trans ?_⟩
    · exact congrArg (fun m => nerveEquiv (((r ≫ target _) ≫ tupleChains X).app _ m)) hm
    · refine (congrArg (fun f => nerveEquiv ((f ≫ i.left ≫ curvePoints X).app _ (yonedaEquiv b)))
        (arrowTriplesMap_end (q := τ) v rfl N.hom).symm).trans ?_
      exact congrArg (fun m => nerveEquiv ((tripleEnd τ N.hom ≫ i.left ≫ curvePoints X).app _ m)) hm

end Vertices

end SatakeTheory

end
