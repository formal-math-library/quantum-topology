import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.LanglandsSpectral.SL.AlongTriples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.LabelledTuples
import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphTriples

/-!
# Restriction of spectral points to the formal neighbourhood of their tuple

The points of the curve in the graphs of a tuple count at the same tuple over an operation whose
output is the module or a Hecke colour with these labels.  So a spectral point over such an
operation restricts to the formal neighbourhood of its tuple, and for the module this is the
restriction of its local system.

## Main results

* `SatakeTheory.seesPoints_of_module`: over the module all points of the curve count.
* `SatakeTheory.comap_eq_restrictToGraphs`: over the module a spectral point and its local system have
  the same restrictions.
* `SatakeTheory.seesPoints_of_labels`: the points in the graphs of a tuple count.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet SSet.ArrowRetraction LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (tupleChains tupleArrow_ext pairPointFunctor SeesGraphs
  slotSupports_iff)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K M : SSet.{u + 1}}

section Module

variable {T : Over (animatedAlgebras k)} {N : Over T.left}
  {i : (Over.map T.hom).obj N ⟶ (schemeDeRham X).obj} {σ : K ⟶ (heckeTuples X).left}
  {τ : K ⟶ T.left} {W : Prestack k}

/-- At a tuple with module output all points of the curve count. -/
theorem exists_moduleCount
    {r : arrowTriples τ N.hom ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (heckeTuples X).left}
    (hr : toHomotopy r ≫ (heckeTuples X).hom = lift (startOperations σ (triplePoint τ N.hom))
      (toHomotopy (tripleArrow τ N.hom) ≫ T.hom)) (m : (arrowTriples τ N.hom) _⦋0⦌)
    (hm : outputSlot (nerveEquiv ((σ ≫ tupleChains X).app _
      ((triplePoint τ N.hom).app _ m))).1.1 = .module) :
    ∃ e : (heckePairFunctor X).Elements, heckeSupportProperty X e ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e =
        nerveEquiv (((r ≫ target _) ≫ tupleChains X).app _ m) ∧
      (pairPointFunctor X).obj e =
        nerveEquiv ((tripleEnd τ N.hom ≫ i.left ≫ curvePoints X).app _ m) := by
  have hop : (r ≫ target _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      (triplePoint τ N.hom ≫ σ) ≫ (heckeTuples X).hom ≫ fst _ _ := by
    rw [comp_target, Category.assoc, reassoc_of% hr, lift_fst, ι₁_fst_assoc]
  refine exists_moduleSupport _ ?_ _
    (congrArg (fun g : arrowTriples τ N.hom ⟶ nerve (CommAlgCat.{u} k) => nerveEquiv (g.app _ m))
      (triplePoints_π i hr))
  rw [(operation_eq hop m).trans (operation_eq (a := triplePoint τ N.hom ≫ σ) rfl m).symm]
  exact hm

/-- At tuples with module output all points of the curve count. -/
theorem seesPoints_of_module (hσ : HasModuleOutput σ)
    (h : τ ≫ T.hom = σ ≫ heckeTuples.toAlgebras X) : SeesPoints i σ τ where
  algebras := h
  counts _ _ hr m := exists_moduleCount hr m (hσ _)

/-- The triples of points of the curve among all triples at tuples with module output. -/
theorem alongTriples_toTriples (hσ : HasModuleOutput σ) (h : SeesPoints i σ τ) :
    mappingFibration.alongTriples T.hom i τ (σ ≫ heckeTuples.toAlgebras X) h.algebras ≫
      toTriples hσ = h.triples := by
  let a := mappingFibration.alongTriples T.hom i τ (σ ≫ heckeTuples.toAlgebras X) h.algebras
  have ha : a ≫ triplePoint _ _ = triplePoint _ _ := LanglandsSpectral.alongTriples_point _ _ _ _ _
  have hp : (a ≫ toTriples hσ) ≫ triplePoint σ _ = triplePoint _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (toTriples_point hσ)).trans ha)
  refine (h.eq_comp_triples (𝟙 _) (hp.trans (Category.id_comp _).symm) ?_ ?_).trans
    (Category.id_comp _)
  · rw [Category.id_comp, Category.id_comp, Category.assoc, toHomotopy_comp, Category.assoc]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, toTriples_operations, lift_fst, startOperations,
        whiskerRight_fst_assoc, startOperations, ← ha]
      simp only [Category.assoc]
    · rw [Category.assoc, Category.assoc, toTriples_algebras, lift_snd, ← toHomotopy_comp,
        LanglandsSpectral.alongTriples_arrow, toHomotopy_comp_ihom_map]
  · rw [Category.id_comp, Category.assoc, toTriples_end, ← Category.assoc,
      LanglandsSpectral.alongTriples_end, Category.assoc]

/-- The adjunct over the old base of a map to a pulled back mapping object. -/
theorem oldAdjunct_eq {S S' : SSet.{u}} (s : S' ⟶ S) {N W : Over S} {N₁ : Over S'}
    (g : (Over.map s).obj N₁ ⟶ N) {K : SSet.{u}} {τ : K ⟶ S'} {ρ : K ⟶ S} (h : τ ≫ s = ρ)
    (y : Over.mk τ ⟶ (Over.pullback s).obj (mappingFibration N W))
    (f : Over.mk ρ ⟶ mappingFibration N W) (hy : y.left ≫ pullback.fst _ _ = f.left) :
    mappingFibration.oldAdjunct s g y =
      mappingFibration.alongTriples s g τ ρ h ≫ mappingFibration.adjunctMap f := by
  subst h
  rw [mappingFibration.oldAdjunct,
    show mappingFibration.overOld s y = f from Over.OverMorphism.ext hy]
  rfl

/-- **At module output the restriction of a spectral point is that of its local system.** -/
theorem comap_eq_restrictToGraphs (hσ : HasModuleOutput σ) (h : SeesPoints i σ τ)
    (f : Over.mk σ ⟶ localSystemPoints X W)
    (y : Over.mk τ ⟶ (Over.pullback T.hom).obj (localSystems X W).obj)
    (hy : y.left ≫ pullback.fst _ _ = (restrictToCurve hσ f).left) :
    y ≫ mappingFibration.comap T.hom i W.obj = restrictToGraphs h f := by
  refine hom_ext_adjunctMap_fst (Eq.trans ?_ (adjunctMap_restrictToGraphs h f).symm)
  refine (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_comap T.hom i y)).trans
    ((pullback.lift_fst _ _ _).trans ((oldAdjunct_eq T.hom i h.algebras y _ hy).trans ?_))
  rw [adjunctMap_restrictToCurve, ← Category.assoc, alongTriples_toTriples]

/-- Where the tuples come from the family over one operation, so do the ends of their arrows. -/
theorem graphArrow_end
    {r : arrowTriples τ N.hom ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (heckeTuples X).left}
    (h₀ : r ≫ source _ = triplePoint τ N.hom ≫ σ)
    (hr : toHomotopy r ≫ (heckeTuples X).hom = lift (startOperations σ (triplePoint τ N.hom))
        (toHomotopy (tripleArrow τ N.hom) ≫ T.hom))
    (L : T.left ⟶ (heckeTuples X).left) {ρ : (nerve HeckeOperation.{u}) _⦋0⦌}
    (hL : L ≫ (heckeTuples X).hom ≫ fst _ _ = SSet.const ρ)
    (hL' : L ≫ heckeTuples.toAlgebras X = T.hom) (b : M ⟶ arrowTriples τ N.hom)
    (hb : b ≫ triplePoint τ N.hom ≫ σ = b ≫ (triplePoint τ N.hom ≫ τ) ≫ L) :
    b ≫ r ≫ target _ = b ≫ tripleEnd τ N.hom ≫ N.hom ≫ L := by
  have e : b ≫ r = (b ≫ tripleArrow τ N.hom) ≫ (ihom Δ[1]).map L := by
    refine tupleArrow_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) h₀).trans (hb.trans ?_))
      rw [triplePoint_comp, Category.assoc (b ≫ _), ihom_map_comp_source]
      simp only [Category.assoc]
    · rw [toHomotopy_comp_ihom_map, toHomotopy_comp, toHomotopy_comp, Category.assoc, hr,
        Category.assoc, Category.assoc]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [hL, SSet.comp_const, SSet.comp_const, startOperations, whiskerRight_fst_assoc]
        refine (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hb).trans ?_))).trans (SSet.comp_const _ ρ)
        simp only [Category.assoc, hL, SSet.comp_const]
      · simp only [Category.assoc, lift_snd]
        rw [hL']
  rw [← Category.assoc, e, Category.assoc, ihom_map_comp_target, ← Category.assoc,
    Category.assoc b, tripleArrow_comp]
  simp only [Category.assoc]

end Module

section Tuples

variable {ι : Type u} {σ : K ⟶ (heckeTuples X).left} {τ : K ⟶ (tuplesDeRham X ι).points}

variable (X) in
/-- The points of the curve of incidences are those of their chains. -/
theorem incidencePoint_curvePoints (ι : Type u) :
    (incidencePoint X ι).left ≫ curvePoints X =
      pullback.snd _ _ ≫ nerveMap (incidencePointFunctor X ι) :=
  (SSet.Subcomplex.lift_ι_assoc _ (range_incidencePointPairs_le X ι) _).trans (lift_fst _ _)

/-- The points in the graphs of a tuple count at the same tuple over an operation whose output sees
graphs. -/
theorem exists_graphSupport {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
    (hs : SeesGraphs (outputSlot ρ)) {e : Fin (outputSlot ρ).labels → ι}
    (he : Function.Surjective e) (a : (incidenceFunctor X ι).Elements) :
    ∃ e' : (heckePairFunctor X).Elements, heckeSupportProperty X e' ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e' =
        (labelledTupleFunctor X hρ e).obj ((NatTrans.mapElements (incidenceTuple X ι)).obj a) ∧
      (pairPointFunctor X).obj e' = (incidencePointFunctor X ι).obj a := by
  refine ⟨⟨(ρ, a.1), ⟨(((labelledTupleFunctor X hρ e).obj
    ((NatTrans.mapElements (incidenceTuple X ι)).obj a)).2.down, a.2.down.1.2)⟩⟩,
    (slotSupports_iff _ _ _).2 (Or.inr ⟨hs, fun t => ?_⟩), rfl, rfl⟩
  obtain ⟨j, hj⟩ := a.2.down.2 t
  obtain ⟨l, rfl⟩ := he j
  exact ⟨l, hj⟩

/-- **The points in the graphs of a family of tuples count** where the output is the module, and
where it sees graphs and the tuple is the one of the family. -/
theorem seesPoints_of_labels (h : τ ≫ (tuplesDeRham X ι).proj = σ ≫ heckeTuples.toAlgebras X)
    (hσ : ∀ v : K _⦋0⦌, outputSlot (nerveEquiv ((σ ≫ tupleChains X).app _ v)).1.1 = .module ∨
      ∃ (ρ : HeckeOperation.{u}) (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
        (e : Fin (outputSlot ρ).labels → ι), SeesGraphs (outputSlot ρ) ∧ Function.Surjective e ∧
          σ.app _ v = (labelledTuples X hρ e).app _ (τ.app _ v)) :
    SeesPoints (T := (tuplesDeRham X ι).obj) (incidencePoint X ι) σ τ where
  algebras := h
  counts r h₀ hr m := by
    let N := incidenceDeRham X ι
    obtain hm | ⟨ρ, hρ, e, hs, he, hv⟩ := hσ ((triplePoint τ N.hom).app _ m)
    · exact exists_moduleCount hr m hm
    let b : (Δ[0] : SSet.{u + 1}) ⟶ arrowTriples τ N.hom := SSet.yonedaEquiv.symm m
    have hb := graphArrow_end (T := (tuplesDeRham X ι).obj) (N := N) h₀ hr (labelledTuples X hρ e)
      (labelledTuples_operations X hρ e) (labelledTuples_toAlgebras X hρ e) b
      ((SSet.yonedaEquiv_symm_comp m (triplePoint τ N.hom ≫ σ)).trans
        ((congrArg SSet.yonedaEquiv.symm hv).trans (SSet.yonedaEquiv_symm_comp m
          ((triplePoint τ N.hom ≫ τ) ≫ labelledTuples X hρ e)).symm))
    have hm : (r ≫ target _).app _ m =
        (tripleEnd τ N.hom ≫ N.hom ≫ labelledTuples X hρ e).app _ m :=
      SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans
        (hb.trans (SSet.yonedaEquiv_symm_comp _ _)))
    obtain ⟨e', he₁, he₂, he₃⟩ := exists_graphSupport hρ hs he
      (nerveEquiv ((tripleEnd τ N.hom ≫ pullback.snd _ _).app _ m))
    refine ⟨e', he₁, he₂.trans ?_, he₃.trans ?_⟩
    · refine Eq.trans ?_ (congrArg (fun z => nerveEquiv ((tupleChains X).app _ z)) hm.symm)
      have hc : N.hom ≫ labelledTuples X hρ e ≫ tupleChains X = pullback.snd _ _ ≫
          nerveMap (NatTrans.mapElements (incidenceTuple X ι) ⋙ labelledTupleFunctor X hρ e) :=
        (congrArg (N.hom ≫ ·) (labelledTuples_chains X hρ e)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap (labelledTupleFunctor X hρ e))
            (elementsOverMap_snd _ (incidenceTuple X ι))))
      exact congrArg (fun f : N.left ⟶ nerve (heckeTupleFunctor X).Elements =>
        nerveEquiv (f.app _ ((tripleEnd τ N.hom).app _ m))) hc.symm
    · exact congrArg (fun f : N.left ⟶ _ => nerveEquiv (f.app _ ((tripleEnd τ N.hom).app _ m)))
        (incidencePoint_curvePoints X ι).symm

end Tuples

end SatakeTheory

end
