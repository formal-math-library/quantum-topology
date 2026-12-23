import Canon.DerivedGeometry.ClassicalDeRham
import Canon.LanglandsStatement.Hecke.BaseChange
import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.LanglandsTheory.Hecke.CurveRootTarget
import Canon.Lemmas.SatakeTheory.ModuleFibre.CurveFunctors

/-!
# Bundles at a cut under transport of chains

For a map of operations with the module as output the bundle with root of a chain at the lift of a
cut and its points at the labels of the part go to those of the transported chain.

## Main definitions

* `SatakeTheory.ModuleFibre.relabel`: bundles with a root and points at other labels.
* `SatakeTheory.ModuleFibre.cutTupleTransport`: the transformation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke

namespace SatakeTheory.ModuleFibre

section Products

variable {k : Type u} [CommRing k] {W Y Z : ClassicalPrestack k}

/-- A transformation over the algebras is an identity on them. -/
theorem map_basedNatTrans_app {F F' : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} (α : F ⟶ F')
    (w : W.obj) : Y.p.map (α.toNatTrans.app w) = eqToHom ((F.w_obj w).trans (F'.w_obj w).symm) := by
  have := α.isHomLift' w
  simpa using IsHomLift.fac' Y.p (𝟙 (W.p.obj w)) (α.toNatTrans.app w)

/-- Transformations of the two components of a morphism to a product. -/
def prodLiftMap {F F' : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {G G' : W.toBasedCategory ⥤ᵇ Z.toBasedCategory} (α : F ⟶ F') (β : G ⟶ G') :
    ClassicalPrestack.prodLift F G ⟶ ClassicalPrestack.prodLift F' G' where
  app w :=
    { fst := α.toNatTrans.app w
      snd := β.toNatTrans.app w
      w := by
        change Y.p.map _ ≫ eqToHom ((F'.w_obj w).trans (G'.w_obj w).symm) =
          eqToHom ((F.w_obj w).trans (G.w_obj w).symm) ≫ Z.p.map _
        rw [map_basedNatTrans_app, map_basedNatTrans_app, eqToHom_trans, eqToHom_trans] }
  naturality _ _ φ := ClassicalPrestack.FiberProductPoint.Hom.ext (α.toNatTrans.naturality φ)
    (β.toNatTrans.naturality φ)
  isHomLift' w := IsHomLift.of_fac' _ _ _ (F.w_obj w) (F'.w_obj w)
    ((map_basedNatTrans_app α w).trans (by
      rw [Category.id_comp]
      exact (eqToHom_trans _ _).symm))

end Products

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (L : StackLine (bunStack X G))
  {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ) (c : GlobalCut σ)

/-- The labels of the module of a part in those of the whole. -/
abbrev labels : ULift.{u} (Fin σ.tgt.size) → ULift.{u} (Fin ρ.tgt.size) :=
  ULift.map (ModuleOperation.labelMap o)

/-- The map to a transport lies over an identification of algebras. -/
theorem map_algebra_transportHom (a : (rootedCurveFibre L ρ).obj) :
    ((rootedCurveBase L).map (transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) o
      a)).2 = eqToHom (transportObj_snd (rootedCurveBase L) (rootedCurveBase_exists_lift L) o a) :=
  congrArg Prod.snd (map_transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) o a)

/-- The root at the lift of a cut goes to that of the transport at the cut. -/
def rootTransport :
    rootFunctor L (c.lift o) ⟶ (rootedCurveTransport L o).comp (rootFunctor L c) where
  app a := transportRoot o c a
  naturality _ _ φ := (transportRoot_naturality o c φ).symm
  isHomLift' a := by
    refine IsHomLift.of_fac' _ _ _ rfl
      (((rootedCurveTransport L o).comp (rootFunctor L c)).w_obj a) ?_
    refine (congrArg BunPoint.Hom.map (RootedGlobalChain.Hom.root_point _ _)).trans
      ((map_algebra_transportHom L o a).trans ?_)
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

/-- The labels of a part in a chain over the whole are those of its transport. -/
theorem labelAt_labelMap (a : (rootedCurveFibre L ρ).obj) (i : Fin σ.tgt.size) :
    labelAt ((forgetCurveRoots L ρ).obj a) (ModuleOperation.labelMap o i) =
      ModuleOperation.labelMap (RootedGlobalChain.Hom.chain (transportHom (rootedCurveBase L)
        (rootedCurveBase_exists_lift L) o a)).operation
        (labelAt ((forgetCurveRoots L σ).obj ((rootedCurveTransport L o).obj a)) i) := by
  have h : (RootedGlobalChain.Hom.chain (transportHom (rootedCurveBase L)
      (rootedCurveBase_exists_lift L) o a)).operation =
        eqToHom a.2 ≫ o ≫ eqToHom ((rootedCurveTransport L o).obj a).2.symm :=
    congrArg Prod.fst (map_transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) o a)
  rw [h]
  exact congrArg (fun f => ModuleOperation.labelMap f i)
    (eqToHom_conj_comp_eqToHom o a.2 a.2 ((rootedCurveTransport L o).obj a).2.symm
      ((rootedCurveTransport L o).obj a).2).symm

/-- The tuple of points of the whole, at the labels of the part, goes to that of the transport. -/
def tupleTransport :
    ((forgetCurveRoots L ρ).comp (tupleFunctor X G ρ)).comp (pointsStackMap X (labels o)) ⟶
      (rootedCurveTransport L o).comp ((forgetCurveRoots L σ).comp (tupleFunctor X G σ)) where
  app a := ⟨GlobalChain.Hom.map (RootedGlobalChain.Hom.chain (transportHom (rootedCurveBase L)
      (rootedCurveBase_exists_lift L) o a)), funext fun i =>
    (congrArg (fun j => _ ≫ a.1.chain.points j) (labelAt_labelMap L o a i.down)).trans
      (GlobalChain.Hom.points_eq (RootedGlobalChain.Hom.chain (transportHom (rootedCurveBase L)
        (rootedCurveBase_exists_lift L) o a)) _).symm⟩
  naturality a b φ := CategoryOfElements.ext _ _ _
    (congrArg (fun m => ((rootedCurveBase L).map m).2) (existsUnique_transportMap
      (rootedCurveBase L) (rootedCurveBase_exists_lift L) (rootedCurveBase_existsUnique_factor L) o
        φ).choose_spec.1.2.symm)
  isHomLift' a := by
    refine IsHomLift.of_fac' _ _ _ rfl (((rootedCurveTransport L o).comp
      ((forgetCurveRoots L σ).comp (tupleFunctor X G σ))).w_obj a) ?_
    refine (map_algebra_transportHom L o a).trans ?_
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

/-- Bundles with a root and a tuple, to those with the tuple at other labels. -/
abbrev relabel {ι κ : Type u} (φ : ι → κ) :
    ((squareRootGerbe L).prod (pointsStack X κ)).toBasedCategory ⥤ᵇ
      ((squareRootGerbe L).prod (pointsStack X ι)).toBasedCategory :=
  rootGerbeBaseChange L (pointsStackMap X φ)

/-- **The bundle with root at the lift of a cut and the tuple go to those of the transport.** -/
def cutTupleTransport : (cutTuple L (c.lift o)).comp (relabel L (labels o)) ⟶
    (rootedCurveTransport L o).comp (cutTuple L c) :=
  prodLiftMap (rootTransport L o c) (tupleTransport L o)

end SatakeTheory.ModuleFibre
end
