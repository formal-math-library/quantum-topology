import Canon.Lemmas.CategoryTheory.Functor.OpSequences
import Canon.Lemmas.WebsterWilliamson.EtaleCohomology.MemberCohomology

/-!
# The cohomology of Weil systems on a variety

Let `X` be a separated scheme of finite type over a finite field, regarded as the quotient of `X` by
the trivial group, and `V` a projective system of Weil sheaves. The derived global sections of `V`
over the algebraic closure are the limit of the étale cohomology of the members of `V`, if the
cohomology groups of the members are finite.

## Main definition

* `WebsterWilliamson.SmallSite.memberTowerIso V n`: the cohomology of the members.

## Main result

* `WebsterWilliamson.SmallSite.nonempty_derivedPushforward_equiv`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme DerivedCategory
  StatementNotions.WebsterWilliamson

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

section

variable {A B D D' : Type*} [Category* A] [Category* B] [Category* D] [Category* D'] [Abelian A]
  [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] {T : Plus B ⥤ D} {H : D ⥤ D'}
  {G : B ⥤ D'} (Φ : Plus.singleFunctor B 0 ⋙ T ⋙ H ≅ G) {P : ℕ → A ⥤ B}
  [∀ m, (P m).Additive] [∀ m, PreservesFiniteLimits (P m)] [∀ m, PreservesFiniteColimits (P m)]
  (p : ∀ m, P (m + 1) ⟶ P m) (V : A)

/-- Let `G` give the values of a functor on a derived category on objects in degree zero. Then it
gives its values on the images of an object under a sequence of exact functors. -/
def towerIso : Functor.ofOpSequence (X := fun m ↦ (P m).mapDerivedPlus ⋙ T)
      (fun m ↦ Functor.whiskerRight (NatTrans.mapDerivedPlus (p m)) T) ⋙
        (CategoryTheory.evaluation _ _).obj ((Plus.singleFunctor A 0).obj V) ⋙ H ≅
    Functor.ofOpSequence (X := fun m ↦ (P m).obj V) (fun m ↦ (p m).app V) ⋙ G :=
  let i (m : ℕ) : H.obj (T.obj ((P m).mapDerivedPlus.obj ((Plus.singleFunctor A 0).obj V))) ≅
      G.obj ((P m).obj V) :=
    H.mapIso (T.mapIso ((singlePlusIso (P m)).app V)) ≪≫ Φ.app ((P m).obj V)
  have h (m : ℕ) : H.map (T.map ((NatTrans.mapDerivedPlus (p m)).app _)) ≫ (i m).hom =
      (i (m + 1)).hom ≫ G.map ((p m).app V) :=
    (((CommSq.mk (mapDerivedPlus_app_comp_singlePlusIso V (p m)).symm).map (T ⋙ H)).horiz_comp
      (CommSq.mk (Φ.hom.naturality ((p m).app V)).symm)).w.symm
  NatIso.ofOpSequence i fun m ↦ by
    have h₁ := Functor.ofOpSequence_map_homOfLE_succ (X := fun m ↦ (P m).mapDerivedPlus ⋙ T)
      (fun m ↦ Functor.whiskerRight (NatTrans.mapDerivedPlus (p m)) T) m
    have h₂ := Functor.ofOpSequence_map_homOfLE_succ (X := fun m ↦ (P m).obj V)
      (fun m ↦ (p m).app V) m
    exact (congrArg (fun f ↦ H.map (NatTrans.app f ((Plus.singleFunctor A 0).obj V)) ≫
      (i m).hom) h₁).trans ((h m).trans (congrArg (fun f ↦ (i (m + 1)).hom ≫ G.map f) h₂.symm))

end

/-- The projective system whose limit is the cohomology of an `ℓ`-adic system on the étale site. -/
def cohomologyDiagramIso {Y : Scheme.{0}} {ℓ : ℕ} [Fact ℓ.Prime] (M : Y.EllAdicSystem ℓ) (n : ℕ) :
    Functor.ofOpSequence M.π ⋙ Y.etaleCohomology n ≅
      M.cohomologyDiagram n ⋙ forget₂ (ModuleCat.{0} ℤ_[ℓ]) AddCommGrpCat.{0} :=
  NatIso.ofOpSequence (fun m ↦ Iso.refl ((Y.etaleCohomology n).obj (M.obj m))) fun m ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg (Y.etaleCohomology n).map
      (Functor.ofOpSequence_map_homOfLE_succ M.π m)).trans (AddCommGrpCat.ext fun y ↦ ?_)
    change _ = (M.cohomologyDiagram n).map (homOfLE m.le_succ).op y
    unfold EllAdicSystem.cohomologyDiagram
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    rfl

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  [Module.Flat ℤ R] (V : WeilSystem (schemeStack X) F R)

/-- The members of a Weil system on the étale site. -/
def memberRestrictionIso :
    Functor.ofOpSequence (X := fun m ↦ (WeilModule.member (schemeStack X) F R m).obj V)
        (fun m ↦ (WeilModule.memberMap (schemeStack X) F R m).app V) ⋙ weilRestriction X F R ≅
      V.obj.a ⋙ etaleRestriction X F R :=
  Functor.isoWhiskerRight (ofOpSequenceIso ((WeilModule.ofSystem (schemeStack X) F R).obj V))
    (weilRestriction X F R)

/-- The cohomology of the members of a Weil system over the algebraic closure, without the action of
the Weil group, is the étale cohomology of the members on the étale site. -/
def memberTowerIso (n : ℕ) : WeilModule.memberTower (schemeStack X) F R n ⋙
      (CategoryTheory.evaluation _ _).obj ((Plus.singleFunctor _ 0).obj V) ⋙ repGroup R _ ≅
    (V.obj.a ⋙ etaleRestriction X F R) ⋙ (baseChange X F).etaleCohomology n ⋙
      AddCommGrpCat.uliftFunctor.{1, 0} :=
  towerIso (derivedSectionsIso X F R n) (WeilModule.memberMap (schemeStack X) F R) V ≪≫
    Functor.isoWhiskerRight (memberRestrictionIso V)
      ((baseChange X F).etaleCohomology n ⋙ AddCommGrpCat.uliftFunctor.{1, 0})

variable {V} in
/-- The derived global sections of a Weil system over the algebraic closure are the cohomology of
the `ℓ`-adic system on the étale site, if the cohomology of the members is finite. -/
theorem nonempty_derivedPushforward_equiv {ℓ : ℕ} [Fact ℓ.Prime]
    {M : (baseChange X F).EllAdicSystem ℓ}
    (e : Functor.ofOpSequence M.π ≅ V.obj.a ⋙ etaleRestriction X F R) (n : ℕ)
    (h : ∀ m, Finite ((WeilModule.derivedSections (schemeStack X) F R (n - 1)).obj
      ((WeilModule.member _ F R m).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj V)))) :
    Nonempty ((derivedPushforward (schemeStack X) F R n).obj ((Plus.singleFunctor _ 0).obj V) ≃+
      M.cohomology n) := by
  obtain ⟨hc⟩ := WeilModule.nonempty_isLimit_memberCone (n : ℤ) h
  have := preservesSmallestLimits_of_preservesLimits
    (forget₂ (Rep.{1} R (Multiplicative ℤ)) (ModuleCat.{1} R))
  let i := memberTowerIso V n ≪≫ Functor.isoWhiskerRight e.symm
    ((baseChange X F).etaleCohomology n ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
      Functor.isoWhiskerRight (cohomologyDiagramIso M n) AddCommGrpCat.uliftFunctor.{1, 0}
  exact ⟨(IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves (repGroup R _) hc)
    (isLimitOfPreserves (forget₂ (ModuleCat.{0} ℤ_[ℓ]) AddCommGrpCat.{0} ⋙
      AddCommGrpCat.uliftFunctor.{1, 0}) (limit.isLimit (M.cohomologyDiagram n)))
        i).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift⟩

end WebsterWilliamson.SmallSite
