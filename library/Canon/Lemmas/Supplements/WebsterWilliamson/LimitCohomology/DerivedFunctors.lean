import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.Complexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RepresentedDerived

/-!
# The derived functor of a limit of functors

Let a functor `F` be the limit of the composites of exact functors `U m` with a functor `G`, such as
the global sections of a projective system. Suppose that the members `U m K` of a complex `K` have
finite cohomology with respect to `G` in degree `j - 1`. Then the cohomology of `K` with respect to
`F` in degree `j` is the limit of that of the members.

## Main definition

* `Supplements.Towers.derivedComp i`: the map of derived functors that a map from `F` to the
  composite of an exact functor and `G` induces.

## Main results

* `Supplements.Towers.derivedComp_comp`: it is natural in the exact functor.
* `Supplements.Towers.existsUnique_derived`: the cohomology of a limit of functors.
-/

open CategoryTheory Limits DerivedCategory WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace Supplements.Towers

section Composite

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A']
  [Abelian B] {F : A ⥤ B} [F.Additive] {G : A' ⥤ B} [G.Additive] {U U' : A ⥤ A'} [U.Additive]
  [U'.Additive]

/-- A map to a composite functor, on bounded below complexes up to homotopy. -/
def homotopyComp (i : F ⟶ U ⋙ G) :
    F.mapHomotopyCategoryPlus ⟶ U.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus where
  app K := (homotopyMap i).app K
  naturality K L f := by
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ (.up ℤ)).map_surjective f
    exact (homotopyMap i).naturality (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map f))

theorem homotopyComp_comp {i : F ⟶ U ⋙ G} {i' : F ⟶ U' ⋙ G} (t : U ⟶ U')
    (h : i ≫ Functor.whiskerRight t G = i') (K : HomotopyCategory.Plus A) :
    (homotopyComp i).app K ≫ G.mapHomotopyCategoryPlus.map ((homotopyMap t).app K) =
      (homotopyComp i').app K := by
  subst h
  exact ObjectProperty.hom_ext _ ((HomotopyCategory.quotient B _).map_comp _ _).symm

variable [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]
  [EnoughInjectives A'] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits U'] [PreservesFiniteColimits U']

variable (U G) in
/-- The map from the composite of two functors on complexes to the composite of an exact functor and
a derived functor. -/
def compUnit : U.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶
    Plus.Qh ⋙ U.mapDerivedPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerLeft U.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnit ≫
    Functor.whiskerRight U.mapDerivedPlusFactors.inv G.rightDerivedFunctorPlus

theorem compUnit_app_comp (t : U ⟶ U') (K : HomotopyCategory.Plus A) :
    (compUnit G U).app K ≫
        G.rightDerivedFunctorPlus.map ((NatTrans.mapDerivedPlus t).app (Plus.Qh.obj K)) =
      Plus.Qh.map (G.mapHomotopyCategoryPlus.map ((homotopyMap t).app K)) ≫
        (compUnit G U').app K := by
  have h : U.mapDerivedPlusFactors.inv.app K ≫ (NatTrans.mapDerivedPlus t).app (Plus.Qh.obj K) =
      Plus.Qh.map ((homotopyMap t).app K) ≫ U'.mapDerivedPlusFactors.inv.app K :=
    (U.mapDerivedPlusFactors.app K).inv_comp_eq.2 (((Iso.eq_comp_inv
      (U'.mapDerivedPlusFactors.app K)).2 (mapDerivedPlus_app_Qh t K)).trans (Category.assoc _ _ _))
  have h₁ := G.rightDerivedFunctorPlusUnit.naturality ((homotopyMap t).app K)
  have h₂ := congrArg G.rightDerivedFunctorPlus.map h
  rw [Functor.map_comp, Functor.map_comp] at h₂
  dsimp [compUnit] at h₁ ⊢
  rw [Category.assoc, h₂, reassoc_of% h₁]

variable [EnoughInjectives A]

/-- A map from an additive functor to the composite of an exact and an additive functor induces a
map from the derived functor. -/
def derivedComp (i : F ⟶ U ⋙ G) :
    F.rightDerivedFunctorPlus ⟶ U.mapDerivedPlus ⋙ G.rightDerivedFunctorPlus :=
  F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso A) _ (Functor.whiskerRight (homotopyComp i) Plus.Qh ≫
      compUnit G U)

/-- The map from the derived functor, on the class of a complex. -/
theorem derivedComp_app_Qh (i : F ⟶ U ⋙ G) (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K ≫ (derivedComp i).app (Plus.Qh.obj K) =
      Plus.Qh.map ((homotopyComp i).app K) ≫ (compUnit G U).app K :=
  Functor.rightDerived_fac_app _ _ (HomotopyCategory.Plus.quasiIso A) _ _ K

/-- The maps from a derived functor are natural in the exact functor. -/
theorem derivedComp_comp {i : F ⟶ U ⋙ G} {i' : F ⟶ U' ⋙ G} (t : U ⟶ U')
    (h : i ≫ Functor.whiskerRight t G = i') :
    derivedComp i ≫ Functor.whiskerRight (NatTrans.mapDerivedPlus t) G.rightDerivedFunctorPlus =
      derivedComp i' := by
  refine Functor.rightDerived_ext F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso A) _ _ _ (NatTrans.ext (funext fun K ↦ ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (derivedComp_app_Qh i K)).trans
    (Eq.trans ?_ (derivedComp_app_Qh i' K).symm))
  have h' := congrArg Plus.Qh.map (homotopyComp_comp t h K)
  rw [Functor.map_comp] at h'
  rw [← h', Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (compUnit_app_comp t K)

end Composite

section Limit

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A']
  [Abelian B] [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]
  [EnoughInjectives A] [EnoughInjectives A']

omit [Abelian A] [Abelian A'] [HasDerivedCategory A] [HasDerivedCategory A'] [EnoughInjectives A]
  [EnoughInjectives A'] in
variable (B) in
/-- The cohomology of a complex is that of its class in the derived category. -/
def classIso (j : ℤ) : HomologicalComplex.homologyFunctor B (.up ℤ) j ≅
    HomotopyCategory.quotient B (.up ℤ) ⋙ Qh ⋙ homologyFunctor B j :=
  (HomotopyCategory.homologyFunctorFactors B (.up ℤ) j).symm ≪≫
    Functor.isoWhiskerLeft _ (homologyFunctorFactorsh B j).symm

variable {F : A ⥤ B} [F.Additive] {G : A' ⥤ B} [G.Additive] {U : ℕ → A ⥤ A'} [∀ m, (U m).Additive]
  [∀ m, PreservesFiniteLimits (U m)] [∀ m, PreservesFiniteColimits (U m)] {t : ∀ m, U (m + 1) ⟶ U m}
  {p : ∀ m, F ⟶ U m ⋙ G} {R : Type*} [Ring R] {V : B ⥤ ModuleCat R} [V.Additive]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

/-- Let `F` be the limit of the functors `U m ⋙ G`, where the functors `U m` are exact and take
injective objects to acyclic objects with surjective maps between them. If the members `U m K` of a
complex have finite cohomology with respect to `G` in degree `j - 1`, then the cohomology of `K` in
degree `j` with respect to `F` is the limit of that of the members with respect to `G`. -/
theorem existsUnique_derived [PreservesFiniteLimits G]
    (hp : ∀ m, p (m + 1) ≫ Functor.whiskerRight (t m) G = p m)
    (hF : ∀ (X : A) (x : ∀ m, V.obj (G.obj ((U m).obj X))),
      (∀ m, V.map (G.map ((t m).app X)) (x (m + 1)) = x m) →
        ∃! y : V.obj (F.obj X), ∀ m, V.map ((p m).app X) y = x m)
    {P : ObjectProperty A'} (hP : G.IsAcyclicClass P)
    (hU : ∀ (X : A) [Injective X] (m : ℕ), P ((U m).obj X) ∧ Epi (G.map ((t m).app X)))
    {K : DerivedCategory.Plus A} {j : ℤ}
    (hK : ∀ m, Finite (V.obj ((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B (j - 1)).obj
      ((U m).mapDerivedPlus.obj K))))
    {h : ∀ m, V.obj ((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).obj
      ((U m).mapDerivedPlus.obj K))}
    (hh : ∀ m, V.map ((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).map
      ((NatTrans.mapDerivedPlus (t m)).app K)) (h (m + 1)) = h m) :
    ∃! g : V.obj ((F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).obj K),
      ∀ m, V.map ((Plus.homologyFunctor B j).map ((derivedComp (p m)).app K)) g = h m := by
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_injective_iso A K
  let L := (HomotopyCategory.Plus.quotient A).obj I
  let C := (F.mapHomologicalComplex (.up ℤ)).obj I.obj
  let D (m : ℕ) := ((U m ⋙ G).mapHomologicalComplex (.up ℤ)).obj I.obj
  let a (j : ℤ) : C.homology j ⟶ (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).obj K :=
    (classIso B j).hom.app C ≫
      (Plus.homologyFunctor B j).map (F.rightDerivedFunctorPlusUnit.app L) ≫
        (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).map e.hom
  let b (m : ℕ) (j : ℤ) : (D m).homology j ⟶
      (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).obj ((U m).mapDerivedPlus.obj K) :=
    (classIso B j).hom.app (D m) ≫ (Plus.homologyFunctor B j).map ((compUnit G (U m)).app L) ≫
      ((U m).mapDerivedPlus ⋙ G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).map e.hom
  have ha (j : ℤ) : IsIso (a j) :=
    have : IsIso (F.rightDerivedFunctorPlusUnit.app L) := F.isIso_rightDerivedUnit_of_injective hI
    ((classIso B j).app C ≪≫ (Plus.homologyFunctor B j).mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app L)) ≪≫
        (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).mapIso e).isIso_hom
  have hb (m : ℕ) (j : ℤ) : IsIso (b m j) := by
    have : IsIso (G.rightDerivedFunctorPlusUnit.app ((U m).mapHomotopyCategoryPlus.obj L)) :=
      hP.isIso_rightDerivedFunctorPlusUnit_app ((U m).mapCochainComplexPlus.obj I)
        fun n ↦ (hU (I.obj.X n) m).1
    have : IsIso ((compUnit G (U m)).app L) := by
      dsimp [compUnit]
      infer_instance
    exact ((classIso B j).app (D m) ≪≫ (Plus.homologyFunctor B j).mapIso
      (asIso ((compUnit G (U m)).app L)) ≪≫ ((U m).mapDerivedPlus ⋙ G.rightDerivedFunctorPlus ⋙
        Plus.homologyFunctor B j).mapIso e).isIso_hom
  let p' (m : ℕ) : C ⟶ D m := (NatTrans.mapHomologicalComplex (p m) (.up ℤ)).app I.obj
  let t' (m : ℕ) : D (m + 1) ⟶ D m :=
    (NatTrans.mapHomologicalComplex (Functor.whiskerRight (t m) G) (.up ℤ)).app I.obj
  have h₁ (m : ℕ) : HomologicalComplex.homologyMap (p' m) j ≫ b m j =
      a j ≫ (Plus.homologyFunctor B j).map ((derivedComp (p m)).app K) := by
    have h₁ := (classIso B j).hom.naturality (p' m)
    have h₂ := congrArg (Plus.homologyFunctor B j).map (derivedComp_app_Qh (p m) L)
    have h₃ := congrArg (Plus.homologyFunctor B j).map ((derivedComp (p m)).naturality e.hom)
    rw [Functor.map_comp, Functor.map_comp] at h₂ h₃
    exact ((CommSq.mk h₁.symm).horiz_comp ((CommSq.mk h₂).horiz_comp (CommSq.mk h₃))).w.symm
  have h₂ (m : ℕ) : HomologicalComplex.homologyMap (t' m) j ≫ b m j =
      b (m + 1) j ≫ (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).map
        ((NatTrans.mapDerivedPlus (t m)).app K) := by
    have h₁ := (classIso B j).hom.naturality (t' m)
    have h₂ := congrArg (Plus.homologyFunctor B j).map (compUnit_app_comp (G := G) (t m) L)
    have h₃ := congrArg (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B j).map
      ((NatTrans.mapDerivedPlus (t m)).naturality e.hom)
    rw [Functor.map_comp, Functor.map_comp] at h₂ h₃
    exact ((CommSq.mk h₁.symm).horiz_comp ((CommSq.mk h₂).horiz_comp (CommSq.mk h₃))).w.symm
  have hb' (m : ℕ) (j : ℤ) : Function.Bijective (V.map (b m j)) :=
    ConcreteCategory.bijective_of_isIso _
  choose h' hh' using fun m ↦ (hb' m j).2 (h m)
  obtain ⟨g, hg, hg'⟩ := existsUnique_homology (V := V) (p := p') (t := t') (h := h')
    (fun m ↦ HomologicalComplex.hom_ext _ _ fun i ↦ congr(($(hp m)).app (I.obj.X i)))
    (fun i ↦ hF (I.obj.X i)) (fun m i ↦ (ModuleCat.epi_iff_surjective _).1 <|
      have := (hU (I.obj.X i) m).2
      inferInstanceAs (Epi (V.map (G.map ((t m).app (I.obj.X i))))))
    (fun m ↦ have := hK m; .of_injective _ (hb' m (j - 1)).1) fun m ↦ (hb' m j).1 (by
      rw [← map_comp_apply, h₂, map_comp_apply, hh', hh', hh])
  refine ⟨V.map (a j) g, fun m ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [← map_comp_apply, ← h₁, map_comp_apply, hg, hh']
  · obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (V.map (a j))).2 y
    refine congrArg _ (hg' x fun m ↦ (hb' m j).1 ?_)
    rw [← map_comp_apply, h₁, map_comp_apply, hy, hh']

end Limit

end Supplements.Towers
