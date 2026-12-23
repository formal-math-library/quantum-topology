import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleChains
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdlePoints

/-!
# The start of a chain without modifications

A bundle with a root and points of the curve has a chain without modifications over the identity of
the module with the labels of the points.  The bundle at the start of this chain, with its root and
the points, is isomorphic to the given one, naturally.

## Main definitions

* `SatakeTheory.MainEquivalence.aloneChains`: the chains.
* `SatakeTheory.MainEquivalence.aloneStart`: the bundles at their start.
* `SatakeTheory.MainEquivalence.toAloneStart`: the isomorphism.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ)

/-- Bundles with a root and points, over the identity of the module with their labels. -/
@[simps]
def aloneTuples : (rootedTuples L n).obj ⥤ IdleTuple L where
  obj x := ⟨identityOperation (moduleObject n), isIdle_identityOperation _, x.fst,
    fun i => besidePoints x ⟨i⟩⟩
  map g := ⟨𝟙 _, g.fst, fun i => besidePoints_map g ⟨i⟩⟩
  map_id _ := IdleTuple.Hom.ext rfl rfl
  map_comp _ _ := IdleTuple.Hom.ext (Category.comp_id _).symm rfl

theorem aloneTuples_comp : (aloneTuples L n ⋙ IdleTuple.chains L) ⋙ rootedCurveBase L ⋙
    CategoryTheory.Prod.fst _ _ = (Functor.const _).obj (identityOperation (moduleObject n)) :=
  congrArg (aloneTuples L n ⋙ · ⋙ CategoryTheory.Prod.fst _ _) IdleTuple.chains_comp_base

/-- Their chains without modifications. -/
def aloneChains : (rootedTuples L n).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} n))).toBasedCategory where
  toFunctor := Functor.Fiber.inducedFunctor (aloneTuples_comp L n)
  w := congrArg (aloneTuples L n ⋙ · ⋙ CategoryTheory.Prod.snd _ _) IdleTuple.chains_comp_base

/-- The bundles at their start. -/
@[reducible]
def aloneStart : (rootedTuples L n).toBasedCategory ⥤ᵇ (rootedTuples L n).toBasedCategory :=
  (aloneChains L n).comp (startFunctor L (identityOperation (moduleObject.{u + 1} n)))

variable {L n}

/-- Identifications of equal cuts lie over the identity of the algebra. -/
theorem castPoint_map {A : RootedGlobalChain.{u, u + 1} L} {D c : GlobalCut A.chain.operation}
    (e : D = c) : BunPoint.Hom.map (SquareRootPoint.Hom.point
      (RootedGlobalChain.castPoint (A := A) e)) = 𝟙 A.chain.algebra := by
  subst e
  rfl

/-- The maps of roots at equal cuts. -/
theorem root_castPoint {A B : RootedGlobalChain.{u, u + 1} L} (φ : A ⟶ B)
    {D D' : GlobalCut A.chain.operation} {c c' : GlobalCut B.chain.operation} (e : D = D')
    (e' : c = c') (h h') : RootedGlobalChain.castPoint e ≫ RootedGlobalChain.Hom.root φ h' =
      RootedGlobalChain.Hom.root φ (D := D) (c := c) h ≫ RootedGlobalChain.castPoint e' := by
  subst e e'
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The bundle at the start is the given one. -/
def aloneToStart (x : (rootedTuples L n).obj) : x ⟶ (aloneStart L n).obj x where
  fst := ((aloneTuples L n).obj x).toStart ≫ RootedGlobalChain.castPoint
    ((isIdle_identityOperation (moduleObject.{u + 1} n)).subsingleton_globalCut.elim _ _)
  snd := ⟨eqToHom x.base_eq, rfl⟩
  w := by
    have h : x.iso.hom = eqToHom x.base_eq.symm := by
      have h := @IsHomLift.fac' _ _ _ _ (ClassicalPrestack.base k).p _ _ _ _ _ _ x.isHomLift
      refine h.trans ?_
      simp
      rfl
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom x.base_eq) h).symm
    refine (Category.comp_id _).trans ((congrArg₂ (· ≫ ·) ((aloneTuples L n).obj x).map_toStart
      (castPoint_map _)).trans ((Category.comp_id _).trans ((eqToHom_refl _ rfl).symm.trans
        (eqToHom_trans x.base_eq.symm x.base_eq).symm)))

theorem aloneToStart_naturality {x y : (rootedTuples L n).obj} (g : x ⟶ y) :
    g ≫ aloneToStart y = aloneToStart x ≫ (aloneStart L n).map g := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ ?_
  · have hi := (isIdle_identityOperation (moduleObject.{u + 1} n)).subsingleton_globalCut
    have h := (IdleTuple.existsUnique_chainMap ((aloneTuples L n).map g)).choose_spec.1.2
      (hi.elim _ _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (((aloneTuples L n).obj x).toStart ≫ ·) (root_castPoint _ _ _ _ _).symm
  · refine CategoryOfElements.ext _ _ _ ((map_fst_eq g).symm.trans (congrArg (_ ≫ ·) ?_))
    have e := CategoryTheory.Functor.congr_hom (IdleTuple.chains_comp_base (L := L))
      ((aloneTuples L n).map g)
    exact (congrArg Prod.snd (e.trans ((Category.id_comp _).trans (Category.comp_id _)))).symm

variable (L n)

/-- **The bundles at the start are the given ones.** -/
def toAloneStart : BasedFunctor.id _ ⟶ aloneStart L n where
  toNatTrans :=
    { app := aloneToStart
      naturality _ _ g := aloneToStart_naturality g }
  isHomLift' x := IsHomLift.of_fac' _ _ _ rfl rfl (by
    refine (congrArg₂ (· ≫ ·) ((aloneTuples L n).obj x).map_toStart (castPoint_map _)).trans ?_
    simp
    rfl)

instance isIso_toAloneStart : IsIso (toAloneStart L n) := by
  have h (x : (rootedTuples L n).obj) : IsIso (aloneToStart x) :=
    @LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ _ (rootedTuples L n) _ _ _ (aloneToStart x)
      ((toAloneStart L n).isHomLift' x)
  have : IsIso (X := (BasedFunctor.id (rootedTuples L n).toBasedCategory).toFunctor)
      (toAloneStart L n).toNatTrans :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h
  exact BasedNatIso.isIso_of_toNatTrans_isIso _

end SatakeTheory.MainEquivalence

end
