import Canon.Lemmas.CircleCore.CommonModels

/-!
# Loops and paths

Strict symmetric monoidal functors in one path component restrict to functors of loops in one path
component: the loops of paths are, up to equivalence, constant.

## Main results

* `RefinedNotions.OnceExtended.π₀_mk_loopGammaMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  AdditionalLemmas.CircleCore
open FurtherTheory (constPath constPath_ev postcompObj_ofNatTrans)
open Published3 (IsInjectivelyFibrant)

namespace RefinedNotions.OnceExtended

/-- Two retractions of one equivalence `c` are homotopic. -/
theorem π₀_mk_postcomp_eq {n : ℕ} {B D P : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {c : D ⟶ P}
    {p q : P ⟶ D} (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K))
    (kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K)) (kP : ∀ m K, SSet.KanComplex ((P.obj m).obj K))
    (hp : c ≫ p = 𝟙 D) (hq : c ≫ q = 𝟙 D) (Φ : (symmMonoidalFun B P).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun B D).core) ((symmMonoidalFun.postcomp B p).app _ Φ) =
      SSet.π₀.mk ((symmMonoidalFun.postcomp B q).app _ Φ) := by
  obtain ⟨x, hx⟩ := (HigherCat.coherentNat.isWeakEquivalence_postcomp _ (Functor.uncurry.map c)
    (fun d => hc d.1 d.2) (fun d => kD d.1 d.2) fun d => kP d.1 d.2).bijective_mapπ₀.2
      (SSet.π₀.mk Φ)
  obtain ⟨Ψ, rfl⟩ := SSet.π₀.mk_surjective x
  have key {r : P ⟶ D} (hr : c ≫ r = 𝟙 D) : SSet.π₀.mk (X := (symmMonoidalFun B D).core)
      ((symmMonoidalFun.postcomp B r).app _ Φ) = SSet.π₀.mk Ψ := by
    refine (congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp B r)) hx).symm.trans
      (congrArg SSet.π₀.mk ((postcomp_postcomp Ψ c r).trans ?_))
    rw [hr]
    exact Subtype.ext (funext fun _ => funext fun _ => Category.comp_id _)
  exact (key hp).trans (key hq).symm

variable {n : ℕ} {A A' A'' R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- Loops of a composite. -/
theorem loopGammaMap_comp_eq {f : A ⟶ A'} {g : A' ⟶ A''} {x : (A.obj (0 : ℕ)).Obj}
    {y : (A'.obj (0 : ℕ)).Obj} {z : (A''.obj (0 : ℕ)).Obj} (hf : objMap (f.app (0 : ℕ)) x = y)
    (hg : objMap (g.app (0 : ℕ)) y = z) (h : objMap ((f ≫ g).app (0 : ℕ)) x = z) :
    loopGammaMap 1 (f ≫ g) h = loopGammaMap 1 f hf ≫ loopGammaMap 1 g hg :=
  NatTrans.ext (funext fun m => iteratedLoopingMap_comp 1 (f.app m) (g.app m)
    (objMap_app_gammaBase_of_eq f hf m) (objMap_app_gammaBase_of_eq g hg m)
      (objMap_app_gammaBase_of_eq (f ≫ g) h m))

/-- Loops of an identity. -/
theorem loopGammaMap_eq_id {f : R ⟶ R} (hf : f = 𝟙 R) {x : (R.obj (0 : ℕ)).Obj}
    (h : objMap (f.app (0 : ℕ)) x = x) : loopGammaMap 1 f h = 𝟙 _ := by
  subst hf
  exact NatTrans.ext (funext fun m => iteratedLoopingMap_id 1 (R.obj m) (gammaBase R x m)
    (objMap_app_gammaBase_of_eq (𝟙 R) h m))

/-- Both ends of a constant path of loops are the loop. -/
theorem loopGammaMap_constPath_ev {x : (R.obj (0 : ℕ)).Obj} {y : ((pathGamma R).obj (0 : ℕ)).Obj}
    (hx : objMap ((constPath R).app (0 : ℕ)) x = y) (i : Fin 2)
    (hy : objMap ((pathGamma.ev R i).app (0 : ℕ)) y = x) :
    loopGammaMap 1 (constPath R) hx ≫ loopGammaMap 1 (pathGamma.ev R i) hy = 𝟙 _ :=
  (loopGammaMap_comp_eq hx hy ((congrArg (objMap _) hx).trans hy)).symm.trans
    (loopGammaMap_eq_id (constPath_ev R i) _)

/-- The loops of paths are constant, up to equivalence. -/
theorem isWeakEquivalence_loopGammaMap_constPath (kR : ∀ m K, SSet.KanComplex ((R.obj m).obj K))
    {x : (R.obj (0 : ℕ)).Obj} {y : ((pathGamma R).obj (0 : ℕ)).Obj}
    (hx : objMap ((constPath R).app (0 : ℕ)) x = y) (m K) :
    IsWeakEquivalence (((loopGammaMap 1 (constPath R) hx).app m).app K) :=
  isWeakEquivalence_iteratedLoopingMap_app 1 ((constPath R).app m)
    (objMap_app_gammaBase_of_eq _ hx m) (kR m) (fun K => have := kR m K; kanComplex_pathSpace _)
      (fun _ => isWeakEquivalence_pathSpace_const _) K

/-- The levels of loops are Kan complexes. -/
theorem kanComplex_loopGamma (kR : ∀ m K, SSet.KanComplex ((R.obj m).obj K))
    (x : (R.obj (0 : ℕ)).Obj) (m K) : SSet.KanComplex (((loopGamma 1 R x).obj m).obj K) :=
  kanComplex_homSpace_obj (kR m) _ _ K

/-- **Strict functors in one path component restrict to functors of loops in one path component.**
-/
theorem π₀_mk_loopGammaMap (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) {f f' : A ⟶ R}
    {a : (A.obj (0 : ℕ)).Obj} {e : (R.obj (0 : ℕ)).Obj}
    (he : ((f.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) a = e)
    (he' : ((f'.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) a = e)
    (h : SSet.π₀.mk (X := (symmMonoidalFun A R).core) (symmMonoidalFun.ofNatTrans f) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans f')) :
    SSet.π₀.mk (X := (symmMonoidalFun (loopGamma 1 A a) (loopGamma 1 R e)).core)
        (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f he)) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f' he')) := by
  have kR m K : SSet.KanComplex ((R.obj m).obj K) := kanComplex_obj hR (m, K)
  have kP m K : SSet.KanComplex (((pathGamma R).obj m).obj K) := kanComplex_pathSpace _
  obtain ⟨β, rfl, rfl⟩ := exists_strict_homotopy hR h
  let γ : ((pathGamma R).obj (0 : ℕ)).Obj := objMap (β.app (0 : ℕ)) a
  have hγ : objMap ((constPath R).app (0 : ℕ)) e = γ :=
    (nonempty_unique_of_isTerminal (pathSpace.isTerminal (isTerminalOfUnique (h₀ _)))
      _).some.instSubsingleton.elim _ _
  rw [loopGammaMap_comp_eq (y := γ) rfl he he, loopGammaMap_comp_eq (y := γ) rfl he' he',
    ← postcompObj_ofNatTrans, ← postcompObj_ofNatTrans]
  exact π₀_mk_postcomp_eq (isWeakEquivalence_loopGammaMap_constPath kR hγ)
    (kanComplex_loopGamma kR _) (kanComplex_loopGamma kP _) (loopGammaMap_constPath_ev hγ 0 he)
      (loopGammaMap_constPath_ev hγ 1 he') _

end RefinedNotions.OnceExtended
