import Canon.Lemmas.CircleCore.CommonModels
import Canon.Lemmas.RefinedNotions.OnceExtended.StrictLoops

/-!
# Strict loops and paths

The restriction of strict functors to the arrows with the unit at both ends respects homotopies: a
path of such arrows is such an arrow of the functor of paths.

## Main results

* `RefinedNotions.OnceExtended.π₀_mk_strictLoopsMap`: strict functors in one path component restrict to
  functors in one path component.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace AdditionalLemmas
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace RefinedNotions.OnceExtended

variable {n : ℕ} (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2))

/-- The values of a path of arrows with the unit at both ends are such arrows. -/
theorem hasUnitEnd_ev {m : SegalGamma} {k : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {l}
    (s : (Δ[1] : SSet.{u}).obj l)
    (T : ((((pathGamma R).obj m).curry _⦋1⦌).obj k).obj l) {i : Fin 2}
    (h : HasUnitEnd (pathGamma R) m T i) :
    HasUnitEnd R m (((ihom.ev (Δ[1] : SSet.{u})).app (((R.obj m).curry _⦋1⦌).obj k)).app l (s, T))
      i := by
  obtain ⟨x, hx⟩ := h
  refine ⟨((ihom.ev (Δ[1] : SSet.{u})).app (((R.obj (0 : ℕ)).curry _⦋0⦌).obj k)).app l (s, x), ?_⟩
  have h₁ := congrArg (fun t => t.app l (s, x)) ((ihom.ev (Δ[1] : SSet.{u})).naturality
    (((curryMap (R.map (SegalGamma.unitHom m))).app (op ⦋0⦌)).app k))
  have h₂ := congrArg (fun t => t.app l (s, T)) ((ihom.ev (Δ[1] : SSet.{u})).naturality
    (((R.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k))
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  exact congrArg (fun y => ((ihom.ev (Δ[1] : SSet.{u})).app (((R.obj m).curry _⦋0⦌).obj k)).app l
    (s, y)) hx

/-- A path of arrows with the unit at both ends, as a path in the space of such arrows. -/
def pathLevel (m : SegalGamma) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (loopCells (pathGamma R) m).obj k ⟶ pathSpace ((loopCells R m).obj k) :=
  MonoidalClosed.curry (SSet.Subcomplex.lift
    (Δ[1] ◁ (loopCellsι (pathGamma R) m).app k ≫
      (ihom.ev (Δ[1] : SSet.{u})).app (((R.obj m).curry _⦋1⦌).obj k)) (by
        rintro l _ ⟨⟨s, T⟩, rfl⟩ i
        exact hasUnitEnd_ev R s T.1 (T.2 i)))

/-- The path of such arrows is the given path. -/
theorem pathLevel_map (m : SegalGamma) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    pathLevel R m k ≫ (ihom (Δ[1] : SSet.{u})).map ((loopCellsι R m).app k) =
      (loopCellsι (pathGamma R) m).app k := by
  refine (MonoidalClosed.curry_natural_right _ _).symm.trans
    ((congrArg MonoidalClosed.curry ?_).trans (MonoidalClosed.curry_uncurry _))
  exact (MonoidalClosed.uncurry_eq (A := (Δ[1] : SSet.{u}))
    ((loopCellsι (pathGamma R) m).app k)).symm

/-- The inclusion of the arrows with the unit at both ends is injective. -/
theorem mono_map_loopCellsι (m : SegalGamma) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Mono ((ihom (Δ[1] : SSet.{u})).map ((loopCellsι R m).app k)) := by
  have : Mono ((loopCellsι R m).app k) := inferInstanceAs (Mono (SSet.Subcomplex.ι _))
  infer_instance

/-- Paths of arrows with the unit at both ends are paths in the arrows with the unit at both ends.
-/
def strictLoopsPath : strictLoops (pathGamma R) ⟶ pathGamma (strictLoops R) where
  app m :=
    { app := pathLevel R m
      naturality k k' φ := by
        have := mono_map_loopCellsι R m k'
        refine (cancel_mono ((ihom (Δ[1] : SSet.{u})).map ((loopCellsι R m).app k'))).1 ?_
        have h₁ := (loopCellsι (pathGamma R) m).naturality φ
        have h₂ := congrArg (ihom (Δ[1] : SSet.{u})).map ((loopCellsι R m).naturality φ)
        rw [Functor.map_comp, Functor.map_comp] at h₂
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathLevel_map R m k')).trans
          (h₁.trans ?_))
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg (pathLevel R m k ≫ ·) h₂.symm)
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact (congrArg (· ≫ _) (pathLevel_map R m k)).symm }
  naturality m m' γ := by
    refine NatTrans.ext (funext fun k => ?_)
    have := mono_map_loopCellsι R m' k
    refine (cancel_mono ((ihom (Δ[1] : SSet.{u})).map ((loopCellsι R m').app k))).1 ?_
    have h₁ : ((strictLoops (pathGamma R)).map γ).app k ≫ (loopCellsι (pathGamma R) m').app k =
      (loopCellsι (pathGamma R) m).app k ≫
        ((curryMap ((pathGamma R).map γ)).app (op ⦋1⦌)).app k := rfl
    have h₂ : ((strictLoops R).map γ).app k ≫ (loopCellsι R m').app k =
      (loopCellsι R m).app k ≫ ((curryMap (R.map γ)).app (op ⦋1⦌)).app k := rfl
    have h₂ := ((ihom (Δ[1] : SSet.{u})).map_comp _ _).symm.trans
      ((congrArg (ihom (Δ[1] : SSet.{u})).map h₂).trans ((ihom (Δ[1] : SSet.{u})).map_comp _ _))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathLevel_map R m' k)).trans
      (h₁.trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (pathLevel R m k ≫ ·) h₂.symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (congrArg (· ≫ _) (pathLevel_map R m k)).symm

/-- The ends of a path of arrows with the unit at both ends. -/
theorem strictLoopsPath_ev (i : Fin 2) :
    strictLoopsPath R ≫ pathGamma.ev (strictLoops R) i = strictLoopsMap (pathGamma.ev R i) := by
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun k => ?_))
  have : Mono ((loopCellsι R m).app k) := inferInstanceAs (Mono (SSet.Subcomplex.ι _))
  refine (cancel_mono ((loopCellsι R m).app k)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (pathLevel R m k ≫ ·)
    (pathSpace.map_ev ((loopCellsι R m).app k) i).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pathLevel_map R m k))

variable {R} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

/-- **Strict functors in one path component restrict to functors in one path component**, when the
arrows with the unit at both ends are Kan complexes. -/
theorem π₀_mk_strictLoopsMap (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hL : ∀ m K, SSet.KanComplex (((strictLoops R).obj m).obj K)) {f g : A ⟶ R}
    (h : SSet.π₀.mk (X := (symmMonoidalFun A R).core) (symmMonoidalFun.ofNatTrans f) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans g)) :
    SSet.π₀.mk (X := (symmMonoidalFun (strictLoops A) (strictLoops R)).core)
        (symmMonoidalFun.ofNatTrans (strictLoopsMap f)) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (strictLoopsMap g)) := by
  obtain ⟨β, rfl, rfl⟩ := CircleCore.exists_strict_homotopy hR h
  have key := CircleCore.π₀_mk_postcomp_ev hL
    (symmMonoidalFun.ofNatTrans (strictLoopsMap β ≫ strictLoopsPath R))
  have h (i : Fin 2) : strictLoopsMap (β ≫ pathGamma.ev R i) =
      (strictLoopsMap β ≫ strictLoopsPath R) ≫ pathGamma.ev (strictLoops R) i :=
    Eq.trans rfl ((congrArg (strictLoopsMap β ≫ ·) (strictLoopsPath_ev R i)).symm.trans
      (Category.assoc _ _ _).symm)
  rw [h 0, h 1, ← FurtherTheory.postcompObj_ofNatTrans, ← FurtherTheory.postcompObj_ofNatTrans]
  exact key

end RefinedNotions.OnceExtended
