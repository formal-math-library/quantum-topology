import Canon.Lemmas.RefinedNotions.OnceExtended.InjectiveModels
import Canon.Lemmas.RefinedNotions.OnceExtended.Pull

/-!
# Strict functors that are the unit only where they must

A strict functor that identifies no cells but those of the unit takes only closed bordisms to closed
cells.
-/

universe u

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open AdditionalLemmas AdditionalLemmas.CircleCore

noncomputable section

namespace RefinedNotions.OnceExtended

/-- **Only arrows with the unit at an end have values with the unit there**, if the strict functor
identifies no cells but those of the unit. -/
theorem hasUnitEnd_of_value {n : ℕ} {A Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {g : A ⟶ Q} (hQ : ∀ K L, Subsingleton (((Q.obj (0 : ℕ)).obj K).obj L))
    (hg : ∀ {m K L} (x y : ((A.obj m).obj K).obj L),
      ((g.app m).app K).app L x = ((g.app m).app K).app L y →
        x = y ∨ IsUnitCell A x ∧ IsUnitCell A y) {m k l}
    {T : (((A.obj m).curry _⦋1⦌).obj k).obj l} {i : Fin 2}
    (h : HasUnitEnd Q m ((((curryMap (g.app m)).app (op ⦋1⦌)).app k).app l T) i) :
    HasUnitEnd A m T i := by
  obtain ⟨y, hy⟩ := h
  let K : (Fin (n + 2) → SimplexCategory)ᵒᵖ := op ((consFunctor (n + 1)).obj (⦋0⦌, k.unop))
  let e : ((A.obj m).obj K).obj l :=
    (((A.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k).app l T
  let x : ((A.obj (0 : ℕ)).obj K).obj l := ((A.map (SegalGamma.zeroHom m)).app K).app l e
  have h₁ : ((g.app m).app K).app l e = ((Q.map (SegalGamma.unitHom m)).app K).app l y :=
    (congrArg (fun t => (t.app k).app l T)
      (curryMap_naturality (g.app m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).trans hy.symm
  have h₂ : ((g.app m).app K).app l (((A.map (SegalGamma.unitHom m)).app K).app l x) =
      ((Q.map (SegalGamma.unitHom m)).app K).app l y :=
    (congrArg (fun t => (t.app K).app l x) (g.naturality (SegalGamma.unitHom m))).trans
      (congrArg (((Q.map (SegalGamma.unitHom m)).app K).app l) ((hQ K l).elim _ y))
  obtain he | ⟨he, -⟩ := hg e _ (h₁.trans h₂.symm)
  · exact ⟨x, he.symm⟩
  · exact he

/-- Only closed bordisms have closed values. -/
theorem reflectsClosed {Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {g : PBordFrGamma 3 3 ⟶ Q}
    (hQ : ∀ K L, Subsingleton (((Q.obj (0 : ℕ)).obj K).obj L))
    (hg : ∀ {m K L} (x y : (((PBordFrGamma 3 3).obj m).obj K).obj L),
      ((g.app m).app K).app L x = ((g.app m).app K).app L y →
        x = y ∨ IsUnitCell _ x ∧ IsUnitCell _ y) : ReflectsClosed g :=
  fun _ hs i => hasUnitEnd_of_value hQ hg (hs i)

end RefinedNotions.OnceExtended

end
