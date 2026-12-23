/-
Thick surfaces with filling systems and thick surfaces have the same homology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ContractibleFactor
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Cells
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.FlagCover
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.FiniteStabilizer
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Teichmuller
import Canon.Lemmas.StatementNotions.OpenModuli.UniverseLift

/-!
# Filling systems on thick surfaces

In characteristic zero the moduli of thick surfaces do not change in homology when the surfaces are
given chains of filling systems.

## Main results

* `StatementNotions.OpenModuli.isHomologyIso_thickForget`
-/

open CategoryTheory Simplicial ChainFactorization Opposite MonoidalCategory
open CartesianMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily OrientedSimplicialSet

variable {L : Type u} {T : OrientationTheory L} {α β : OpenBoundary L} {n : ℕ}

theorem flaggedSurfacesToSurfaces_cls (x : FlaggedFamily T α.1 β.1 n (Fin (n + 1))) :
    ((flaggedSurfacesToSurfaces T).map α β).toFun n
      ((flaggedSystem T).cls (α := α) (β := β) (n := n) x) =
        (orientedSystem T).cls (α := α) (β := β) (n := n) ⟨x.surface, x.orientation⟩ := by
  unfold flaggedSurfacesToSurfaces
  exact GluingSystem.FamilyMap.classMap_cls _ _

variable (T α β) in
/-- The filling systems are forgotten. -/
def thickForget : (thickFlags T α β).Hom (thickSurfaces T α β) where
  toFun n σ := ⟨((flaggedSurfacesToSurfaces T).map α β).toFun n σ.1, by
    obtain ⟨σ, x, hx, rfl⟩ := σ
    exact ⟨⟨x.surface, x.orientation⟩, hx, (flaggedSurfacesToSurfaces_cls x).symm⟩⟩
  map_toFun θ σ := Subtype.ext (((flaggedSurfacesToSurfaces T).map α β).map_toFun θ σ.1)
  reverse_toFun n σ := Subtype.ext (((flaggedSurfacesToSurfaces T).map α β).reverse_toFun n σ.1)
  degree_toFun n σ := ((flaggedSurfacesToSurfaces T).map α β).degree_toFun n σ.1

theorem thickForget_thickFlagClass {x : FlaggedFamily T α.1 β.1 n (Fin (n + 1))}
    (hx : x.surface.IsThick) :
    (thickForget T α β).toFun n (thickFlagClass x hx) = thickClass x.surface hx x.orientation :=
  Subtype.ext (flaggedSurfacesToSurfaces_cls x)

section Base

variable {α β : OpenClosedBoundary L} {Y : SurfaceFamily α β 0}

theorem SurfaceFamily.IsThick.trivialFibrations_teichmullerLift (hY : Y.IsThick) :
    SSet.trivialFibrations (toUnit Y.teichmullerLift.V) :=
  trivialFibrations_toUnit_uliftFunctor hY.trivialFibrations_teichmuller

/-- The nerve of the poset of filling systems has the homology of a point. -/
theorem SurfaceFamily.isHomologyIso_fillings (K : Type u) [Field K] (Y : SurfaceFamily α β 0) :
    IsHomologyIso (boundary K 0 (ofSSet Y.fillingsAction.V)) (boundary K 0 (ofSSet (𝟙_ SSet.{u})))
      ((homOfSSet (toUnit Y.fillingsAction.V)).mapChains K 0) := by
  obtain ⟨d, κ, hκ⟩ := Y.exists_isCutSystem
  have : Nonempty (ULift.{u} Y.Fillings) :=
    ⟨⟨_, (isFilling_iff default).2 (hκ.isFillingSystem _)⟩⟩
  exact isHomologyIso_nerve K (Y.isAcyclicSet_fillings K
    { Equiv.ulift with map_rel_iff' := Iff.rfl })

end Base

variable (hT : T.IsSmooth) (K : Type u) [Field K]

include hT in
/-- **Filling systems on thick surfaces** do not change the homology of the moduli. -/
theorem isHomologyIso_thickForget [CharZero K] (d : ℤ) :
    IsHomologyIso (boundary K d (thickFlags T α β)) (boundary K d (thickSurfaces T α β))
      ((thickForget T α β).mapChains K d) := by
  let o : ∀ i : ThickType α.1 β.1, T.Or i.surface := fun i => (hT.nonempty i.surface).some
  have hst {i : ThickType α.1 β.1} {n : ℕ} (x : i.surface.teichmullerLift.V _⦋n⦌) :
      {g | (i.surface.teichmullerLift.ρ g).app (op ⦋n⦌) x = x}.Finite :=
    (finite_setOf_app_eq x.down).subset fun g hg => congrArg ULift.down hg
  refine (coverThickFlags hT o).isHomologyIso (coverThickSurfaces hT o)
    (fun i => { hom := fst _ _, comm := fun g => tensorHom_fst _ _ }) (thickForget T α β)
    (fun i n x => ?_) (fun i n x => (hst x.1).subset fun g hg => congrArg Prod.fst hg)
    (fun i n => hst) fun i => isHomologyIso_fst K
      i.isThick_surface.trivialFibrations_teichmullerLift (i.surface.isHomologyIso_fillings K)
  obtain ⟨⟨x⟩, A⟩ := x
  induction x using Quotient.inductionOn with
  | h J => exact thickForget_thickFlagClass (i.isThick_surface.family J)

end StatementNotions.OpenModuli

end
