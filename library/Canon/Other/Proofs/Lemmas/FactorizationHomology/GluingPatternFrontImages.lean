import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternStraightHom

/-!
# The loop of two discs round a handle

The shadow is an equivalence of fundamental groupoids, so every class of loops at a standard family
of points is, between the canonical classes, the shadow of exactly one class of motions of the
standard discs. The loop of the first of two points round a handle so gives the loop of the
standard pair.

## Main definitions

* `Canon.GluingPattern.standardLift`: the motion of the standard discs over a loop of points.
* `Canon.GluingPattern.discFrontLoop`: the loop of the standard pair.

## Main results

* `Canon.GluingPattern.map_shadow_standardLift`, `Canon.GluingPattern.eq_standardLift`
* `Canon.GluingPattern.map_shadow_discFrontLoop`: the shadow of the loop of the pair.
-/

open CategoryTheory Set Topology Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ModuleCocone (standard)

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

private theorem conj_comp_cancel {C : Type*} [Category* C] {X W : C} (a : X ⟶ W) [IsIso a]
    (g : W ⟶ W) : (a ≫ g ≫ inv a) ≫ a = a ≫ g := by
  simp

/-- The class of motions of the standard discs over a class of loops at the standard family. -/
def standardLift (L : (FundamentalGroupoid.mk (P.standardFamily (1 : Equiv.Perm (Fin r))) :
      FundamentalGroupoid (P.PointFamily r)) ⟶ ⟨P.standardFamily 1⟩) :
    standard P.frontDisc r ⟶ standard P.frontDisc r :=
  (FundamentalGroupoid.map (P.shadow r)).preimage
    (show FundamentalGroupoid.mk (P.shadow r (standard P.frontDisc r).as) ⟶
        FundamentalGroupoid.mk (P.shadow r (standard P.frontDisc r).as) from
      P.canonicalHom _ (P.order_shadow_standard r) ≫ L ≫
        inv (P.canonicalHom _ (P.order_shadow_standard r)))

/-- The shadow of the lift is the loop. -/
theorem map_shadow_standardLift
    (L : (FundamentalGroupoid.mk (P.standardFamily (1 : Equiv.Perm (Fin r))) :
      FundamentalGroupoid (P.PointFamily r)) ⟶ ⟨P.standardFamily 1⟩) :
    (FundamentalGroupoid.map (P.shadow r)).map (P.standardLift L) ≫
        P.canonicalHom _ (P.order_shadow_standard r) =
      P.canonicalHom _ (P.order_shadow_standard r) ≫ L := by
  exact (congrArg (· ≫ _) ((FundamentalGroupoid.map (P.shadow r)).map_preimage _)).trans
    (conj_comp_cancel (X := FundamentalGroupoid.mk (P.shadow r (standard P.frontDisc r).as))
      (P.canonicalHom _ (P.order_shadow_standard r)) L)

/-- The lift is the only class with that shadow. -/
theorem eq_standardLift
    {L : (FundamentalGroupoid.mk (P.standardFamily (1 : Equiv.Perm (Fin r))) :
      FundamentalGroupoid (P.PointFamily r)) ⟶ ⟨P.standardFamily 1⟩}
    (q : standard P.frontDisc r ⟶ standard P.frontDisc r)
    (h : (FundamentalGroupoid.map (P.shadow r)).map q ≫
        P.canonicalHom _ (P.order_shadow_standard r) =
      P.canonicalHom _ (P.order_shadow_standard r) ≫ L) : q = P.standardLift L :=
  (FundamentalGroupoid.map (P.shadow r)).map_injective
    ((cancel_mono (P.canonicalHom _ (P.order_shadow_standard r))).1
      (h.trans (P.map_shadow_standardLift L).symm))

/-- The loop of the standard pair of discs over the loop of the first point round a handle. -/
def discFrontLoop (a : Fin n) : standard P.frontDisc 2 ⟶ standard P.frontDisc 2 :=
  P.standardLift (pathHom (P.frontLoop a 1))

/-- The shadow of the loop of discs is the loop of the first point. -/
theorem map_shadow_discFrontLoop (a : Fin n) :
    (FundamentalGroupoid.map (P.shadow 2)).map (P.discFrontLoop a) ≫
        P.canonicalHom _ (P.order_shadow_standard 2) =
      P.canonicalHom _ (P.order_shadow_standard 2) ≫ pathHom (P.frontLoop a 1) :=
  P.map_shadow_standardLift _

end Canon.GluingPattern

end
