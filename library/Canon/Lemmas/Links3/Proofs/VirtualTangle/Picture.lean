/-
Pictures of tangle diagrams put side by side.
-/
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Operations
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Picture

/-!
# Pictures of diagrams side by side

The proofs draw a tangle diagram in space, with a path for each of its arcs, and put two such
pictures side by side. The result is a picture of the official juxtaposition of the two diagrams.

## Main results

* `Published3.Links.VirtualTangleCode.path_juxtapose`
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan Set
open Canon.UnorientedVirtualTangleDiagram (Picture juxtaposeEquiv)

variable {b b' : ℕ} {T : Canon.UnorientedVirtualTangleDiagram b}
  {S : Canon.UnorientedVirtualTangleDiagram b'} {A A' dbl : Set (EuclideanSpace ℝ (Fin 3))}

/-- The path of a picture that starts at a given end or dart of the official diagram. -/
def path (P : T.Picture A dbl) (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) b) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  P.arc ((slotEquiv _ b).symm x)

/-- The paths of a picture run along the arcs of the official diagram. -/
theorem path_pair (P : T.Picture A dbl) (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : path P ((ofCode T).arcs.pair x) t = path P x (1 - t) :=
  (congrArg (P.arc · t) ((slotEquiv _ b).symm_apply_apply _)).trans (P.arc_edge _ t ht)

/-- **Pictures side by side.** The paths of the picture run along the arcs of the official
juxtaposition, and they are those of the two pictures. -/
theorem path_juxtapose (P : T.Picture A dbl) (Q : S.Picture A' dbl)
    (h : ∀ x y, P.pos (.inl x) ≠ Q.pos (.inl y)) :
    (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, path (P.juxtapose Q h)
      (((ofCode T).juxtapose (ofCode S)).arcs.pair x) t = path (P.juxtapose Q h) x (1 - t)) ∧
    (∀ x, path (P.juxtapose Q h) (juxtaposeEnd _ _ b b' (.inl x)) = path P x) ∧
    ∀ x, path (P.juxtapose Q h) (juxtaposeEnd _ _ b b' (.inr x)) = path Q x := by
  have hp : ((ofCode T).juxtapose (ofCode S)).arcs = (ofCode (T.juxtapose S)).arcs :=
    (eq_of_heq (VirtualTangleDiagram.mk.inj (ofCode_juxtapose T S)).2.1).symm
  have hu (u) : (slotEquiv _ (b + b')).symm (juxtaposeEnd T.numCrossings S.numCrossings b b' u) =
      juxtaposeEquiv _ _ b b' (Sum.map (slotEquiv _ b).symm (slotEquiv _ b').symm u) := by
    rcases u with (_ | _) | (_ | _) <;> rfl
  have harc (u) : path (P.juxtapose Q h) (juxtaposeEnd _ _ b b' u) =
      Sum.elim P.arc Q.arc (Sum.map (slotEquiv _ b).symm (slotEquiv _ b').symm u) :=
    (congrArg (P.juxtapose Q h).arc (hu u)).trans
      (congrArg (Sum.elim P.arc Q.arc) ((juxtaposeEquiv _ _ b b').symm_apply_apply _))
  exact ⟨fun x t ht => (congrArg (fun A : ArcDiagram _ _ _ => path (P.juxtapose Q h) (A.pair x) t)
    hp).trans (path_pair (P.juxtapose Q h) x ht), fun x => harc (.inl x), fun x => harc (.inr x)⟩

end Published3.Links.VirtualTangleCode
