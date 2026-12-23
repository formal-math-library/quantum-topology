import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CutSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps

/-!
# An unchanged piece, read along the equality

Where a piece does not change, its states and points are read along the equality of the pieces,
and the identity there has the renaming cylinders of equal states as its entries.

## Main definitions

* `Canon.VirtualTangleDiagram.castState`, `Canon.VirtualTangleDiagram.castSpot`.

## Main results

* `Canon.VirtualTangleDiagram.homEntry_eqToHom`.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram

variable {n : ℕ} {P Q : VirtualTangleDiagram n}

/-- A state of a piece as one of an equal piece. -/
def castState (h : P = Q) (B : Finset (Fin P.numCrossings)) : Finset (Fin Q.numCrossings) :=
  B.map (finCongr (congrArg (fun T : VirtualTangleDiagram n => T.numCrossings) h)).toEmbedding

/-- A point of a piece as one of an equal piece. -/
def castSpot (h : P = Q) (q : Q.Spot) : P.Spot :=
  cast (by rw [h]) q

theorem castState_self (B : Finset (Fin P.numCrossings)) : castState (rfl : P = P) B = B :=
  Finset.map_refl

theorem mem_castState (h : P = Q) {B : Finset (Fin P.numCrossings)} {x : Fin P.numCrossings} :
    finCongr (congrArg (fun T : VirtualTangleDiagram n => T.numCrossings) h) x ∈ castState h B ↔
      x ∈ B :=
  Finset.mem_map' _

/-- The identity of an unchanged piece vanishes off equal states and is their renaming cylinder
there, which keeps the component through each point; turned round, it is the inverse renaming. -/
theorem homEntry_eqToHom {R : Type} [CommRing R] (h : P = Q) (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (hb : P.bracket R hP = Q.bracket R hQ) (a : Σ s, ((P.bracket R hP).X s).ι)
    (b : Σ s, ((Q.bracket R hQ).X s).ι) :
    (summandState b ≠ castState h (summandState a) →
      HomologicalComplex.homEntry (eqToHom hb) a b = 0) ∧
    (summandState b = castState h (summandState a) →
      ∃ (θ : (stateSmoothing hP (summandState a)).Circle ≃
          (stateSmoothing hQ (summandState b)).Circle)
        (hm : (stateSmoothing hQ (summandState b)).matching =
          (stateSmoothing hP (summandState a)).matching),
        (∀ q, Smoothing.Component.map θ hm (stateComponent hP (summandState a) (castSpot h q)) =
          stateComponent hQ (summandState b) q) ∧
        HomologicalComplex.homEntry (eqToHom hb) a b =
          (UndottedCob.relabelIso θ hm).hom ∧
        HomologicalComplex.homEntry (eqToHom hb.symm) b a =
          (UndottedCob.relabelIso θ hm).inv) := by
  subst h
  have hid : eqToHom hb = 𝟙 (P.bracket R hP) := eqToHom_refl _ _
  rw [hid, castState_self]
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · exact (Functor.homEntry_id (K := fun _ : Fin 1 => P.bracket R hP) 0 a b).trans
      (Functor.identityEntry_of_ne 0 fun e => hne (by rw [e]))
  · obtain rfl : b = a := summandState_injective heq
    refine ⟨Equiv.refl _, rfl, fun q => ?_, ?_, ?_⟩
    · show Smoothing.Component.map _ _ (stateComponent hP (summandState b) q) =
        stateComponent hP (summandState b) q
      generalize stateComponent hP (summandState b) q = κ
      induction κ using Quot.ind with
      | mk z => rcases z with z | z <;> rfl
    all_goals
      refine (Functor.homEntry_id (K := fun _ : Fin 1 => P.bracket R hP) 0 b b).trans
        ((Functor.identityEntry_self (K := fun _ : Fin 1 => P.bracket R hP) 0 b).trans ?_)
      exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _).symm)

end Canon.VirtualTangleDiagram

end
