import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SaddleDisc
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.TriangleRows

/-!
# The death of a small circle followed by a saddle

Turned upside down, a renaming, a saddle and the birth of a small circle are the death of that
circle, the saddle and the renaming back. So these span the same links turned round. A place on
the small circle of a triangle also lies in both ends of the other saddle of its square on the
path of a place off it.

## Main results

* `Canon.LinkHomology.cap_comp_saddle_comp_relabel`;
* `Canon.LinkHomology.relabelIso_inv_eq_pointSurface`;
* `Canon.UnorientedVirtualTangleDiagram.IsTriangleMove.exists_off_small_empty`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.IsTriangleMove

open BarNatan CategoryTheory Triangle

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {F : D.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool}
  (hm : IsTriangleMove ε o o' v base v' base' F ρ)

include hm

/-- A place on the small circle is on the paths of a place off it in both ends of the saddle out
of the state that opens neither corner. -/
theorem exists_off_small_empty (x : D.Place) :
    ∃ x', ¬D.localSetoid o (triangleState v base false (false, true))
        (cornerPlace ε v base (0, 0)) x' ∧
      D.localSetoid o (triangleState v base false (true, false)) x x' ∧
      D.localSetoid o (triangleState v base false (false, false)) x x' :=
  hm.exists_off_small_of hm.isCuts.2.1 (by decide) x

end Canon.UnorientedVirtualTangleDiagram.IsTriangleMove

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
  {B : Finset (Fin D.numCrossings)} {S U A : Finset (Fin D'.numCrossings)}

/-- The inverse of a renaming along points is the surface of the pairs turned round. -/
theorem relabelIso_inv_eq_pointSurface
    (ε : (stateSmoothing hD B).Circle ≃ (stateSmoothing hD' S).Circle)
    (hε : ∀ p, ε (closedCircleOf hD B p) = closedCircleOf hD' S (φ p))
    (hm : (stateSmoothing hD' S).matching = (stateSmoothing hD B).matching) :
    (UndottedCob.relabelIso (k := k) ε hm).inv =
      pointSurface k hD' hD S B fun q p => q = φ p := by
  classical
  unfold pointSurface
  show UndottedCob.ofCobordism (Cobordism.relabel ε.symm hm.symm)
    (UndottedCob.isUndotted_relabel _ _) = UndottedCob.ofCobordism _ _
  congr 1
  refine (Cobordism.spanned_eq_relabel _ ε.symm hm.symm (fun C X => ⟨?_, ?_⟩) _ fun a => ?_).symm
  · rintro ⟨_, p, rfl, rfl, rfl⟩
    exact (Equiv.symm_apply_eq _).2 (hε p).symm
  · intro h
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD X
    exact ⟨φ p, p, rfl, (hε p).symm.trans ((Equiv.symm_apply_eq _).1 h).symm, rfl⟩
  · rcases a with a | a | a <;> simp
    exact Finset.filter_empty _

/-- The death of a small circle, an edge and a renaming back along points span the points linked
across the edge away from that circle, with a disc on it. -/
theorem cap_comp_saddle_comp_relabel (h : U ⋖ S)
    (ε : (stateSmoothing hD B).Circle ≃ (stateSmoothing hD' S).Circle)
    (hε : ∀ p, ε (closedCircleOf hD B p) = closedCircleOf hD' S (φ p))
    (hm : (stateSmoothing hD' S).matching = (stateSmoothing hD B).matching)
    (ψ : (stateSmoothing hD' A).Circle ≃ (stateSmoothing hD' U).Circle ⊕ Unit)
    (hψm : ((stateSmoothing hD' U).addCircles Unit).matching =
      (stateSmoothing hD' A).matching)
    (small : MarkedPoint D'.toUnorientedDiagram)
    (hψ : ∀ q, closedCircleOf hD' A q ≠ closedCircleOf hD' A small →
      ψ (closedCircleOf hD' A q) = inl (closedCircleOf hD' U q))
    (hcover : ∀ q, ∃ q', markedCircle q' A ≠ markedCircle small A ∧
      markedCircle q' S = markedCircle q S ∧ markedCircle q' U = markedCircle q U) :
    (UndottedCob.relabelIso (k := k)
        (T := (stateSmoothing hD' U).addCircles Unit) ψ hψm).hom ≫ UndottedCob.cap k _ ≫
      UndottedCob.ofCobordism (stateSaddle hD' h) (isUndotted_stateSaddle hD' h) ≫
        (UndottedCob.relabelIso (k := k) ε hm).inv =
      pointSurface k hD' hD A B fun q p => markedCircle (φ p) S = markedCircle q S ∧
        markedCircle q A ≠ markedCircle small A := by
  classical
  have hflip : Cobordism.spanned (fun C X => ∃ p q, p = q ∧ closedCircleOf hD' S p = C ∧
      closedCircleOf hD' U q = X) (fun _ => 0) = (stateSaddle hD' h).flip := by
    have e : Cobordism.spanned (fun C X => ∃ p q, p = q ∧ closedCircleOf hD' U p = C ∧
        closedCircleOf hD' S q = X) (fun _ => 0) = stateSaddle hD' h :=
      Cobordism.ext (Eq.trans (congrArg (fun H => (Cobordism.spanned _ H).components)
        (funext fun a => by rcases a with a | a | a <;> rfl))
        (spanned_components_stateSaddle hD' h))
    rw [← e, Cobordism.flip_spanned]
    refine congrArg (fun L => Cobordism.spanned L fun _ => 0)
      (funext fun C => funext fun X => propext ?_)
    exact ⟨fun ⟨p, q, e, hp, hq⟩ => ⟨q, p, e.symm, hq, hp⟩,
      fun ⟨p, q, e, hp, hq⟩ => ⟨q, p, e.symm, hq, hp⟩⟩
  have key := congrArg Cobordism.flip (relabel_comp_comp_cupOn_eq_spanned hD hD'
    (stateSaddle hD' h).flip hflip ε hε hm ψ hψm small hψ hcover)
  rw [Cobordism.flip_comp, Cobordism.flip_comp, Cobordism.flip_comp, Cobordism.flip_relabel,
    Cobordism.flip_relabel, Cobordism.flip_flip, Cobordism.flip_flip,
    Cobordism.flip_spanned] at key
  have h₁ := (isUndotted_stateSaddle hD' h).comp
    (UndottedCob.isUndotted_relabel ε.symm hm.symm)
  have h₂ := (Cobordism.isUndotted_capOff (stateSmoothing hD' U) Unit).comp h₁
  refine Eq.trans ?_ (pointSurface_eq_ofCobordism k hD' hD _
    ((UndottedCob.isUndotted_relabel ψ hψm).comp h₂) (congrArg Cobordism.components ?_)).symm
  · exact ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (UndottedCob.ofCobordism_comp _ _
      (isUndotted_stateSaddle hD' h) (UndottedCob.isUndotted_relabel _ _))).trans
      (UndottedCob.ofCobordism_comp _ _ (Cobordism.isUndotted_capOff _ _) h₁)))).trans
      (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _) h₂)
  refine Eq.trans ?_ key.symm
  refine congrArg₂ Cobordism.spanned (funext fun C => funext fun X => propext ?_)
    (funext fun a => ?_)
  · exact ⟨fun ⟨q, p, e, hC, hX⟩ => ⟨p, q, e, hX, hC⟩, fun ⟨p, q, e, hX, hC⟩ => ⟨q, p, e, hC, hX⟩⟩
  · rcases a with a | a | a <;> simp
    exact Finset.filter_empty _

end Canon.LinkHomology
