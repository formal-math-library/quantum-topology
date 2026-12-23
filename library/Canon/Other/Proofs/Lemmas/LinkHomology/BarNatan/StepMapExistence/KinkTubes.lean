import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.KinkSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.TubeEnds

/-!
# The death of the loop of a curl

Turned upside down, a renaming along points beside a birth is the death of the new circle and the
renaming back, spanned by the pairs of points turned round. By the four tube relation a merge less
the correction by a death is that death below the handle on the dying circle less the tube to the
curve.

## Main results

* `Canon.BarNatan.UndottedCob.merge_sub_cap_split_merge`;
* `Canon.LinkHomology.relabel_comp_cap`, `Canon.LinkHomology.relabel_comp_merge_sub`.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open Sum

variable {n : ℕ}

/-- A death, a split at a curve and the merge back are the death and a handle on that curve. -/
theorem capOff_comp_splitAt_comp_mergeAt (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    (capOff S Unit).comp ((splitAt S x).comp (mergeAt S x)) =
      (capOff S Unit).addTube (Sum.elim (inl ∘ inl) (inr ∘ inr) x)
        (Sum.elim (inl ∘ inl) (inr ∘ inr) x) := by
  rw [splitAt_comp_mergeAt, comp_addTube (capOff S Unit)
    (a' := Sum.elim (inl ∘ inl) (inr ∘ inr) x) (b' := Sum.elim (inl ∘ inl) (inr ∘ inr) x),
    Cobordism.comp_id]
  all_goals rcases x with c | i
  exacts [(joined_lower _ (sameComponent_capOff S Unit c)).symm, joined_upper _
      (sameComponent_self _ _),
    (joined_lower _ (sameComponent_capOff S Unit c)).symm, joined_upper _ (sameComponent_self _ _)]

variable {A U T : Smoothing n} (θ : A.Circle ≃ (U.addCircles Unit).Circle)
  (hθ : (U.addCircles Unit).matching = A.matching) (δ : U.Circle ≃ T.Circle)
  (hδ : T.matching = U.matching)

/-- A tube below a death passes renamings before and after. -/
theorem relabel_comp_capOff_tube_comp_relabel (a b : (U.addCircles Unit).Circle) :
    ((relabel θ hθ).comp ((capOff U Unit).addTube (inl a) (inl b))).comp (relabel δ hδ) =
      ((Cobordism.id A).addTube (inl (θ.symm a)) (inl (θ.symm b))).comp
        (((relabel θ hθ).comp (capOff U Unit)).comp (relabel δ hδ)) := by
  have hlow : ∀ a, SameComponent (relabel θ hθ).components
      (inl (θ.symm a) : Atom A (U.addCircles Unit)) (inr (inl a)) := fun a =>
    ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_add.2
      (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ (θ.symm a))))),
      by simp [cylinder, atomMap], by simp [cylinder, atomMap]⟩
  rw [comp_addTube (g := capOff U Unit) (relabel θ hθ) (a := inl a) (b := inl b)
      (a' := inl (θ.symm a)) (b' := inl (θ.symm b))
      (joined_lower _ (hlow a).symm) (joined_lower _ (hlow b).symm),
    addTube_comp_relabel, addTube_comp _ (a' := inl (θ.symm a)) (b' := inl (θ.symm b))
      (joined_lower _ (sameComponent_self _ _)) (joined_lower _ (sameComponent_self _ _)),
    Cobordism.id_comp]
  rfl

end Canon.BarNatan.Cobordism

namespace Canon.BarNatan.UndottedCob

open Cobordism Sum CategoryTheory

variable {n : ℕ} {k : Type*} [CommRing k] (S : Smoothing n) (x : S.Circle ⊕ Fin n)

/-- By the four tube relation a merge less the correction by a death is a death below a handle on
the dying circle less the merge. -/
theorem merge_sub_cap_split_merge :
    merge k S x - cap k S ≫ split k S x ≫ merge k S x =
      ofCobordism (X := (⟨S.addCircles Unit⟩ : UndottedCob k n)) (Y := ⟨S⟩)
          ((capOff S Unit).addTube (inl (inr ())) (inl (inr ())))
          (isUndotted_addTube (isUndotted_capOff S Unit) _ _) - merge k S x := by
  let top : Atom (S.addCircles Unit) S := inl (inr ())
  let lo : Atom (S.addCircles Unit) S := Sum.elim (inl ∘ inl) (inr ∘ inr) x
  rw [sub_eq_sub_iff_add_eq_add, ofCobordism_comp, ofCobordism_comp]
  refine Subtype.ext ?_
  show localClass _ _ + localClass _ _ = localClass _ _ + localClass _ _
  rw [capOff_comp_splitAt_comp_mergeAt]
  have h := localClass_four_tube (k := k) (capOff S Unit) top top lo lo
  rw [addTube_comm top lo] at h
  exact h.symm

end Canon.BarNatan.UndottedCob

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
  {B : Finset (Fin D.numCrossings)} {U A : Finset (Fin D'.numCrossings)}
  (ε : (stateSmoothing hD B).Circle ≃ (stateSmoothing hD' U).Circle)
  (hε : ∀ p, ε (closedCircleOf hD B p) = closedCircleOf hD' U (φ p))
  (hm : (stateSmoothing hD' U).matching = (stateSmoothing hD B).matching)
  (ψ : (stateSmoothing hD' A).Circle ≃ (stateSmoothing hD' U).Circle ⊕ Unit)
  (hψm : ((stateSmoothing hD' U).addCircles Unit).matching = (stateSmoothing hD' A).matching)
  (small : MarkedPoint D'.toUnorientedDiagram)
  (hsmall : ψ (closedCircleOf hD' A small) = inr ())
  (hψ : ∀ q, closedCircleOf hD' A q ≠ closedCircleOf hD' A small →
    ψ (closedCircleOf hD' A q) = inl (closedCircleOf hD' U q))
  (hoff : ∀ p, markedCircle (φ p) A ≠ markedCircle small A)

include hε hψ hoff in
/-- The death of a circle and a renaming back are the surface of the points turned round. -/
theorem relabel_comp_cap :
    ((UndottedCob.relabelIso (k := k)
          (T := (stateSmoothing hD' U).addCircles Unit) ψ hψm).hom ≫ UndottedCob.cap k _) ≫
        (UndottedCob.relabelIso (k := k) ε hm).inv =
      pointSurface k hD' hD A B fun q p => q = φ p := by
  classical
  have key := congrArg Cobordism.flip
    (relabel_comp_cupOn_comp_relabel_eq_spanned hD hD' ε hε hm ψ hψm small hψ hoff)
  rw [Cobordism.flip_comp, Cobordism.flip_comp, Cobordism.flip_relabel, Cobordism.flip_relabel,
    Cobordism.flip_flip, Cobordism.flip_spanned, ← Cobordism.assoc] at key
  have h₁ := (UndottedCob.isUndotted_relabel (S := stateSmoothing hD' A)
    (T := (stateSmoothing hD' U).addCircles Unit) ψ hψm).comp
    (Cobordism.isUndotted_capOff (stateSmoothing hD' U) Unit)
  refine ((congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _)
    (Cobordism.isUndotted_capOff _ _))).trans
    (UndottedCob.ofCobordism_comp _ _ h₁ (UndottedCob.isUndotted_relabel _ _))).trans ?_
  refine (pointSurface_eq_ofCobordism k hD' hD _ _ (congrArg Cobordism.components ?_)).symm
  refine Eq.trans ?_ key.symm
  refine congrArg₂ Cobordism.spanned (funext fun C => funext fun X => propext ?_)
    (funext fun a => ?_)
  · exact ⟨fun ⟨q, p, e, hC, hX⟩ => ⟨p, q, e, hX, hC⟩, fun ⟨p, q, e, hX, hC⟩ => ⟨q, p, e, hC, hX⟩⟩
  · rcases a with a | a | a <;> simp
    exact Finset.filter_empty _

include hε hsmall hψ hoff in
/-- A merge less the correction by a death, between renamings, is the surface of the points
turned round below the handle on the dying circle less the tube to the curve. -/
theorem relabel_comp_merge_sub (p₁ : MarkedPoint D.toUnorientedDiagram) :
    ((UndottedCob.relabelIso (k := k)
          (T := (stateSmoothing hD' U).addCircles Unit) ψ hψm).hom ≫
        (UndottedCob.merge k _ (inl (closedCircleOf hD' U (φ p₁))) -
          UndottedCob.cap k _ ≫ UndottedCob.split k _ (inl (closedCircleOf hD' U (φ p₁))) ≫
            UndottedCob.merge k _ (inl (closedCircleOf hD' U (φ p₁))))) ≫
        (UndottedCob.relabelIso (k := k) ε hm).inv =
      (tubeEnd k hD' A small small - tubeEnd k hD' A small (φ p₁)) ≫
        pointSurface k hD' hD A B fun q p => q = φ p := by
  classical
  let V := (stateSmoothing hD' U).addCircles Unit
  have hpass : ∀ (a b : V.Circle) (p q : MarkedPoint D'.toUnorientedDiagram),
      ψ (closedCircleOf hD' A p) = a → ψ (closedCircleOf hD' A q) = b →
      ((UndottedCob.relabelIso (k := k) (T := V) ψ hψm).hom ≫
          UndottedCob.ofCobordism (X := (⟨V⟩ : UndottedCob k 0))
            (Y := ⟨stateSmoothing hD' U⟩)
            ((Cobordism.capOff _ Unit).addTube (inl a) (inl b))
            (Cobordism.isUndotted_addTube (Cobordism.isUndotted_capOff _ Unit) _ _)) ≫
          (UndottedCob.relabelIso (k := k) ε hm).inv =
        tubeEnd k hD' A p q ≫ pointSurface k hD' hD A B fun q p => q = φ p := by
    rintro a b p q rfl rfl
    have h₀ := Cobordism.isUndotted_capOff (stateSmoothing hD' U) Unit
    have h₁ := (UndottedCob.isUndotted_relabel (T := V) ψ hψm).comp h₀
    rw [← relabel_comp_cap k hD hD' ε hε hm ψ hψm small hψ hoff]
    unfold tubeEnd UndottedCob.cap
    refine ((congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _)
      (Cobordism.isUndotted_addTube h₀ _ _))).trans (UndottedCob.ofCobordism_comp _ _
        ((UndottedCob.isUndotted_relabel _ _).comp (Cobordism.isUndotted_addTube h₀ _ _))
        (UndottedCob.isUndotted_relabel _ _))).trans ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _
        (UndottedCob.isUndotted_relabel _ _) h₀)).trans (UndottedCob.ofCobordism_comp _ _ h₁
        (UndottedCob.isUndotted_relabel _ _)))).trans (UndottedCob.ofCobordism_comp _ _
          (Cobordism.isUndotted_addTube (Cobordism.isUndotted_id _) _ _)
          (h₁.comp (UndottedCob.isUndotted_relabel _ _)))).symm
    refine Subtype.ext (congrArg (localClass _) ?_)
    refine (Cobordism.relabel_comp_capOff_tube_comp_relabel ψ hψm ε.symm hm.symm _ _).trans ?_
    rw [ψ.symm_apply_apply, ψ.symm_apply_apply]
    rfl
  rw [UndottedCob.merge_sub_cap_split_merge, Preadditive.comp_sub, Preadditive.sub_comp,
    Preadditive.sub_comp, tubeEnd_comm A small (φ p₁)]
  exact congrArg₂ (· - ·) (hpass _ _ small small hsmall hsmall)
    (hpass _ _ (φ p₁) small
      (hψ _ fun e => hoff p₁ ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 e)) hsmall)

end Canon.LinkHomology

end
