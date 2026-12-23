import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CutSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.NewCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification

/-!
# Renamings followed by one new circle

A renaming along points followed by the birth of a circle off all their images spans the pairs of
points; a punctured torus there is the same with a handle on that circle, and a split the same
with one further link.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open Sum

variable {n : ℕ} {S U A : Smoothing n} (ε : S.Circle ≃ U.Circle) (hm : U.matching = S.matching)
  (θ : (U.addCircles Unit).Circle ≃ A.Circle) (hθ : A.matching = (U.addCircles Unit).matching)

/-- A handle on a new circle passes renamings before and after. -/
theorem relabel_comp_torus_comp_relabel :
    ((relabel ε hm).comp ((cupOn U Unit).addTube (inr (inl (inr ()))) (inr (inl (inr ()))))).comp
        (relabel θ hθ) =
      (((relabel ε hm).comp (cupOn U Unit)).comp (relabel θ hθ)).addTube
        (inr (inl (θ (inr ())))) (inr (inl (θ (inr ())))) := by
  exact (congrArg (fun f => f.comp (relabel θ hθ))
    (comp_addTube (g := cupOn U Unit) (relabel ε hm) (a := inr (inl (inr ())))
      (b := inr (inl (inr ()))) (a' := inr (inl (inr ()))) (b' := inr (inl (inr ())))
      (joined_upper _ (sameComponent_self _ _)) (joined_upper _ (sameComponent_self _ _)))).trans
    (addTube_comp_relabel _ _ _ _ _)

/-- A split passes renamings before and after as a tube from the renamed circle. -/
theorem relabel_comp_splitAt_comp_relabel (C : S.Circle) :
    ((relabel ε hm).comp (splitAt U (inl (ε C)))).comp (relabel θ hθ) =
      (((relabel ε hm).comp (cupOn U Unit)).comp (relabel θ hθ)).addTube
        (inl C) (inr (inl (θ (inr ())))) := by
  have hlow : SameComponent (relabel ε hm).components (inl C : Atom S U) (inr (inl (ε C))) :=
    ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_add.2
      (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ C)))),
      by simp [cylinder, atomMap], by simp [cylinder, atomMap]⟩
  show ((relabel ε hm).comp ((cupOn U Unit).addTube (inl (ε C)) (inr (inl (inr ()))))).comp _ = _
  exact (congrArg (fun f => f.comp (relabel θ hθ))
    (comp_addTube (g := cupOn U Unit) (relabel ε hm) (a := inl (ε C))
      (b := inr (inl (inr ()))) (a' := inl C) (b' := inr (inl (inr ())))
      (joined_lower _ hlow.symm) (joined_upper _ (sameComponent_self _ _)))).trans
    (addTube_comp_relabel _ _ _ _ _)

end Canon.BarNatan.Cobordism

namespace Canon.BarNatan.UndottedCob

open Cobordism Sum CategoryTheory

variable {n : ℕ} {k : Type*} [CommRing k] (S : Smoothing n) (x : S.Circle ⊕ Fin n)

/-- By the four tube relation the punctured torus less the split is the split less a birth beside
a handle. -/
theorem torus_sub_split :
    ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨S.addCircles Unit⟩)
          ((cupOn S Unit).addTube (inr (inl (inr ()))) (inr (inl (inr ()))))
          (isUndotted_addTube (isUndotted_cupOn S Unit) _ _) - split k S x =
      split k S x - split k S x ≫ merge k S x ≫ cup k S := by
  let W := cupOn S Unit
  let top : Atom S (S.addCircles Unit) := inr (inl (inr ()))
  let lo : Atom S (S.addCircles Unit) := Sum.map id inr x
  have hhandle : (splitAt S x).comp ((mergeAt S x).comp W) = W.addTube lo lo := by
    rw [← Cobordism.assoc, splitAt_comp_mergeAt,
      addTube_comp W (a' := lo) (b' := lo), Cobordism.id_comp]
    all_goals rcases x with c | i <;> exact joined_lower _ (sameComponent_self _ _)
  rw [sub_eq_sub_iff_add_eq_add, ofCobordism_comp, ofCobordism_comp]
  refine Subtype.ext ?_
  show localClass _ _ + localClass _ _ = localClass _ _ + localClass _ _
  rw [hhandle]
  have h := localClass_four_tube (k := k) W top top lo lo
  rw [addTube_comm top lo] at h
  exact h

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
/-- The renamed product and a disc on the new circle are spanned by the pairs of points. -/
theorem relabel_comp_cupOn_comp_relabel_eq_spanned :
    ((Cobordism.relabel ε hm).comp (Cobordism.cupOn _ Unit)).comp
        (Cobordism.relabel (S := (stateSmoothing hD' U).addCircles Unit) ψ.symm hψm.symm) =
      Cobordism.spanned (fun C X => ∃ p q, q = φ p ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hD' A q = X) fun _ => 0 := by
  classical
  have hid : Cobordism.spanned (Eq : (stateSmoothing hD' U).Circle → _ → Prop) (fun _ => 0) =
      Cobordism.id (stateSmoothing hD' U) :=
    (Cobordism.spanned_eq_relabel _ (Equiv.refl _) rfl (fun _ _ => Iff.rfl) _ fun _ => rfl).trans
      (Cobordism.relabel_refl _)
  refine Cobordism.ext (Eq.symm ?_)
  rw [Cobordism.spanned_components_extend Eq _ ε.symm (ψ.symm ∘ inl)
    (ψ.symm.injective.comp inl_injective) (fun C X => ?_)]
  · conv_rhs => rw [← Cobordism.comp_id (Cobordism.relabel ε hm),
      Cobordism.relabel_comp_cupOn_relabel_components]
    congr 1
    · exact congrArg (fun f => Multiset.map _ f) (congrArg Cobordism.components hid)
    · have hX : ({X | X ∉ Set.range (ψ.symm ∘ inl)} :
          Finset (stateSmoothing hD' A).Circle) =
          (Finset.univ : Finset Unit).map
            (Function.Embedding.inr.trans ψ.symm.toEmbedding) := by
        ext X
        obtain ⟨z, rfl⟩ := ψ.symm.surjective X
        rcases z with z | z <;> simp
      rw [hX, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun c _ => rfl
  · constructor
    · rintro ⟨p, _, rfl, rfl, rfl⟩
      refine ⟨_, _, ε.symm_apply_apply _, (Equiv.symm_apply_eq _).2 (hψ _ fun e =>
        hoff p ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 e)).symm, hε p⟩
    · rintro ⟨C', _, rfl, rfl, rfl⟩
      obtain ⟨p, hp⟩ := closedCircleOf_surjective hD (ε.symm C')
      refine ⟨p, φ p, rfl, hp, (Equiv.eq_symm_apply _).2 ((hψ _ fun e =>
        hoff p ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 e)).trans (congrArg inl ?_))⟩
      rw [← hε, hp, Equiv.apply_symm_apply]

include hε hψ hoff in
/-- A renaming and a birth are the surface of the points. -/
theorem relabel_comp_cup :
    ((UndottedCob.relabelIso (k := k) ε hm).hom ≫ UndottedCob.cup k _) ≫
        (UndottedCob.relabelIso (k := k)
          (T := (stateSmoothing hD' U).addCircles Unit) ψ hψm).inv =
      pointSurface k hD hD' B A fun p q => q = φ p := by
  classical
  have h₁ := (UndottedCob.isUndotted_relabel ε hm).comp
    (Cobordism.isUndotted_cupOn (stateSmoothing hD' U) Unit)
  refine ((congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel ε hm)
    (Cobordism.isUndotted_cupOn _ _))).trans
    (UndottedCob.ofCobordism_comp _ _ h₁ (UndottedCob.isUndotted_relabel _ _))).trans ?_
  refine (pointSurface_eq_ofCobordism k hD hD' _ _ (congrArg Cobordism.components ?_)).symm
  refine (congrArg (Cobordism.spanned _) (funext fun a => ?_)).trans
    (relabel_comp_cupOn_comp_relabel_eq_spanned hD hD' ε hε hm ψ hψm small hψ hoff).symm
  rcases a with a | a | a <;> simp
  exact Finset.filter_empty _

include hε hψ hoff hsmall in
/-- A renaming and a punctured torus are the surface of the points with a handle on the new
circle. -/
theorem relabel_comp_torus :
    ((UndottedCob.relabelIso (k := k) ε hm).hom ≫
        UndottedCob.ofCobordism (Y := (⟨(stateSmoothing hD' U).addCircles Unit⟩ : UndottedCob k 0))
          ((Cobordism.cupOn _ Unit).addTube (inr (inl (inr ()))) (inr (inl (inr ()))))
          (Cobordism.isUndotted_addTube (Cobordism.isUndotted_cupOn _ Unit) _ _)) ≫
        (UndottedCob.relabelIso (k := k)
          (T := (stateSmoothing hD' U).addCircles Unit) ψ hψm).inv =
      pointSurface k hD hD' B A (fun p q => q = φ p) {small} := by
  classical
  have hW := Cobordism.isUndotted_addTube (Cobordism.isUndotted_cupOn (stateSmoothing hD' U) Unit)
    (inr (inl (inr ()))) (inr (inl (inr ())))
  have h₁ := (UndottedCob.isUndotted_relabel ε hm).comp hW
  refine ((congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel ε hm)
    hW)).trans
    (UndottedCob.ofCobordism_comp _ _ h₁ (UndottedCob.isUndotted_relabel _ _))).trans ?_
  refine (pointSurface_eq_ofCobordism k hD hD' _ _ (congrArg Cobordism.components ?_)).symm
  refine Eq.trans ?_ (Cobordism.relabel_comp_torus_comp_relabel ε hm
    (U := stateSmoothing hD' U) ψ.symm hψm.symm).symm
  rw [relabel_comp_cupOn_comp_relabel_eq_spanned hD hD' ε hε hm ψ hψm small hψ hoff,
    Cobordism.spanned_addTube_self]
  refine congrArg (Cobordism.spanned _) (funext fun a => ?_)
  have hs : closedCircleOf hD' A small = ψ.symm (inr ()) :=
    (Equiv.eq_symm_apply _).2 hsmall
  rcases a with a | a | a
  · simp
  · by_cases ha : a = ψ.symm (inr ())
    · subst ha
      simp
      exact (congrArg Finset.card (Finset.filter_true_of_mem fun q hq =>
        (Finset.mem_singleton.1 hq) ▸ hs)).trans (Finset.card_singleton small)
    · simp [ha]
      exact Finset.filter_false_of_mem fun q hq e =>
        ha ((((Finset.mem_singleton.1 hq).symm ▸ e).symm).trans hs)
  · exact a.elim0

include hε hψ hoff hsmall in
/-- A renaming and a split at the circle of one point are the surface of the points linked also
from that circle to the new one. -/
theorem relabel_comp_split (p₁ : MarkedPoint D.toUnorientedDiagram) :
    ((UndottedCob.relabelIso (k := k) ε hm).hom ≫
        UndottedCob.split k _ (inl (closedCircleOf hD' U (φ p₁)))) ≫
        (UndottedCob.relabelIso (k := k)
          (T := (stateSmoothing hD' U).addCircles Unit) ψ hψm).inv =
      pointSurface k hD hD' B A fun p q => q = φ p ∨
        (q = small ∧ markedCircle p B = markedCircle p₁ B) := by
  classical
  have hW := Cobordism.isUndotted_splitAt (stateSmoothing hD' U)
    (inl (closedCircleOf hD' U (φ p₁)))
  have h₁ := (UndottedCob.isUndotted_relabel ε hm).comp hW
  refine ((congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel ε hm)
    hW)).trans
    (UndottedCob.ofCobordism_comp _ _ h₁ (UndottedCob.isUndotted_relabel _ _))).trans ?_
  refine (pointSurface_eq_ofCobordism k hD hD' _ _ (congrArg Cobordism.components ?_)).symm
  have hs : closedCircleOf hD' A small = ψ.symm (inr ()) :=
    (Equiv.eq_symm_apply _).2 hsmall
  rw [← show ε (closedCircleOf hD B p₁) = closedCircleOf hD' U (φ p₁) from hε p₁]
  refine Eq.trans ?_ (Cobordism.relabel_comp_splitAt_comp_relabel ε hm
    (U := stateSmoothing hD' U) ψ.symm hψm.symm (closedCircleOf hD B p₁)).symm
  rw [relabel_comp_cupOn_comp_relabel_eq_spanned hD hD' ε hε hm ψ hψm small hψ hoff]
  rw [Cobordism.spanned_addTube _ _ fun e => ?_]
  · refine congrArg₂ Cobordism.spanned (funext fun C => funext fun X => propext ?_)
      (funext fun a => ?_)
    · rw [← hs]
      constructor
      · rintro ⟨p, q, hpq | ⟨rfl, hp⟩, rfl, rfl⟩
        · exact .inl ⟨p, q, hpq, rfl, rfl⟩
        · exact .inr ⟨(closedCircleOf_eq_iff_markedCircle hD _ _).2 hp, rfl⟩
      · rintro (⟨p, q, hpq, hC, hX⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, q, .inl hpq, hC, hX⟩
        · exact ⟨p₁, small, .inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · rcases a with a | a | a <;> simp
      exact Finset.filter_empty _
  · have := Cobordism.label_eq_of_mem_linkClass _
      (G := fun a => decide (a = inr (inl (ψ.symm (inr ())))))
      (fun C X hL => ?_) ((Cobordism.linkClass_eq_iff _).1 e)
    · simp at this
    · obtain ⟨p, _, rfl, rfl, rfl⟩ := hL
      have hne : closedCircleOf hD' A (φ p) ≠ ψ.symm (inr ()) := fun h' =>
        hoff p ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 (h'.trans hs.symm))
      simp [hne]

end Canon.LinkHomology
