import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.BigonPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification

/-!
# A saddle followed by the birth of a small circle

The match of a cut of a diagram leaves the circles through the points off the small circle where
they are. So an identification followed by an edge and by the birth of the small circle is the
surface of the points linked across the edge away from the small circle.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.IsCut

open BarNatan Sum

variable {C : UnorientedVirtualTangleDiagram 0} {O : Type} [Fintype O] [DecidableEq O]
  {o : O ↪ Fin C.numCrossings} {σ τ : Finset (Fin C.numCrossings)}
  {y : Fin C.numCrossings × Fin 4} {f : C.Place → C.Place}
  (h : IsCut o σ τ (inl y) f) (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) (hC : C.IsPlanar)
  (B : Finset O)

include h

/-- The match of a cut takes the circle through the small circle's point to the further one. -/
theorem circleEquiv_small :
    (h.localMatch hσ hτ).circleEquiv hC hC B
      (closedCircleOf hC (C.joinState o σ B) (inl y)) = inr () := by
  let L : C.LocalCircle o σ := inl ⟨closureUnder C.edge (C.localPartner o σ) (inl y),
    mem_localCircleSet.2 ⟨inl y, rfl, h.closed⟩⟩
  have hL : closedCircleOf hC (C.joinState o σ B) (inl y) =
      C.circleMap o σ hC (h.localMatch hσ hτ).outer (h.localMatch hσ hτ).outerRel_eq B (inr L) :=
    congrArg inl (Subtype.ext (closureUnder_eq_of_closed hσ B h.closed))
  have hc : (h.localMatch hσ hτ).circles L = inr () :=
    (Equiv.eq_symm_apply _).1 (h.localMatch_circles_symm hσ hτ (inr ())).symm
  rw [hL, LocalMatch.circleEquiv_local, hc]
  rfl

/-- The match of a cut keeps the circle through a point off the small circle. -/
theorem circleEquiv_of_ne {z : (Fin C.numCrossings × Fin 4) ⊕ Fin C.numFreeCircles}
    (hz : closedCircleOf hC (C.joinState o σ B) z ≠
      closedCircleOf hC (C.joinState o σ B) (inl y)) :
    (h.localMatch hσ hτ).circleEquiv hC hC B (closedCircleOf hC (C.joinState o σ B) z) =
      inl (closedCircleOf hC (C.joinState o τ B) z) := by
  rcases z with x | j
  · by_cases hw : ∃ w, C.localSetoid o σ (inl x) (C.outerPlace o w)
    · obtain ⟨w, hw⟩ := hw
      let q : OuterCircle (C.outerRel o τ) B := ⟨Quotient.mk _ w, fun i => i.elim0⟩
      have hsrc : closedCircleOf hC (C.joinState o σ B) (inl x) =
          C.circleMap o σ hC (h.localMatch hσ hτ).outer (h.localMatch hσ hτ).outerRel_eq B
            (inl q) :=
        congrArg inl (Subtype.ext (closure_eq_of_stateSetoid (localSetoid_le_stateSetoid B hw)))
      rw [hsrc, LocalMatch.circleEquiv_outer]
      exact congrArg inl (congrArg inl (Subtype.ext (closure_eq_of_stateSetoid
        (localSetoid_le_stateSetoid B (h.le hw))).symm))
    · have hx₀ : ¬C.localSetoid o σ (inl y) (inl x) := fun h' => hz
        (congrArg inl (Subtype.ext (closure_eq_of_stateSetoid
          (.symm _ _ (localSetoid_le_stateSetoid B h')))))
      have hxτ : ∀ w, ¬C.localSetoid o τ (inl x) (C.outerPlace o w) := fun w e =>
        not_exists.1 hw w (by
          have e' : C.localSetoid o σ (f (inl x)) (f (C.outerPlace o w)) := h.rel e
          rwa [h.fixed _ hx₀, h.fixed _ (h.closed w)] at e')
      let K : C.LocalCircle o σ := inl ⟨closureUnder C.edge (C.localPartner o σ) (inl x),
        mem_localCircleSet.2 ⟨inl x, rfl, not_exists.1 hw⟩⟩
      let K' : {K // K ∈ C.localCircleSet o τ} :=
        ⟨closureUnder C.edge (C.localPartner o τ) (inl x),
          mem_localCircleSet.2 ⟨inl x, rfl, hxτ⟩⟩
      have hsrc : closedCircleOf hC (C.joinState o σ B) (inl x) =
          C.circleMap o σ hC (h.localMatch hσ hτ).outer (h.localMatch hσ hτ).outerRel_eq B
            (inr K) :=
        congrArg inl (Subtype.ext (closureUnder_eq_of_closed hσ B (not_exists.1 hw)))
      have hc : (h.localMatch hσ hτ).circles K = inl (inl K') := by
        refine (Equiv.eq_symm_apply _).1 ?_
        rw [h.localMatch_circles_symm]
        refine congrArg inl (Subtype.ext ?_)
        show _ = closureUnder C.edge (C.localPartner o τ) (inl x) \ _
        rw [h.sdiff_eq, h.fixed _ hx₀]
      rw [hsrc, LocalMatch.circleEquiv_local, hc]
      exact congrArg inl (congrArg inl (Subtype.ext (closureUnder_eq_of_closed hτ B hxτ).symm))
  · have hc : (h.localMatch hσ hτ).circles (inr j) = inl (inr j) :=
      (Equiv.eq_symm_apply _).1 (h.localMatch_circles_symm hσ hτ (inl (inr j))).symm
    show (h.localMatch hσ hτ).circleEquiv hC hC B
      (C.circleMap o σ hC (h.localMatch hσ hτ).outer (h.localMatch hσ hτ).outerRel_eq B
        (inr (inr j))) = _
    rw [LocalMatch.circleEquiv_local, hc]
    rfl

end Canon.UnorientedVirtualTangleDiagram.IsCut

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
  {B : Finset (Fin D.numCrossings)} {S U A : Finset (Fin D'.numCrossings)}

/-- A renaming along points, a cobordism spanned by the points and the birth of a small circle
span the points linked across that cobordism away from that circle. -/
theorem relabel_comp_comp_cupOn_eq_spanned
    (e : Cobordism (stateSmoothing hD' S) (stateSmoothing hD' U))
    (he : Cobordism.spanned (fun C X => ∃ p q, p = q ∧ closedCircleOf hD' S p = C ∧
      closedCircleOf hD' U q = X) (fun _ => 0) = e)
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
    (((Cobordism.relabel ε hm).comp e).comp (Cobordism.cupOn _ Unit)).comp
        (Cobordism.relabel (S := (stateSmoothing hD' U).addCircles Unit) ψ.symm hψm.symm) =
      Cobordism.spanned (fun C X => ∃ p q, (markedCircle (φ p) S = markedCircle q S ∧
          markedCircle q A ≠ markedCircle small A) ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hD' A q = X) fun _ => 0 := by
  classical
  refine Cobordism.ext (Eq.symm ?_)
  let L' : (stateSmoothing hD' S).Circle → (stateSmoothing hD' U).Circle → Prop := fun C' X' =>
    ∃ p q, p = q ∧ closedCircleOf hD' S p = C' ∧ closedCircleOf hD' U q = X'
  rw [Cobordism.spanned_components_extend L' _ ε.symm (ψ.symm ∘ inl)
    (ψ.symm.injective.comp inl_injective) (fun C X => ?_)]
  · rw [Cobordism.relabel_comp_cupOn_relabel_components]
    congr 1
    · exact congrArg (Multiset.map _) (congrArg Cobordism.components he)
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
    · rintro ⟨p, q, ⟨hpq, hq⟩, rfl, rfl⟩
      refine ⟨_, _, (Equiv.symm_apply_eq _).2 (((closedCircleOf_eq_iff_markedCircle hD' _ _).2
        hpq.symm).trans (hε p).symm), ?_, q, q, rfl, rfl, rfl⟩
      exact (Equiv.symm_apply_eq _).2
        (hψ q fun e => hq ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 e)).symm
    · rintro ⟨_, _, rfl, rfl, q, _, rfl, rfl, rfl⟩
      obtain ⟨q', hoff, hS, hU⟩ := hcover q
      obtain ⟨p, hp⟩ := closedCircleOf_surjective hD (ε.symm (closedCircleOf hD' S q))
      refine ⟨p, q', ⟨?_, hoff⟩, hp, ?_⟩
      · refine ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 ?_).trans hS.symm
        rw [← hε, hp, Equiv.apply_symm_apply]
      · refine (Equiv.eq_symm_apply _).2
          ((hψ q' fun e => hoff ((closedCircleOf_eq_iff_markedCircle hD' _ _).1 e)).trans ?_)
        exact congrArg inl ((closedCircleOf_eq_iff_markedCircle hD' _ _).2 hU)

/-- A renaming along points, an edge and the birth of a small circle span the points linked across
the edge away from that circle, with a disc on it. -/
theorem relabel_comp_saddle_comp_cup (h : S ⋖ U)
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
    (((UndottedCob.relabelIso (k := k) ε hm).hom ≫
      UndottedCob.ofCobordism (stateSaddle hD' h) (isUndotted_stateSaddle hD' h)) ≫
      UndottedCob.cup k _) ≫ (UndottedCob.relabelIso (k := k)
        (T := (stateSmoothing hD' U).addCircles Unit) ψ hψm).inv =
      pointSurface k hD hD' B A fun p q => markedCircle (φ p) S = markedCircle q S ∧
        markedCircle q A ≠ markedCircle small A := by
  classical
  let f := (((Cobordism.relabel ε hm).comp (stateSaddle hD' h)).comp
    (Cobordism.cupOn _ Unit)).comp
      (Cobordism.relabel (S := (stateSmoothing hD' U).addCircles Unit) ψ.symm hψm.symm)
  have h₁ := (UndottedCob.isUndotted_relabel ε hm).comp (isUndotted_stateSaddle hD' h)
  have h₂ := h₁.comp (Cobordism.isUndotted_cupOn (stateSmoothing hD' U) Unit)
  have hf : f.IsUndotted := h₂.comp (UndottedCob.isUndotted_relabel _ _)
  refine Eq.trans ?_ (pointSurface_eq_ofCobordism k hD hD' f hf ?_).symm
  · exact (congrArg (· ≫ _) ((congrArg (· ≫ _)
      (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel ε hm)
        (isUndotted_stateSaddle hD' h))).trans
      (UndottedCob.ofCobordism_comp _ _ h₁ (Cobordism.isUndotted_cupOn _ _)))).trans
      (UndottedCob.ofCobordism_comp _ _ h₂ (UndottedCob.isUndotted_relabel _ _))
  refine congrArg Cobordism.components (Eq.trans ?_ (relabel_comp_comp_cupOn_eq_spanned hD hD'
    (stateSaddle hD' h) (Cobordism.ext ?_) ε hε hm ψ hψm small hψ hcover).symm)
  · refine congrArg (Cobordism.spanned _) (funext fun a => ?_)
    rcases a with a | a | a <;> simp
    exact Finset.filter_empty _
  · refine Eq.trans (congrArg (fun H => (Cobordism.spanned _ H).components) (funext fun a => ?_))
      (spanned_components_stateSaddle hD' h)
    rcases a with a | a | a <;> rfl

end Canon.LinkHomology
