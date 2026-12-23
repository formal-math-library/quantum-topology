import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketRenumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DrawnPlanar
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SiteSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Move

/-!
# Chain maps of formal complexes that send each state to one state

A bijection of the crossings that keeps their signs carries the states to states, and surfaces
between corresponding states that commute with the signed edges are a chain map of the brackets.
Two orders of saddles on common points give equal composites, so the surfaces of a saddle along a
band are such a family.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

theorem isPlanar_of_ofLinkDiagram (h : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) :
    D.IsPlanar :=
  (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedVirtualTangleDiagram)).2 h

/-- The circles through points of a state of the bracket are those of the diagram. -/
theorem ker_closedCircleOf (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (B : Finset (Fin D.numCrossings)) :
    Setoid.ker (closedCircleOf hD B : MarkedPoint D.toUnorientedDiagram → _) = D.circleSetoid B :=
  Setoid.ext fun _ _ => closedCircleOf_eq_iff hD _ _

/-- A family of entries from each state to the corresponding one that commutes with the edges is a
chain map. -/
theorem exists_hom_of_states (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
    (E : ∀ B B', StateHom k hD hD' B B') (h0 : ∀ B B', B' ≠ B.image e → E B B' = 0)
    (h : ∀ B C, E B (B.image e) ≫ edgeEntry k hD' (B.image e) (C.image e) =
      edgeEntry k hD B C ≫ E C (C.image e)) :
    ∃ φ, ∀ r B B', chainEntry k hD hD' φ r B B' = E (layerState B) (layerState B') := by
  classical
  have hneg : (VirtualTangleDiagram.ofLinkDiagram D').numNegative =
      (VirtualTangleDiagram.ofLinkDiagram D).numNegative := by
    exact (Finset.card_equiv e (s := Finset.univ.filter fun c => D.isPositive c = false)
      (t := Finset.univ.filter fun c => D'.isPositive c = false) fun c =>
        ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hsign c).trans (Finset.mem_filter.1 h).2⟩,
        fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hsign c).symm.trans (Finset.mem_filter.1 h).2⟩⟩).symm
  have hcard : ∀ B : Finset (Fin D.numCrossings), (B.image e).card = B.card := fun B =>
    Finset.card_image_of_injective B e.injective
  refine exists_hom_of_entries k hD hD' E fun r B C' => ?_
  let B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r :=
    ⟨(layerState B).image e,
      (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (hcard _) hneg).trans B.2⟩
  let C : (VirtualTangleDiagram.ofLinkDiagram D).Layer (r + 1) :=
    ⟨(layerState C').image e.symm,
      (congrArg₂ (fun a b : ℕ => (a : ℤ) - b)
        (Finset.card_image_of_injective _ e.symm.injective) hneg.symm).trans C'.2⟩
  have hC : layerState C' = (layerState C).image e := by
    show _ = ((layerState C').image e.symm).image e
    rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  rw [Finset.sum_eq_single B' ?_ (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single C ?_ (fun h => absurd (Finset.mem_univ _) h)]
  · show E (layerState B) ((layerState B).image e) ≫
        edgeEntry k hD' ((layerState B).image e) (layerState C') =
      edgeEntry k hD (layerState B) (layerState C) ≫ E (layerState C) (layerState C')
    rw [hC]
    exact h _ _
  · intro C₁ _ hne
    rw [h0 _ _ fun e' => hne (Subtype.ext ?_)]
    · exact Limits.comp_zero
    · show layerState C₁ = (layerState C').image e.symm
      rw [e', Finset.image_image, Equiv.symm_comp_self, Finset.image_id]
  · intro B₁ _ hne
    rw [h0 _ _ fun e' => hne (Subtype.ext e')]
    exact Limits.zero_comp

/-- The saddle of an edge, read on points that map onto the circles of both states. -/
theorem isSiteSurface_stateSaddle {F : Type} [Fintype F] {B C : Finset (Fin D.numCrossings)}
    (h : B ⋖ C) (π : F → MarkedPoint D.toUnorientedDiagram) (hπ : Function.Surjective π)
    {p q : F} (hs : IsSaddle (Setoid.comap π (D.circleSetoid B))
      (Setoid.comap π (D.circleSetoid C)) p q) :
    Cobordism.IsSiteSurface (stateSaddle hD h)
      ((closedCircleOf_surjective hD).comp hπ : Function.Surjective (closedCircleOf hD B ∘ π))
      ((closedCircleOf_surjective hD).comp hπ : Function.Surjective (closedCircleOf hD C ∘ π))
      (Setoid.comap π (D.circleSetoid B) ⊔ Setoid.comap π (D.circleSetoid C)) {p} := by
  classical
  have hk : ∀ S : Finset (Fin D.numCrossings),
      Setoid.ker (closedCircleOf hD S ∘ π) = Setoid.comap π (D.circleSetoid S) :=
    fun S => by rw [← ker_closedCircleOf hD S]; rfl
  rw [← hk, ← hk] at hs ⊢
  rw [← Cobordism.ext (spanned_components_stateSaddle hD h)]
  refine Cobordism.isSiteSurface_of_isSaddle _ hs (fun e => ⟨π e, π e, rfl, rfl, rfl⟩)
    (fun e e' ⟨v, _, hvw, hv, hw⟩ => ?_) _ fun x => by
      rcases x with x | x | x <;>
        rfl
  subst hvw
  obtain ⟨w, rfl⟩ := hπ v
  exact Setoid.trans' _ ((le_sup_left : _ ≤ Setoid.ker (closedCircleOf hD B ∘ π) ⊔ _) hv.symm)
    ((le_sup_right : _ ≤ _ ⊔ Setoid.ker (closedCircleOf hD C ∘ π)) hw)

/-- Signed composites of equal sign and surface are equal. -/
theorem smul_comp_eq {W X Y Z : UndottedCob k 0} (x : k)
    {f : Cobordism W.smoothing X.smoothing} {g : Cobordism X.smoothing Z.smoothing}
    {f' : Cobordism W.smoothing Y.smoothing} {g' : Cobordism Y.smoothing Z.smoothing}
    (hf : f.IsUndotted) (hg : g.IsUndotted) (hf' : f'.IsUndotted) (hg' : g'.IsUndotted)
    (h : f.comp g = f'.comp g') :
    UndottedCob.ofCobordism f hf ≫ (x • UndottedCob.ofCobordism g hg) =
      ((x • UndottedCob.ofCobordism f' hf') ≫ UndottedCob.ofCobordism g' hg' : W ⟶ Z) := by
  rw [Linear.comp_smul, Linear.smul_comp, UndottedCob.ofCobordism_comp,
    UndottedCob.ofCobordism_comp]
  exact congrArg (x • ·) (Subtype.ext (congrArg (localClass _) h))

/-- The surface of a saddle along a band, read on the points before and after it, has one site:
the band. -/
theorem isSiteSurface_saddleSurface (band : D.SaddleBand)
    (hE : (VirtualTangleDiagram.ofLinkDiagram (D.saddle band)).IsPlanar)
    (S : Finset (Fin D.numCrossings))
    (hS : Function.Surjective (closedCircleOf hD S ∘ pointBefore band))
    (hT : Function.Surjective (closedCircleOf hE S ∘ pointAfter band)) :
    Cobordism.IsSiteSurface (Cobordism.spanned
      (fun X Y => ∃ p q, (q = band.point p ∨ ((p = band.ends.1 ∨ p = band.ends.2) ∧
        (q = band.newEnds.1 ∨ q = band.newEnds.2))) ∧
        closedCircleOf hD S p = X ∧ closedCircleOf hE S q = Y)
      (Sum.elim (fun _ => 0) (Sum.elim (fun Y =>
        ((∅ : Finset (MarkedPoint (D.saddle band).toUnorientedDiagram)).filter
          fun q => closedCircleOf hE S q = Y).card) fun _ => 0)))
      hS hT (circlesBefore band S ⊔ circlesAfter band S) {.inr false} := by
  classical
  have hpD := isPlanar_of_ofLinkDiagram hD
  have hpE := isPlanar_of_ofLinkDiagram hE
  have hk : Setoid.ker (closedCircleOf hD S ∘ pointBefore band) = circlesBefore band S := by
    rw [circlesBefore, ← ker_closedCircleOf hD S]; rfl
  have hk' : Setoid.ker (closedCircleOf hE S ∘ pointAfter band) = circlesAfter band S := by
    rw [circlesAfter, ← ker_closedCircleOf hE S]; rfl
  have hs := isSaddle_band band hpD hpE S
  rw [← hk, ← hk'] at hs ⊢
  refine Cobordism.isSiteSurface_of_isSaddle _ hs (fun e => ⟨pointBefore band e,
    pointAfter band e, ?_, rfl, rfl⟩) (fun e e' ⟨v, w, hvw, hv, hw⟩ => ?_) _
    fun x => by
    rcases x with x | x | x <;>
      rfl
  · rcases e with v | (_ | _)
    exacts [.inl rfl, .inr ⟨.inl rfl, .inl rfl⟩, .inr ⟨.inr rfl, .inr rfl⟩]
  set J := Setoid.ker (closedCircleOf hD S ∘ pointBefore band) ⊔
    Setoid.ker (closedCircleOf hE S ∘ pointAfter band)
  have hb : ∀ x, closedCircleOf hD S (pointBefore band x) = closedCircleOf hD S v → J e x :=
    fun x hx => (le_sup_left : _ ≤ J) (hv.symm.trans hx.symm :)
  have he : ∀ x, closedCircleOf hE S (pointAfter band x) = closedCircleOf hE S w → J x e' :=
    fun x hx => (le_sup_right : _ ≤ J) (hx.trans hw :)
  rcases hvw with rfl | ⟨hv', hw'⟩
  · exact J.trans (hb (.inl v) rfl) (he (.inl v) rfl)
  · have hside : ∀ x y, J (.inr x) (.inr y) := fun x y => by
      cases x <;> cases y
      exacts [J.refl _, hs.rel_sup, J.symm hs.rel_sup, J.refl _]
    obtain ⟨x, hx⟩ : ∃ x, pointBefore band (.inr x) = v := by
      rcases hv' with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨y, hy⟩ : ∃ y, pointAfter band (.inr y) = w := by
      rcases hw' with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    exact J.trans (hb (.inr x) (by rw [hx])) (J.trans (hside x y) (he (.inr y) (by rw [hy])))

namespace MovieStep

/-- A saddle along a band of a planar diagram with planar result has a formal map. -/
theorem exists_saddle (D : LinkDiagram) (band : D.SaddleBand)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hE : (VirtualTangleDiagram.ofLinkDiagram (D.saddle band)).IsPlanar) :
    ∃ φ, (MovieStep.saddle D band).IsFormalStepMap k hD hE φ := by
  classical
  let e : Fin D.numCrossings ≃ Fin (D.saddle band).numCrossings := Equiv.refl (Fin D.numCrossings)
  have him : ∀ S : Finset (Fin D.numCrossings), S.image e = S := fun S => Finset.image_id
  refine exists_hom_of_states (k := k) (hD := hD) (hD' := hE) e (fun _ => rfl)
    (saddleEntry k hD band hE) (fun B B' h => ?_) fun B C => ?_
  · exact if_neg fun h' => h (h'.trans (him B).symm)
  suffices key : ∀ B' C' : Finset (Fin D.numCrossings), B' = B → C' = C →
      saddleEntry k hD band hE B B' ≫ edgeEntry k hE B' C' =
        edgeEntry k hD B C ≫ saddleEntry k hD band hE C C' from key _ _ (him B) (him C)
  intro B' C' hB' hC'
  rw [hB', hC']
  by_cases h : B ⋖ C
  swap
  · exact ((congrArg (saddleEntry k hD band hE B B ≫ ·) (edgeEntry_of_not_covBy h)).trans
      Limits.comp_zero).trans ((congrArg (· ≫ saddleEntry k hD band hE C C)
        (edgeEntry_of_not_covBy h)).trans Limits.zero_comp).symm
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  rw [saddleEntry, saddleEntry, if_pos rfl, if_pos rfl,
    edgeEntry_eq hD h (Finset.insert_sdiff_cancel ha),
    edgeEntry_eq hE h (Finset.insert_sdiff_cancel ha)]
  refine smul_comp_eq (k := k) _ (Cobordism.isUndotted_spanned _ _) _ _
    (Cobordism.isUndotted_spanned _ _) ?_
  have hpD := isPlanar_of_ofLinkDiagram hD
  have hpE := isPlanar_of_ofLinkDiagram hE
  let sD := fun S : Finset (Fin D.numCrossings) =>
    (closedCircleOf_surjective hD (B := S)).comp (pointBefore_surjective band)
  let sE := fun S : Finset (Fin D.numCrossings) =>
    (closedCircleOf_surjective hE (B := S)).comp (pointAfter_surjective band)
  have hband := fun S => isSiteSurface_saddleSurface (hD := hD) band hE S (sD S) (sE S)
  refine Cobordism.comp_eq_comp (hband B)
    (isSiteSurface_stateSaddle (D := D.saddle band) (hD := hE) h (pointAfter band)
      (pointAfter_surjective band)
      (isSaddle_after band hpE ha))
    (isSiteSurface_stateSaddle h (pointBefore band) (pointBefore_surjective band)
      (isSaddle_before band hpD ha))
    (hband (insert a B)) ?_ (add_comm _ _)
  exact IsSaddle.sup_square (isSaddle_band band hpD hpE B) (isSaddle_after band hpE ha)
    (isSaddle_before band hpD ha) (isSaddle_band band hpD hpE (insert a B))

end MovieStep

end Canon.LinkHomology

end
