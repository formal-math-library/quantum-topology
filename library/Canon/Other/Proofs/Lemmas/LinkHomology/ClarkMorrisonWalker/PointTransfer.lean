import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CrossingStack

/-!
# Carried points of one diagram, and the identity surface

A diagram is carried to itself, so the surface of an edge is read on the points of either end of
a step. The product on a smoothing has the strands as classes and no weights, so the surface with
vertical seams between equal states is the identity. Points may be read through a surjection.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface CategoryTheory

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {E : Type} {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)}
  {slot : Fin D.numCrossings × Fin 4 → E}

/-- A diagram is carried to itself on its own points. -/
theorem isCarried_self (D : LinkDiagram) :
    IsCarried (D := D) (D' := D) (Equiv.refl _) some some Sum.inl where
  isPositive_eq _ := rfl
  edge_eq _ := rfl
  lower_eq _ _ := ⟨Option.some.inj, congrArg some⟩
  upper_eq _ _ := ⟨fun h => Option.some.inj h, fun h => congrArg some h⟩
  existsUnique_lower P := ⟨P, rfl, fun _ h => Option.some.inj h⟩
  existsUnique_upper P := ⟨P, rfl, fun _ h => Option.some.inj h⟩

/-- On the points of a diagram the carried strands are the strands. -/
theorem carriedStrands_inl (P : Fin D.numCrossings → Prop) :
    carriedStrands (E := MarkedPoint D.toUnorientedDiagram) Sum.inl P = cutSetoid D P :=
  le_antisymm (carriedStrands_le_iff.2 ⟨cutSetoid_edge, fun _ => cutSetoid_orientedPartner⟩)
    (cutSetoid_le_iff.2 ⟨fun x => carriedStrands_rel (cutSetoid_edge x),
      fun _ hx => carriedStrands_rel (cutSetoid_orientedPartner hx)⟩)

namespace IsCarried

variable (h : IsCarried σ p q slot)
include h

/-- The first diagram is carried to itself on the same points. -/
theorem lowerSelf : IsCarried (Equiv.refl _) p p slot where
  isPositive_eq _ := rfl
  edge_eq _ := rfl
  lower_eq := h.lower_eq
  upper_eq e x := h.lower_eq e x
  existsUnique_lower := h.existsUnique_lower
  existsUnique_upper := h.existsUnique_lower

/-- The second diagram is carried to itself on the same points. -/
theorem upperSelf :
    IsCarried (Equiv.refl _) q q (slot ∘ Prod.map σ.symm id) where
  isPositive_eq _ := rfl
  edge_eq _ := rfl
  lower_eq e x := by
    simpa [Prod.map] using h.upper_eq e (σ.symm x.1, x.2)
  upper_eq e x := by
    simpa [Prod.map] using h.upper_eq e (σ.symm x.1, x.2)
  existsUnique_lower := h.existsUnique_upper
  existsUnique_upper := h.existsUnique_upper

/-- The strands of the second diagram on the common points. -/
theorem carriedStrands_upperSelf (P : Fin D'.numCrossings → Prop) :
    carriedStrands (slot ∘ Prod.map σ.symm id) P = carriedStrands slot fun c => P (σ c) := by
  have hsymm : ∀ x, Prod.map σ.symm id (Prod.map σ (id : Fin 4 → Fin 4) x) = x := fun x => by
    simp [Prod.map]
  have hedge : ∀ x, Prod.map σ.symm id (D'.edge (Prod.map σ id x)) = D.edge x := fun x => by
    rw [← h.edge_eq, hsymm]
  have horient : ∀ x, Prod.map σ.symm id (orientedPartner D' (Prod.map σ id x)) =
      orientedPartner D x := fun x => by rw [h.orientedPartner_eq, hsymm]
  refine le_antisymm (carriedStrands_le_iff.2 ⟨fun y => ?_, fun y hy => ?_⟩)
    (carriedStrands_le_iff.2 ⟨fun x => ?_, fun x hx => ?_⟩)
  · obtain ⟨x, rfl⟩ := (σ.surjective.prodMap surjective_id) y
    simp only [Function.comp_apply, hsymm, hedge]
    exact carriedStrands_rel (cutSetoid_edge x)
  · obtain ⟨x, rfl⟩ := (σ.surjective.prodMap surjective_id) y
    simp only [Function.comp_apply, hsymm, horient]
    exact carriedStrands_rel (cutSetoid_orientedPartner hy)
  · have := carriedStrands_rel (slot := slot ∘ Prod.map σ.symm id) (P := P)
      (cutSetoid_edge (Prod.map σ id x))
    simpa only [Function.comp_apply, hsymm, hedge] using this
  · have := carriedStrands_rel (slot := slot ∘ Prod.map σ.symm id) (P := P)
      (cutSetoid_orientedPartner (x := Prod.map σ id x) hx)
    simpa only [Function.comp_apply, hsymm, horient] using this

/-- A diagram joined to itself point by point. -/
theorem samePoint_iff (z z' : EndPoint D D) :
    samePoint D z z' ↔ ∃ e P Q, z = inl P ∧ z' = inr Q ∧ p e = some P ∧ p e = some Q := by
  refine ⟨fun ⟨x, hz, hz'⟩ => ?_, fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ?_⟩
  · obtain ⟨e, he⟩ := (h.existsUnique_lower x).exists
    exact ⟨e, x, x, hz, hz', he, he⟩
  · exact ⟨P, hz, hz'.trans (congrArg inr (Option.some.inj (hQ.symm.trans hP)))⟩

/-- A point without an end in the second diagram is no slot. -/
theorem ne_slot_of_upper_none {e : E} (he : q e = none) (x : Fin D.numCrossings × Fin 4) :
    e ≠ slot x := fun hx => Option.some_ne_none _ ((h.upper_slot x).symm.trans (hx ▸ he))

/-- A point without an end in the first diagram is no slot. -/
theorem ne_slot_of_lower_none {e : E} (he : p e = none) (x : Fin D.numCrossings × Fin 4) :
    e ≠ slot x := fun hx => Option.some_ne_none _ ((h.lower_slot x).symm.trans (hx ▸ he))

end IsCarried

/-- The product on a smoothing has the strands as classes and no weights. -/
theorem isPointSurface_refl (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    IsPointSurface (DisorientedSurface.refl (disorientedSmoothing D B)) some some
      (cutSetoid D (IsDisorientedAt D B)) fun _ => 0 := by
  set j := cutSetoid D (IsDisorientedAt D B)
  let cell : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D B)
      (disorientedSmoothing D B).Mark → (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool :=
    Sum.elim inl id
  choose pt hpt using fun c : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool =>
    exists_point c
  let L := fun a => Quotient.mk j (pt (cell a))
  have hrel : ∀ {P c}, LiesOn D B P c → Quotient.mk j (pt c) = Quotient.mk j P := fun hc =>
    Quotient.sound (cutSetoid_of_liesOn (hpt _) hc)
  refine ⟨fun m => ⟨inl m, rfl⟩, fun P => ⟨P, rfl⟩, fun P => ⟨P, rfl⟩,
    fun e e' _ _ => ⟨e, j.refl e, .inl (Option.some_ne_none e)⟩,
    fun _ _ => Finset.sum_eq_zero fun _ _ => rfl, L, ?_, ?_⟩
  · rintro e a ⟨z, c, hz, hc, rfl⟩
    rcases z with P | P <;> rcases c with c | c <;> first | exact hc.elim | skip
    all_goals
      obtain rfl : e = P := Option.some.inj hz
      rcases c with c | c
      exacts [hrel hc, hrel hc]
  · -- each piece is the pair of atoms over one cell or two ends of a strand
    have hcls : ∀ c c', Quotient.mk j (pt c) = Quotient.mk j (pt c') ↔
        c = c' ∨ ∃ y, c = inr y ∧ c' = inr (stateInterval y) := by
      intro c c'
      refine ⟨fun hcc => eq_or_interval_of_cutSetoid (Quotient.exact hcc) (hpt c) (hpt c'), ?_⟩
      rintro (rfl | ⟨y, rfl, rfl⟩)
      · rfl
      · rw [hrel (liesOn_markSlot y), hrel (liesOn_markSlot (stateInterval y))]
        exact Quotient.sound (cutSetoid_interval y)
    have hweight : ∀ a, classWeight j (fun _ => (0 : ℤ)) (L a) = 0 := fun a =>
      Finset.sum_eq_zero fun _ _ => rfl
    refine (labelComponents_eq (countP_productRegions (disorientedSmoothing D B))
      (fun x hx => ?_) fun a => ?_).symm
    · obtain ⟨_, hB, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hB
      rcases z with z | z <;> exact Finset.insert_nonempty _ _
    · refine Multiset.mem_map.2 ⟨_, Finset.mem_image.2 ⟨cell a, Finset.mem_univ _, rfl⟩,
        ComponentData.ext ?_ (hweight a).symm rfl⟩
      refine Finset.ext fun b => ?_
      refine Iff.trans ?_ (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).symm
      show _ ↔ Quotient.mk j (pt (cell b)) = Quotient.mk j (pt (cell a))
      rw [hcls]
      rcases hca : cell a with c | y
      · refine (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).trans ?_
        rcases b with b | b | b
        · exact ⟨fun hb => .inl (congrArg inl (hb.resolve_right inl_ne_inr |> Sum.inl.inj)),
            fun hb => .inl (congrArg inl (Sum.inl.inj (hb.resolve_right fun ⟨_, h, _⟩ =>
              inl_ne_inr h)))⟩
        · exact ⟨fun hb => .inl (congrArg inl (hb.resolve_left inr_ne_inl |> Sum.inr.inj |>
              Sum.inl.inj)),
            fun hb => .inr (congrArg (inr ∘ inl) (Sum.inl.inj (hb.resolve_right fun ⟨_, h, _⟩ =>
              inl_ne_inr h)))⟩
        · refine ⟨fun hb => ?_, fun hb => ?_⟩
          · rcases hb with hb | hb
            exacts [absurd hb inr_ne_inl, absurd (Sum.inr.inj hb) inr_ne_inl]
          · rcases hb with hb | ⟨_, _, hb⟩
            exacts [absurd hb inr_ne_inl, absurd hb inl_ne_inr]
      · refine (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).trans ?_
        rcases b with b | b | b
        · refine ⟨fun hb => ?_, fun hb => ?_⟩
          · rcases hb with hb | hb
            exacts [absurd hb inl_ne_inr, absurd hb inl_ne_inr]
          · rcases hb with hb | ⟨_, hb, _⟩
            exacts [absurd hb inl_ne_inr, absurd hb inl_ne_inr]
        · refine ⟨fun hb => ?_, fun hb => ?_⟩
          · rcases hb with hb | hb
            exacts [absurd (Sum.inr.inj hb) inl_ne_inr, absurd (Sum.inr.inj hb) inl_ne_inr]
          · rcases hb with hb | ⟨_, hb, _⟩
            exacts [absurd hb inl_ne_inr, absurd hb inl_ne_inr]
        · refine ⟨fun hb => ?_, fun hb => ?_⟩
          · rcases hb with hb | hb
            · exact .inl (congrArg inr (Sum.inr.inj (Sum.inr.inj hb)))
            · obtain rfl := Sum.inr.inj (Sum.inr.inj hb)
              exact .inr ⟨_, rfl, congrArg inr (stateInterval_involutive y).symm⟩
          · rcases hb with hb | ⟨y', hy', hy''⟩
            · exact .inl (congrArg (inr ∘ inr) (Sum.inr.inj hb))
            · obtain rfl : b = y' := Sum.inr.inj hy'
              refine .inr (congrArg (inr ∘ inr) ?_)
              show b = stateInterval y
              rw [Sum.inr.inj hy'']
              exact (stateInterval_involutive b).symm

/-- The seams of the product are vertical. -/
theorem mate_refl (S : DisorientedSmoothing) (m : S.Mark) :
    (DisorientedSurface.refl S).mate (inl m) = inr m ∧
      (DisorientedSurface.refl S).mate (inr m) = inl m := by
  set Y := DisorientedSurface.refl S
  exact ⟨((Y.seamOf_eq_iff (m := inl m) (m' := inr m)).1 rfl).resolve_left inr_ne_inl |>.symm,
    ((Y.seamOf_eq_iff (m := inr m) (m' := inl m)).1 rfl).resolve_left inl_ne_inr |>.symm⟩

/-- A point surface read through a surjection, the weights shared among the points over each. -/
theorem IsPointSurface.comap {F : Type} [Fintype E] [Fintype F]
    {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    {j : Setoid E} {w : E → ℤ} (h : IsPointSurface Y p q j w) {π : F → E} (hπ : Surjective π)
    (hend : ∀ e, p e ≠ none ∨ q e ≠ none) {v : F → ℤ}
    (hv : ∀ e, ∑ f with π f = e, v f = w e) :
    IsPointSurface Y (p ∘ π) (q ∘ π) (Setoid.comap π j) v := by
  set j' := Setoid.comap π j
  let ψ : Quotient j' → Quotient j := Quotient.map' π fun _ _ h => h
  have hψ : Bijective ψ := by
    refine ⟨fun a b => ?_, fun b => ?_⟩
    · induction a using Quotient.ind
      induction b using Quotient.ind
      exact fun e => Quotient.sound (show j _ _ from Quotient.exact e)
    · induction b using Quotient.ind with | _ e => ?_
      obtain ⟨f, rfl⟩ := hπ e
      exact ⟨Quotient.mk _ f, rfl⟩
  have hweight : ∀ K, classWeight j' v K = classWeight j w (ψ K) := fun K => by
    induction K using Quotient.ind with | _ f => ?_
    rw [classWeight, classWeight, ← Finset.sum_fiberwise_of_maps_to (g := π)
      (t := Finset.univ.filter fun e => Quotient.mk j e = ψ (Quotient.mk _ f)) fun x hx =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, show ψ (Quotient.mk _ x) = ψ _ from
          congrArg ψ (Finset.mem_filter.1 hx).2⟩]
    refine Finset.sum_congr rfl fun e he => (hv e).symm ▸ ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun x _ => ⟨And.right, fun hx => ⟨?_, hx⟩⟩)
      fun _ _ => rfl
    exact Quotient.sound (show j (π x) (π f) from Quotient.exact (hx ▸ (Finset.mem_filter.1 he).2))
  obtain ⟨L, hL, hreg⟩ := h.exists_label
  let L' := fun a => (Equiv.ofBijective ψ hψ).symm (L a)
  have hL' : ∀ a, ψ (L' a) = L a := fun a => (Equiv.ofBijective ψ hψ).apply_symm_apply (L a)
  refine ⟨h.seamOf_surjective, fun P => ?_, fun P => ?_,
    fun f _ _ _ => ⟨f, j'.refl f, hend (π f)⟩, fun f hf => ?_, L', fun f a ha => ?_, ?_⟩
  · obtain ⟨e, he⟩ := h.exists_lower P
    obtain ⟨f, rfl⟩ := hπ e
    exact ⟨f, he⟩
  · obtain ⟨e, he⟩ := h.exists_upper P
    obtain ⟨f, rfl⟩ := hπ e
    exact ⟨f, he⟩
  · exact absurd (hend (π f)) (not_or.2 ⟨not_not.2 (hf f (j'.refl f)).1,
      not_not.2 (hf f (j'.refl f)).2⟩)
  · obtain ⟨z, c, hz, hc, rfl⟩ := ha
    refine hψ.1 ((hL' _).trans ((hL (π f) _ ⟨z, c, ?_, hc, rfl⟩).trans rfl))
    rcases z with z | z <;> exact hz
  · rw [hreg]
    refine labelComponents_eq (countP_labelComponents L' _)
      (fun x hx => nonempty_of_mem_labelComponents hx)
      fun a => mem_labelComponents.2 ⟨a, ComponentData.ext
        (Finset.filter_congr fun c _ =>
          ⟨fun e => congrArg (Equiv.ofBijective ψ hψ).symm e, fun e => ?_⟩) ?_ rfl⟩
    · exact (hL' c).symm.trans ((congrArg ψ e).trans (hL' a))
    · rw [hweight, hL']

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The surface with vertical seams between equal states is the identity. -/
theorem stateHom_crossingMate_refl (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B B) (samePoint D) = 𝟙 _ := by
  have hs := (isCarried_self D).isPointSurface B B (isCarried_self D).samePoint_iff
  have hj : carriedStrands (E := MarkedPoint D.toUnorientedDiagram) Sum.inl
      (fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D B ((Equiv.refl _) c)) =
      cutSetoid D (IsDisorientedAt D B) := by
    rw [carriedStrands_inl]
    exact congrArg _ (funext fun c => propext (and_self_iff))
  have hw : cylinderWeight (Equiv.refl _) some some B B = fun _ => 0 := by
    funext e
    rcases e with x | i <;> simp [cylinderWeight]
  refine Subtype.ext (Eq.trans ?_
    ((CategoryTheory.Quotient.functor _).map_id (Free.of R (disorientedSmoothing D B))))
  refine congrArg (fun Y => DisorientedLocalCob.ofCombination (Finsupp.single Y 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2
      (hs.isHomeomorphic (isPointSurface_refl D B) hj hw (seamOf_iff_of_mate fun m => ?_)))
  refine (mate_stateSurface _ _ m).trans ?_
  rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
  · exact (crossingMate_inl_of_dis (σ := Equiv.refl _) hc hc t).trans
      (mate_refl (disorientedSmoothing D B) _).1.symm
  · exact (crossingMate_inr_of_dis (σ := Equiv.refl _) hc hc t).trans
      (mate_refl (disorientedSmoothing D B) _).2.symm

end Canon.ClarkMorrisonWalker
