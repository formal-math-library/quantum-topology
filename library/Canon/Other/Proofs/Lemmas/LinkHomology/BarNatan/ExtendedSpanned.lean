import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces

/-!
# Spanned surfaces with circles left over

A surface spanned by links that avoid some circles of the target is a renamed surface of the other
circles with one component on each circle left over. Linking each point to its image under a map
that renames circles spans renaming cylinders.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open Sum
open scoped Classical

variable {S T S' T' : Smoothing 0}

/-- Circles that no link reaches bound components of their own. -/
theorem spanned_components_extend (L' : S'.Circle → T'.Circle → Prop)
    (L : S.Circle → T.Circle → Prop) (η : S'.Circle ≃ S.Circle) (G : T'.Circle → T.Circle)
    (hG : Function.Injective G)
    (hL : ∀ C X, L C X ↔ ∃ C' X', η C' = C ∧ G X' = X ∧ L' C' X') (handles : Atom S T → ℕ) :
    (spanned L handles).components =
      (spanned L' (handles ∘ atomMap η G id)).components.map
          (ComponentData.map (atomMap (S := S) (T := T) η G id)) +
        ({X | X ∉ Set.range G} : Finset T.Circle).val.map fun X =>
          ⟨{inr (inl X)}, 1 - 2 * (handles (inr (inl X)) : ℤ), 0⟩ := by
  set m : Atom S' T' → Atom S T := atomMap η G id with hm
  have hmi : Function.Injective m :=
    η.injective.sumMap (hG.sumMap Function.injective_id)
  have hout : ∀ a X, X ∉ Set.range G → m a ≠ inr (inl X) := by
    rintro (c | c | i) X hX e
    · exact absurd e inl_ne_inr
    · exact hX ⟨c, inl_injective (inr_injective e)⟩
    · exact i.elim0
  have hlink : ∀ a b, b ∈ linkClass L' a → linkClass L (m a) = linkClass L (m b) := by
    intro a b h
    refine label_eq_of_mem_linkClass L' (G := fun c => linkClass L (m c)) (fun C C' hC => ?_) h
    exact linkClass_eq_of_link L ((hL _ _).2 ⟨C, C', rfl, rfl, hC⟩)
  let Ks : Finset (Finset (Atom S T)) :=
    (Finset.univ.image (linkClass L')).image (Finset.image m) ∪
      ({X | X ∉ Set.range G} : Finset T.Circle).image fun X => {inr (inl X)}
  have hdis : Disjoint ((Finset.univ.image (linkClass L')).image (Finset.image m))
      (({X | X ∉ Set.range G} : Finset T.Circle).image fun X =>
        ({inr (inl X)} : Finset (Atom S T))) := by
    refine Finset.disjoint_left.2 fun K hK hK' => ?_
    obtain ⟨_, hJ, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨X, hX, e⟩ := Finset.mem_image.1 hK'
    have := e.symm ▸ Finset.mem_image_of_mem m ((mem_linkClass L').2 (.refl a))
    exact hout a X (Finset.mem_filter.1 hX).2 (Finset.mem_singleton.1 this)
  rw [spanned_components_of_classes L handles Ks ?_ ?_ ?_]
  · show Multiset.map _ (Finset.val _) = _
    simp only [Ks]
    rw [← Finset.disjUnion_eq_union _ _ hdis, Finset.disjUnion_val, Multiset.map_add,
      Finset.image_val_of_injOn ((Finset.image_injective hmi).injOn),
      Finset.image_val_of_injOn (fun X _ Y _ e => inl_injective (inr_injective
        (Finset.singleton_injective e))), Multiset.map_map, Multiset.map_map]
    congr 1
    · show _ = ((Finset.univ.image (linkClass L')).val.map _).map _
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun K _ => ComponentData.ext rfl ?_ rfl
      simp only [Function.comp_apply, ComponentData.map_degree,
        Finset.card_image_of_injective _ hmi, Finset.sum_image fun x _ y _ h => hmi h]
    · refine Multiset.map_congr rfl fun X _ => ComponentData.ext rfl ?_ rfl
      simp [Function.comp_apply]
      ring
  · intro C X h K hK
    obtain ⟨C', X', rfl, rfl, h'⟩ := (hL C X).1 h
    rcases Finset.mem_union.1 hK with hK | hK
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hJ
      show m (inl C') ∈ _ ↔ m (inr (inl X')) ∈ _
      rw [hmi.mem_finset_image, hmi.mem_finset_image, ← linkClass_eq_iff, ← linkClass_eq_iff,
        linkClass_eq_of_link L' h']
    · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hK
      simp only [Finset.mem_singleton, reduceCtorEq, inr.injEq, inl.injEq, false_iff]
      exact fun e => (Finset.mem_filter.1 hY).2 ⟨X', e⟩
  · intro K hK
    rcases Finset.mem_union.1 hK with hK | hK
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hJ
      refine ⟨m a, Finset.mem_image_of_mem _ ((mem_linkClass L').2 (.refl a)), fun b hb => ?_⟩
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
      exact hlink a b hb'
    · obtain ⟨Y, -, rfl⟩ := Finset.mem_image.1 hK
      exact ⟨_, Finset.mem_singleton_self _, fun b hb => by rw [Finset.mem_singleton.1 hb]⟩
  · intro a
    by_cases h : ∃ b, m b = a
    · obtain ⟨b, rfl⟩ := h
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ (Finset.mem_univ b))),
        Finset.mem_image_of_mem _ ((mem_linkClass L').2 (.refl b))⟩
    · rcases a with C | X | i
      · exact absurd ⟨inl (η.symm C), congrArg inl (η.apply_symm_apply C)⟩ h
      · refine ⟨{inr (inl X)}, Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)), Finset.mem_singleton_self _⟩
        rintro ⟨X', rfl⟩
        exact h ⟨inr (inl X'), rfl⟩
      · exact i.elim0

/-- Links that follow a bijection of circles span its renaming cylinders. -/
theorem spanned_eq_relabel (L : S.Circle → T.Circle → Prop) (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (hL : ∀ C X, L C X ↔ ε C = X) (handles : Atom S T → ℕ)
    (hh : ∀ a, handles a = 0) : spanned L handles = relabel ε hm := by
  have hid : (spanned (Eq : S.Circle → S.Circle → Prop) fun _ => 0).components =
      idComponents S := by
    have h : ∀ C : S.Circle, linkClass (Eq : S.Circle → S.Circle → Prop) (inl C) =
        linkClass (Eq : S.Circle → S.Circle → Prop) (inr (inl C)) := fun C =>
      linkClass_eq_of_link _ rfl
    rw [spanned_components_of_classes (Eq : S.Circle → S.Circle → Prop) (fun _ => 0)
      (Finset.univ.image fun C : S.Circle => ({inl C, inr (inl C)} : Finset (Atom S S)))]
    · rw [Finset.image_val_of_injOn (fun C _ C' _ e => by
        have := Finset.ext_iff.1 e (inl C)
        simpa using this), Multiset.map_map]
      simp only [idComponents, Finset.univ_eq_empty (α := Fin 0), Finset.filter_empty,
        Finset.empty_val, Multiset.map_zero, add_zero]
      exact Multiset.map_congr rfl fun C _ => ComponentData.ext rfl (by simp [cylinder]) rfl
    · rintro C _ rfl K hK
      obtain ⟨X, -, rfl⟩ := Finset.mem_image.1 hK
      simp
    · intro K hK
      obtain ⟨X, -, rfl⟩ := Finset.mem_image.1 hK
      refine ⟨inl X, Finset.mem_insert_self _ _, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rfl
      · rw [Finset.mem_singleton.1 hb, h]
    · rintro (C | C | i)
      · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ C), Finset.mem_insert_self _ _⟩
      · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ C),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · exact i.elim0
  refine Cobordism.ext ?_
  rw [spanned_components_map (Eq : S.Circle → S.Circle → Prop) L (Equiv.refl _) ε
    (fun C C' => by simp [hL]) (fun _ => 0) handles (fun a => hh _), hid, relabel_components]
  rfl

end Canon.BarNatan.Cobordism

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- Points linked to their images under a map that renames circles span renaming cylinders. -/
theorem pointSurface_eq_relabel {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    (φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram)
    (ε : (stateSmoothing hD B).Circle ≃ (stateSmoothing hD' B').Circle)
    (hm : (stateSmoothing hD' B').matching = (stateSmoothing hD B).matching)
    (hε : ∀ p, ε (closedCircleOf hD B p) = closedCircleOf hD' B' (φ p)) :
    pointSurface k hD hD' B B' (fun p q => q = φ p) =
      UndottedCob.ofCobordism (Cobordism.relabel ε hm) (UndottedCob.isUndotted_relabel ε hm) := by
  unfold pointSurface
  congr 1
  refine Cobordism.spanned_eq_relabel _ ε hm (fun C X => ⟨?_, ?_⟩) _ fun a => ?_
  · rintro ⟨p, _, rfl, rfl, rfl⟩
    exact hε p
  · rintro rfl
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨p, φ p, rfl, rfl, (hε p).symm⟩
  · rcases a with c | c | i
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun q hq =>
        Finset.notMem_empty q (Finset.filter_subset _ _ hq)
    · rfl

end Canon.LinkHomology
