import Canon.Lemmas.Jacobi.CloseStrands
import Canon.Lemmas.Jacobi.Wheeling.CircleInjective

/-!
# Opening one of several circles

Beside circles alone, a circle is a strand: rotating the legs on one component changes a diagram
by link relators at the other components, and these vanish on circles.

## Main definitions

* `SkeinStructure.LoopExpansion.openCircle κ κ' x`: a diagram with a circle at `x` as the diagram
  with a strand at `x`, when all other sites are circles.

## Main statements

* `SkeinStructure.LoopExpansion.linkRelator_eq_zero_of_circle`: link relators at circles vanish.
* `SkeinStructure.LoopExpansion.openCircle_closeStrands`: opening undoes closing.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

section relator

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind}

/-- **The link relators at a circle vanish**: they are the change of a diagram when a leg is
carried once round the circle. -/
theorem linkRelator_eq_zero_of_circle {t : S} (ht : κ t = SiteKind.circle) (D : TangleDiagram S)
    (ℓ : D.L) : linkRelator (k := k) κ t D ℓ = 0 := by
  classical
  obtain ⟨F, a, ha, h⟩ := exists_linkRelator_eq (k := k) κ t D ℓ
  rw [← h]
  obtain ⟨u, w, huw⟩ := List.append_of_mem ha
  set r := u ++ w with hr
  have hnd : (u ++ a :: w).Nodup := huw ▸ F.legs_nodup t
  have har : a ∉ r := by
    rw [hr, List.mem_append]
    rintro (hu | hw)
    · exact (List.nodup_append.mp hnd).2.2 a hu a List.mem_cons_self rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hw
  have hmem : ∀ v, v ∈ r ↔ v ∈ F.legs t ∧ v ≠ a := fun v => by
    rw [huw, hr, List.mem_append, List.mem_append, List.mem_cons]
    constructor
    · intro hv
      exact ⟨hv.imp id Or.inr, fun e => har (by rw [hr, List.mem_append]; exact e ▸ hv)⟩
    · rintro ⟨hv, hne⟩
      exact hv.imp id fun hv => hv.resolve_left hne
  have hp : (u ++ a :: w).Perm (F.legs t) := huw ▸ List.Perm.refl _
  have hpl : (a :: (u ++ w)).Perm (F.legs t) := List.perm_middle.symm.trans hp
  have e1 := of_setLegs_slide (k := k) (κ := κ) F (Or.inr ht) a u w [] (by simpa using hpl)
  have e2 := of_setLegs_slide (k := k) (κ := κ) F (Or.inr ht) a w [] u (by simpa using hp)
  simp only [List.nil_append, List.append_nil] at e1 e2
  -- the two ends of the slide differ by a rotation
  have hrot : of k κ (F.setLegs t (a :: (u ++ w))) = of k κ (F.setLegs t (u ++ w ++ [a])) := by
    have hperm : (u ++ w ++ [a]).Perm (F.legs t) :=
      (List.perm_append_singleton a (u ++ w)).trans hpl
    refine (of_iso (Iso.of_pair (D := F.setLegs t (a :: (u ++ w)))
      (E := F.setLegs t (u ++ w ++ [a])) (Equiv.refl _) (Equiv.refl _) ?_ fun s => ?_)).symm
    · have e : ∀ z, halfEdgeEquiv (Equiv.refl F.V) (Equiv.refl F.L) z = z := by
        rintro (⟨v, i⟩ | v) <;> rfl
      exact fun y => (congrArg F.graph.pair (e y)).trans (e _).symm
    · by_cases hs : s = t
      · subst hs
        rw [ht, setLegs_legs_self F hperm, setLegs_legs_self F hpl]
        refine List.IsRotated.symm ?_
        erw [List.map_id]
        refine ⟨1, ?_⟩
        exact (List.rotate_cons_succ ..).trans (List.rotate_zero _)
      · rw [setLegs_legs_of_ne F _ hs, setLegs_legs_of_ne F _ hs]
        exact SiteKind.SameLegs.of_eq _ (List.map_id _).symm
  have hsum : (r.map (slideTerm k κ F t a (r.filterMap (F.keepLeg a)))).sum = 0 := by
    rw [← neg_eq_zero, hr, List.map_append, List.sum_append, neg_add, ← e1, ← e2,
      sub_add_sub_cancel, hrot, sub_self]
  rw [← hsum, ← List.sum_toFinset _ (List.nodup_append.mpr
    ⟨(List.nodup_append.mp hnd).1, (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2,
      fun x hx y hy => (List.nodup_append.mp hnd).2.2 x hx y (List.mem_cons_of_mem a hy)⟩),
    linkRelator]
  refine (Finset.sum_filter (fun v : {v : F.L // v ≠ a} => v.1 ∈ F.legs t) _).symm.trans
    (Finset.sum_bij (fun v _ => v.1) (fun v hv => ?_) (fun v _ v' _ e => Subtype.ext e)
      (fun v hv => ?_) fun v hv => ?_)
  · rw [List.mem_toFinset, hmem]
    exact ⟨(Finset.mem_filter.mp hv).2, v.2⟩
  · rw [List.mem_toFinset, hmem] at hv
    exact ⟨⟨v, hv.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩
  · rw [slideTerm, dif_pos v.2]
    refine congrArg (of k κ) ?_
    have hself : F.setLegs t (u ++ a :: w) = F := by rw [← huw, setLegs_self]
    refine (fuse_congr hself HEq.rfl HEq.rfl v.2 v.2).symm.trans
      ((setLegs_fuse F t hp v.1 a v.2).trans ?_)
    congr 1
    rw [hr]
    simp only [List.filterMap_append, List.filterMap_cons, keepLeg_self]

end relator

section opening

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S] {x : S}
  {κ κ' : S → SiteKind}

/-- The hypotheses on the sites: `x` is a strand of `κ` and a circle of `κ'`, and all other
sites are circles of both. -/
structure IsOpening (x : S) (κ κ' : S → SiteKind) : Prop where
  strand : κ x = SiteKind.interval
  circle : κ' x = SiteKind.circle
  others : ∀ t, t ≠ x → κ t = SiteKind.circle ∧ κ' t = SiteKind.circle

/-- The sites of `κ` become those of `κ'` by closing `x`. -/
theorem IsOpening.closable (h : IsOpening x κ κ') (s : S) :
    κ' s = κ s ∨ (κ s = SiteKind.interval ∧ κ' s = SiteKind.circle) := by
  by_cases hs : s = x
  · subst hs
    exact Or.inr ⟨h.strand, h.circle⟩
  · exact Or.inl ((h.others s hs).2.trans (h.others s hs).1.symm)

/-- Diagrams that agree after closing `x` agree. -/
theorem IsOpening.of_eq_of_iso (h : IsOpening x κ κ') {D E : TangleDiagram S} (hDE : Iso κ' D E) :
    of k κ E = of k κ D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := hDE
  have hrot : (E.legs x).IsRotated ((D.legs x).map g) := by
    have := hlegs x
    rwa [h.circle] at this
  obtain ⟨n, hn⟩ := hrot
  have hL : ((D.legs x).map g).Perm (E.legs x) := hn ▸ List.rotate_perm _ _
  have hiso : Iso κ D (E.setLegs x ((D.legs x).map g)) := by
    refine ⟨f, g, hgraph, fun t => ?_⟩
    by_cases ht : t = x
    · subst ht
      rw [h.strand, setLegs_legs_self E hL]
      rfl
    · rw [setLegs_legs_of_ne E _ ht, (h.others t ht).1, ← (h.others t ht).2]
      exact hlegs t
  have h1 := of_setLegs_rotate_sub_mem (k := k) (Or.inl h.strand) ⊥
    (fun D t ℓ hts => (Submodule.mem_bot k).mpr
      (linkRelator_eq_zero_of_circle (h.others t hts).1 D ℓ)) E (List.Perm.refl _) n
  rw [setLegs_self, hn, Submodule.mem_bot, sub_eq_zero] at h1
  rw [h1, of_iso hiso]

variable (k) in
/-- A diagram with a circle at `x`, as the diagram with a strand at `x`. -/
def openCircle (h : IsOpening x κ κ') : TangleSpace k κ' →ₗ[k] TangleSpace k κ :=
  lift (fun D => of k κ D) (fun _ _ hDE => h.of_eq_of_iso hDE)
    (fun D v _ _ hij => of_swapSlots D v hij) (fun D _ _ hD hvw => of_ihx D hD hvw)
    (fun D t _ _ _ _ hpq _ hl => by
      refine of_stu D hpq ?_ hl
      by_cases ht : t = x
      · exact Or.inl (ht ▸ h.strand)
      · exact Or.inr (h.others t ht).1)
    (fun D t ℓ ht _ => by
      exfalso
      by_cases hts : t = x
      · rw [hts, h.circle] at ht
        cases ht
      · rw [(h.others t hts).2] at ht
        cases ht)

/-- The value of opening on a diagram. -/
@[simp]
theorem openCircle_of (h : IsOpening x κ κ') (D : TangleDiagram S) :
    openCircle k h (of k κ' D) = of k κ D :=
  lift_of _ _ _ _ _ _ D

/-- Opening undoes closing. -/
theorem openCircle_closeStrands (h : IsOpening x κ κ') (f : TangleSpace k κ) :
    openCircle k h (closeStrands k κ κ' h.closable f) = f :=
  LinearMap.congr_fun (hom_ext (f := openCircle k h ∘ₗ closeStrands k κ κ' h.closable)
    (g := LinearMap.id) fun D => by simp) f

end opening

end SkeinStructure.LoopExpansion

end
