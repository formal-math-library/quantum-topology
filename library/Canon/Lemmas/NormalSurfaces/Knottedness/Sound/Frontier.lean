/-
The frontier of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Purge
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenStage

/-!
# The frontier of a product part

The glued regions between a product part and the other cells are sides of the product part. Their
verticals are the darts of the set on verticals or glued to verticals: a bridge of the frontier is
one of them, and going round a bridge one comes from one side of the frontier back to it.

## Main definitions

* `PatternedComplex.IsFrontier`: the regions between the cells of a product part and the others.
* `PatternedComplex.IsFrontier.verticalDarts`: their verticals.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

/-- The set `W` is the frontier of the product part of the verticals `V`, which cut open along it
passes the test for being left out. -/
structure IsFrontier (C : PatternedComplex) (V W : Finset (Fin C.size)) : Prop where
  /-- The regions may be unglued. -/
  isUngluable : C.IsUngluable W
  /-- They lie between the part and the other cells. -/
  mem_iff : ∀ d, d ∈ W ↔
    C.kind d = .glued ∧ ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V)
  /-- The ends of the part are lakes. -/
  kind_end : ∀ d ∈ V, C.kind (C.flip (C.next d)) = .lake
  /-- The other edges of a side are no verticals. -/
  next_not_mem : ∀ d ∈ V, C.next d ∉ V
  /-- Cut open, each component passes the test. -/
  useful : ∀ d ∈ V, (C.unglue isUngluable).glue d ∈ V ∧
    ∃ h : (C.unglue isUngluable).IsProductSet (baseComponent (C := C.unglue isUngluable) V d),
      IsUsefulBase _ _ h

namespace IsFrontier

variable {C : PatternedComplex} {V W : Finset (Fin C.size)} (hF : C.IsFrontier V W)
include hF

/-- A vertical is one from both ends. -/
theorem flip_mem {d : Fin C.size} (hd : d ∈ V) : C.flip d ∈ V := by
  obtain ⟨-, h, -⟩ := hF.useful d hd
  exact baseComponent_subset (C := C.unglue hF.isUngluable) V d
    (h.flip_mem d (self_mem_baseComponent (C := C.unglue hF.isUngluable) hd))

/-- The other vertical of a side. -/
theorem next_next_mem {d : Fin C.size} (hd : d ∈ V) : C.next (C.next d) ∈ V := by
  obtain ⟨-, h, -⟩ := hF.useful d hd
  exact baseComponent_subset (C := C.unglue hF.isUngluable) V d
    (h.next_next_mem d (self_mem_baseComponent (C := C.unglue hF.isUngluable) hd))

/-- The sides have four edges. -/
theorem rim {d : Fin C.size} (hd : d ∈ V) : C.next (C.next (C.next (C.next d))) = d := by
  obtain ⟨-, h, -⟩ := hF.useful d hd
  exact h.rim d (self_mem_baseComponent (C := C.unglue hF.isUngluable) hd)

/-- The two verticals of a side differ. -/
theorem next_next_ne {d : Fin C.size} (hd : d ∈ V) : C.next (C.next d) ≠ d := by
  obtain ⟨-, h, -⟩ := hF.useful d hd
  exact h.next_next_ne d (self_mem_baseComponent (C := C.unglue hF.isUngluable) hd)

/-- The sides are in the part. -/
theorem next_mem_productDarts {d : Fin C.size} (hd : d ∈ V) :
    C.next d ∈ C.productDarts V := by
  simp only [productDarts, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨C.flip d, hF.flip_mem hd, rfl⟩)

omit hF in
/-- A vertical is in the part. -/
theorem mem_productDarts {d : Fin C.size} (hd : d ∈ V) : d ∈ C.productDarts V := by
  simp only [productDarts, Finset.mem_union]
  exact Or.inl (Or.inl hd)

/-- A glued dart of the part is on a side. -/
theorem cases_of_glued {d : Fin C.size} (hd : d ∈ C.productDarts V) (hk : C.kind d = .glued) :
    d ∈ V ∨ ∃ u ∈ V, d = C.next u := by
  simp only [productDarts, Finset.mem_union, Finset.mem_image] at hd
  rcases hd with (h | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨C.flip v, hF.flip_mem hv, (C.next_flip v).symm⟩
  · have := hF.kind_end _ (hF.flip_mem hv)
    rw [C.next_flip, ← kind_rot, hk] at this
    cases this

/-- A bridge in the part is on a vertical. -/
theorem mem_of_bridge {d : Fin C.size} (hd : d ∈ C.productDarts V) (hk : C.kind d = .glued)
    (hf : C.kind (C.flip d) = .glued) : d ∈ V := by
  refine (hF.cases_of_glued hd hk).resolve_right ?_
  rintro ⟨u, hu, rfl⟩
  rw [hF.kind_end u hu] at hf
  cases hf

/-- A frontier region is the side of the part or glued to one. -/
theorem mem_or_glue_mem {d : Fin C.size} (hd : d ∈ W) :
    d ∈ C.productDarts V ∨ C.glue d ∈ C.productDarts V := by
  by_contra hne
  push Not at hne
  exact ((hF.mem_iff d).1 hd).2 ⟨fun h => absurd h hne.1, fun h => absurd h hne.2⟩

/-- The verticals of the frontier. -/
def verticalDarts (_hF : C.IsFrontier V W) : Finset (Fin C.size) :=
  W.filter fun d => d ∈ V ∨ C.glue d ∈ V

/-- The verticals of the frontier, spelt out. -/
theorem mem_verticalDarts {d : Fin C.size} :
    d ∈ hF.verticalDarts ↔ d ∈ W ∧ (d ∈ V ∨ C.glue d ∈ V) :=
  Finset.mem_filter

/-- They are on the frontier. -/
theorem verticalDarts_subset : hF.verticalDarts ⊆ W :=
  Finset.filter_subset _ _

/-- They are closed under the gluing. -/
theorem glue_mem_verticalDarts {d : Fin C.size} (hd : d ∈ hF.verticalDarts) :
    C.glue d ∈ hF.verticalDarts := by
  rw [mem_verticalDarts] at hd ⊢
  exact ⟨hF.isUngluable.glue_mem _ hd.1, by rw [C.glue_glue]; exact hd.2.symm⟩

/-- The next but one along a glued rim runs against the gluing. -/
theorem glue_next_next {d : Fin C.size} (hd : d ∈ W) :
    C.next (C.next (C.glue (C.next (C.next d)))) = C.glue d := by
  have hk := hF.isUngluable.kind _ hd
  have h₁ := C.next_glue_next (C.next d) (by rw [next_apply, C.kind_next, hk])
  have h₂ := C.next_glue_next d hk
  exact (congrArg C.next h₁).trans h₂

/-- A region of the frontier on a vertical has four edges. -/
theorem rim_verticalDarts {d : Fin C.size} (hd : d ∈ hF.verticalDarts) :
    C.next (C.next (C.next (C.next d))) = d := by
  obtain ⟨hdW, hv | hv⟩ := hF.mem_verticalDarts.1 hd
  · exact hF.rim hv
  · have hW₂ := hF.isUngluable.next_mem _ (hF.isUngluable.next_mem _ hdW)
    have h₁ := hF.glue_next_next hdW
    have h₂ := hF.glue_next_next hW₂
    refine C.glue.injective (C.next.injective (C.next.injective ?_))
    rw [h₂]
    refine C.next.injective (C.next.injective ?_)
    rw [h₁, hF.rim hv]

/-- The other vertical of a frontier region. -/
theorem next_next_mem_verticalDarts {d : Fin C.size} (hd : d ∈ hF.verticalDarts) :
    C.next (C.next d) ∈ hF.verticalDarts := by
  obtain ⟨hdW, hv⟩ := hF.mem_verticalDarts.1 hd
  refine hF.mem_verticalDarts.2
    ⟨hF.isUngluable.next_mem _ (hF.isUngluable.next_mem _ hdW), hv.imp hF.next_next_mem fun h => ?_⟩
  have h₁ := hF.glue_next_next hdW
  have : C.glue (C.next (C.next d)) = C.next (C.next (C.glue d)) := by
    refine C.next.injective (C.next.injective ?_)
    rw [h₁, hF.rim h]
  rw [this]
  exact hF.next_next_mem h

/-- The two verticals of a frontier region differ. -/
theorem next_next_ne_verticalDarts {d : Fin C.size} (hd : d ∈ hF.verticalDarts) :
    C.next (C.next d) ≠ d := by
  obtain ⟨hdW, hv | hv⟩ := hF.mem_verticalDarts.1 hd
  · exact hF.next_next_ne hv
  · intro e
    have h₁ := hF.glue_next_next hdW
    rw [e] at h₁
    exact hF.next_next_ne hv h₁

/-- Of two neighbours one is a vertical. -/
theorem next_mem_or {d : Fin C.size} (hd : d ∈ W) :
    d ∈ hF.verticalDarts ∨ C.next d ∈ hF.verticalDarts := by
  have hk := hF.isUngluable.kind _ hd
  rcases hF.mem_or_glue_mem hd with hp | hp
  · rcases hF.cases_of_glued hp hk with hv | ⟨u, hu, rfl⟩
    · exact Or.inl (hF.mem_verticalDarts.2 ⟨hd, Or.inl hv⟩)
    · exact Or.inr (hF.mem_verticalDarts.2
        ⟨hF.isUngluable.next_mem _ hd, Or.inl (hF.next_next_mem hu)⟩)
  · rcases hF.cases_of_glued hp ((C.kind_glue d).trans hk) with hv | ⟨u, hu, he⟩
    · exact Or.inl (hF.mem_verticalDarts.2 ⟨hd, Or.inr hv⟩)
    · refine Or.inr (hF.mem_verticalDarts.2 ⟨hF.isUngluable.next_mem _ hd, Or.inr ?_⟩)
      have h₁ := C.next_glue_next d hk
      rw [he] at h₁
      rwa [show C.glue (C.next d) = u from C.next.injective h₁]

/-- After a vertical comes none. -/
theorem next_not_mem_verticalDarts {d : Fin C.size} (hd : d ∈ hF.verticalDarts) :
    C.next d ∉ hF.verticalDarts := by
  intro hn
  obtain ⟨hdW, hv⟩ := hF.mem_verticalDarts.1 hd
  obtain ⟨hnW, hv'⟩ := hF.mem_verticalDarts.1 hn
  have h₁ := C.next_glue_next d (hF.isUngluable.kind _ hdW)
  rcases hv with hv | hv <;> rcases hv' with hv' | hv'
  · exact hF.next_not_mem _ hv hv'
  · exact ((hF.mem_iff _).1 hnW).2
      ⟨fun _ => mem_productDarts hv', fun _ => hF.next_mem_productDarts hv⟩
  · refine ((hF.mem_iff _).1 hnW).2 ⟨fun _ => ?_, fun _ => mem_productDarts hv'⟩
    have e : C.glue (C.next d) = C.next (C.next (C.next (C.glue d))) :=
      C.next.injective (h₁.trans (hF.rim hv).symm)
    rw [e]
    exact hF.next_mem_productDarts (hF.next_next_mem hv)
  · exact hF.next_not_mem _ hv' (h₁ ▸ hv)

variable (hs : C.HasSteadyBridges)
include hs

/-- Bridges of the frontier are verticals. -/
theorem pinch_mem {d : Fin C.size} (hd : C.IsPinchDart W d) : d ∈ hF.verticalDarts := by
  have hk := hF.isUngluable.kind _ hd.1
  refine hF.mem_verticalDarts.2 ⟨hd.1, ?_⟩
  rcases hF.mem_or_glue_mem hd.1 with hp | hp
  · exact Or.inl (hF.mem_of_bridge hp hk hd.2)
  · exact Or.inr (hF.mem_of_bridge hp ((C.kind_glue d).trans hk) ((hs d hk).trans hd.2))

/-- The sides of the frontier meet no cap. -/
theorem kind_flip_ne_cap (hV : ∀ d ∈ V, C.kind d ≠ .cap) : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap :=
  kind_flip_ne_cap_of_product hF.isUngluable hs hV (fun _ hd => hF.mem_or_glue_mem hd)
    fun d hd => (hF.useful d hd).2.1

/-- An end at a lake side is marked. -/
theorem mark_next_of_lake {u : Fin C.size} (hu : u ∈ V) (hk : C.kind u = .lake) :
    C.mark (C.next u) = true := by
  obtain ⟨-, hp, hU⟩ := hF.useful u hu
  have hm := hU.fullEnds u (self_mem_baseComponent (C := C.unglue hF.isUngluable) hu)
  have hnW : u ∉ W := hF.isUngluable.not_mem (by rw [hk]; exact RegionKind.noConfusion)
  rw [show (C.unglue hF.isUngluable).kind u = C.kind u from kind_unglue_of_not_mem _ hnW, hk] at hm
  have hm' : (C.unglue hF.isUngluable).mark (C.next u) = true := hm.trans (decide_eq_true rfl)
  rw [mark_unglue, hF.isUngluable.isUnglueMarked_iff hs] at hm'
  rcases hm' with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd ((hF.isUngluable.next_mem_iff u).1 h) hnW
  · have := hF.isUngluable.kind _ h
    rw [hF.kind_end u hu] at this
    cases this

/-- At a vertical at a lake the edge leaving the head is marked. -/
theorem mark_corner_lake (hV : ∀ d ∈ V, C.kind d ≠ .cap) (h : C.IsThickenable W) {d : Fin C.size}
    (hd : d ∈ hF.verticalDarts) (hf : C.kind (C.flip d) ≠ .glued) :
    C.mark (C.rot (C.next d)) = true := by
  obtain ⟨hdW, hv | hv⟩ := hF.mem_verticalDarts.1 hd
  · have hu := hF.flip_mem hv
    have hu₂ := hF.next_next_mem hu
    have hk : C.kind (C.next (C.next (C.flip d))) = .lake := by
      rw [next_apply, C.kind_next, next_apply, C.kind_next]
      exact kind_eq_lake_of_ne hf (hV _ hu)
    have := hF.mark_next_of_lake hs hu₂ hk
    rw [← C.mark_flip]
    have e : C.flip (C.rot (C.next d)) = C.next (C.next (C.next (C.flip d))) := by
      refine C.next.injective ?_
      rw [hF.rim hu, C.next_flip, next_apply, C.rot_rot_rot]
    rw [e]
    exact this
  · rw [h.mark_corner d hdW, ← C.next_flip]
    refine hF.mark_next_of_lake hs (hF.flip_mem hv) (kind_eq_lake_of_ne ?_ (hV _ (hF.flip_mem hv)))
    rw [hs d (hF.isUngluable.kind _ hdW)]
    exact hf

/-- **Round a bridge one comes back to the side from which one started**, not to the other. -/
theorem boundaryMate_ne_glue {d : Fin C.size} (hd : C.IsPinchDart W d) :
    (C.unglue hF.isUngluable).boundaryMate d ≠ C.glue d := by
  have hk := hF.isUngluable.kind _ hd.1
  obtain ⟨(x : Fin C.size), ⟨hxk, hfk, hxP⟩, hxe⟩ := exists_apply_eq_chainEnd
    (C.unglue hF.isUngluable).flip_flip (C.unglue hF.isUngluable).flip_ne
    (C.unglue hF.isUngluable).glue_glue
    (glue_eq_self_iff.2 (show (C.unglue hF.isUngluable).kind d ≠ .glued by
      rw [kind_unglue_of_mem _ hd.1]; exact RegionKind.noConfusion))
    (P := fun x : Fin C.size => C.kind x = .glued ∧ C.kind (C.flip x) = .glued ∧
      (x ∈ C.productDarts V ↔ d ∈ C.productDarts V)) ⟨hk, hd.2, Iff.rfl⟩
    fun (x : Fin C.size) ⟨hxk, hfk, hxP⟩ hne => by
      have hxW : C.flip x ∉ W := fun hxW => hne ((glue_unglue _ _).trans (if_pos hxW))
      have hiff : C.flip x ∈ C.productDarts V ↔ C.glue (C.flip x) ∈ C.productDarts V :=
        not_not.1 fun h => hxW ((hF.mem_iff _).2 ⟨hfk, h⟩)
      have hflip : C.flip x ∈ C.productDarts V ↔ x ∈ C.productDarts V :=
        ⟨fun h => by
          simpa [C.flip_flip] using mem_productDarts (C := C)
            (hF.flip_mem (hF.mem_of_bridge h hfk (by rw [C.flip_flip]; exact hxk))),
          fun h => mem_productDarts (hF.flip_mem (hF.mem_of_bridge h hxk hfk))⟩
      have e : (C.unglue hF.isUngluable).glue (C.flip x) = C.glue (C.flip x) :=
        (glue_unglue _ _).trans (if_neg hxW)
      exact e.symm ▸ ⟨(C.kind_glue _).trans hfk,
        (hs _ hfk).trans (by rw [C.flip_flip]; exact hxk), hiff.symm.trans (hflip.trans hxP)⟩
  change C.flip x = (C.unglue hF.isUngluable).boundaryMate d at hxe
  rw [← hxe]
  intro e
  refine ((hF.mem_iff d).1 hd.1).2 ?_
  rw [← e, ← hxP]
  exact ⟨fun h => mem_productDarts (hF.flip_mem (hF.mem_of_bridge h hxk hfk)), fun h => by
    simpa [C.flip_flip] using mem_productDarts (C := C)
      (hF.flip_mem (hF.mem_of_bridge h hfk (by rw [C.flip_flip]; exact hxk)))⟩

omit hF in
/-- **A stage cut open along regions that meet no cap keeps lakes and caps apart.** -/
theorem _root_.NormalSurfaces.Knottedness.PatternedComplex.IsUngluable.hasSeparateCaps_unglue
    (hW : C.IsUngluable W) (hlc : ∀ d, C.kind d = .lake → C.kind (C.flip d) ≠ .cap)
    (hcap : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap) : (C.unglue hW).HasSeparateCaps := by
  intro (d : Fin C.size) (hd : (C.unglue hW).kind d = .lake)
  have h0 : C.kind d ≠ .cap ∧ C.kind (C.flip d) ≠ .cap := by
    by_cases h : d ∈ W
    · exact ⟨by rw [hW.kind d h]; exact RegionKind.noConfusion, hcap d h⟩
    · rw [kind_unglue_of_not_mem _ h] at hd
      exact ⟨by rw [hd]; exact RegionKind.noConfusion, hlc d hd⟩
  obtain ⟨(x : Fin C.size), hx, hxe⟩ := exists_apply_eq_chainEnd
    (C.unglue hW).flip_flip (C.unglue hW).flip_ne (C.unglue hW).glue_glue
    (glue_eq_self_iff.2 (show (C.unglue hW).kind d ≠ .glued by
      rw [hd]; exact RegionKind.noConfusion))
    (P := fun x : Fin C.size => C.kind x ≠ .cap ∧ C.kind (C.flip x) ≠ .cap) h0
    fun (x : Fin C.size) hx hne => by
      have hxW : C.flip x ∉ W := fun hxW => hne ((glue_unglue _ _).trans (if_pos hxW))
      have e : (C.unglue hW).glue (C.flip x) = C.glue (C.flip x) :=
        (glue_unglue _ _).trans (if_neg hxW)
      have hfk : C.kind (C.flip x) = .glued := by
        by_contra h
        exact hne (e.trans (C.glue_eq_self h))
      refine e.symm ▸ ⟨by rw [C.kind_glue, hfk]; exact RegionKind.noConfusion, ?_⟩
      rw [hs _ hfk, C.flip_flip]
      exact hx.1
  change C.flip x = (C.unglue hW).boundaryMate d at hxe
  have hfix : (C.unglue hW).kind ((C.unglue hW).boundaryMate d) ≠ .glued :=
    glue_eq_self_iff.1 (chainEnd_spec (C.unglue hW).flip_flip (C.unglue hW).flip_ne
      (C.unglue hW).glue_glue (glue_eq_self_iff.2 (show (C.unglue hW).kind d ≠ .glued by
        rw [hd]; exact RegionKind.noConfusion))).2.1
  rw [← hxe] at hfix ⊢
  by_cases hxW : C.flip x ∈ W
  · exact kind_unglue_of_mem _ hxW
  · rw [kind_unglue_of_not_mem _ hxW] at hfix ⊢
    exact kind_eq_lake_of_ne hfix hx.2

end IsFrontier

/-- The sides of a plated product part end at lakes, and no two verticals follow each other. -/
theorem IsProductSet.plated_verticals {C : PatternedComplex} {V : Finset (Fin C.size)} (hV :
    C.IsProductSet V)
    (D : C.PlateData) {P : Finset (Fin C.size)} {d : Fin (C.plated D).size}
    (hd : d ∈ (D.verticals V P).map D.dartNumber.toEmbedding) :
    (C.plated D).kind ((C.plated D).flip ((C.plated D).next d)) = .lake ∧
      (C.plated D).next d ∉ (D.verticals V P).map D.dartNumber.toEmbedding := by
  classical
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hd
  rw [Equiv.coe_toEmbedding, PlateData.plated_next_apply, PlateData.plated_flip_apply,
    PlateData.plated_kind_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [PlateData.verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases u with x | ⟨i, j⟩ | ⟨i, b⟩
  · exact ⟨hV.kind_end _ hu, hV.next_not_mem _ hu⟩
  · obtain ⟨hj | hj, -⟩ := hu <;> subst hj <;>
      simp [PlateData.plateNext, PlateData.plateFlip, PlateData.plateKind]
  · exact absurd hu id

end NormalSurfaces.Knottedness.PatternedComplex
