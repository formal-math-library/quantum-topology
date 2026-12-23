/-
The regions between a product part and the rest of a complex, and the components left when they
are unglued.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# The frontier of a product part

The frontier consists of the glued regions with the product part on one side only. When it is
unglued the product part is glued to itself, its ends are still full, as the frontier meets them in
marked seams, and each component of its base is a product part on its own.

## Main definitions

* `PatternedComplex.frontier`: the glued darts on one side of the product part.

## Main results

* `IsProductSet.isUngluable_frontier`, `IsProductSet.isProductSet_unglue`,
  `IsProductSet.glue_unglue_mem`, `IsProductSet.hasFullEnds_unglue`.
* `IsProductSet.isProductSet_baseComponent` and the like: one component.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

variable (C V) in
open scoped Classical in
/-- The glued darts of the product part that are glued to the rest, and their partners. -/
noncomputable def frontier : Finset (Fin C.size) :=
  univ.filter fun d => C.kind d = .glued ∧
    ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V)

/-- A dart is in the frontier when it is glued and just one of it and its partner is in the
product part. -/
theorem mem_frontier {d : Fin C.size} : d ∈ C.frontier V ↔ C.kind d = .glued ∧
    ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V) := by
  classical
  simp [frontier]

namespace IsProductSet

variable (hV : C.IsProductSet V)
include hV

omit hV in
/-- The cells of a product part hold whole tails. -/
theorem rot_mem_productDarts_iff (d : Fin C.size) :
    C.rot d ∈ C.productDarts V ↔ d ∈ C.productDarts V :=
  ⟨fun h => C.rot_rot_rot d ▸ rot_mem_productDarts (rot_mem_productDarts h), rot_mem_productDarts⟩

/-- The cells of a product part hold whole edges. -/
theorem flip_mem_productDarts_iff (d : Fin C.size) :
    C.flip d ∈ C.productDarts V ↔ d ∈ C.productDarts V :=
  ⟨fun h => C.flip_flip d ▸ hV.flip_mem_productDarts h, hV.flip_mem_productDarts⟩

/-- The cells of a product part hold whole regions. -/
theorem next_mem_productDarts_iff (d : Fin C.size) :
    C.next d ∈ C.productDarts V ↔ d ∈ C.productDarts V := by
  rw [next_apply, rot_mem_productDarts_iff, hV.flip_mem_productDarts_iff]

/-- The darts of one region are in the product part together. -/
theorem iterate_next_mem_productDarts_iff (d : Fin C.size) (n : ℕ) :
    C.next^[n] d ∈ C.productDarts V ↔ d ∈ C.productDarts V := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => rw [Function.iterate_succ_apply', hV.next_mem_productDarts_iff, ih]

/-- **The frontier may be unglued.** -/
theorem isUngluable_frontier : C.IsUngluable (C.frontier V) where
  kind d hd := (mem_frontier.1 hd).1
  next_mem d hd := by
    obtain ⟨hk, hne⟩ := mem_frontier.1 hd
    refine mem_frontier.2 ⟨(C.kind_next d).trans hk, ?_⟩
    rwa [hV.next_mem_productDarts_iff, ← hV.next_mem_productDarts_iff (C.glue (C.next d)),
      show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hk]
  glue_mem d hd := by
    obtain ⟨hk, hne⟩ := mem_frontier.1 hd
    exact mem_frontier.2 ⟨(C.kind_glue d).trans hk, by rwa [C.glue_glue, Iff.comm]⟩

/-- A glued vertical off the frontier is glued to a vertical. -/
theorem glue_mem_of_not_frontier {d : Fin C.size} (hd : d ∈ V) (hk : C.kind d = .glued)
    (hnf : d ∉ C.frontier V) : C.glue d ∈ V := by
  refine hV.glue_mem d hd ((not_not.1 fun h => hnf (mem_frontier.2 ⟨hk, h⟩)).1 ?_)
  exact mem_union_left _ (mem_union_left _ hd)

/-- With the frontier unglued the verticals are still those of a product part. -/
theorem isProductSet_unglue : (C.unglue hV.isUngluable_frontier).IsProductSet V where
  flip_mem := hV.flip_mem
  rim := hV.rim
  next_next_mem := hV.next_next_mem
  next_next_ne := hV.next_next_ne
  next_not_mem := hV.next_not_mem
  kind_end d hd := (kind_unglue_of_not_mem _ fun h => by
    have := hV.isUngluable_frontier.kind _ h
    exact absurd ((hV.kind_end d hd).symm.trans this) (by decide)).trans (hV.kind_end d hd)
  glue_mem := fun (d : Fin C.size) hd hg => by
    change (if d ∈ C.frontier V then d else C.glue d) ∈ C.productDarts V at hg
    change (if d ∈ C.frontier V then d else C.glue d) ∈ V
    split_ifs at hg ⊢ with h
    exacts [hd, hV.glue_mem d hd hg]

/-- **With the frontier unglued the product part is glued to itself.** -/
theorem glue_unglue_mem : ∀ d ∈ V, (C.unglue hV.isUngluable_frontier).glue d ∈ V := fun d hd => by
  rw [glue_unglue]
  split_ifs with h
  · exact hd
  · by_cases hk : C.kind d = .glued
    · exact hV.glue_mem_of_not_frontier hd hk h
    · rwa [C.glue_eq_self hk]

/-- **With the frontier unglued the ends are still full.** -/
theorem hasFullEnds_unglue (hfull : C.HasFullEnds V) (hcap : ∀ d ∈ V, C.kind d ≠ .cap) :
    (C.unglue hV.isUngluable_frontier).HasFullEnds V := by
  intro d hd
  have hW := hV.isUngluable_frontier
  set W := C.frontier V with hWdef
  have hlake : ∀ v ∈ V, C.flip (C.next v) ∉ W := fun v hv h =>
    absurd ((hV.kind_end v hv).symm.trans (hW.kind _ h)) (by decide)
  change (C.unglue hW).mark (C.next d) = decide ((C.unglue hW).kind d = .lake)
  by_cases hdW : d ∈ W
  · rw [kind_unglue_of_mem hW hdW, decide_eq_true rfl, mark_unglue]
    exact .inr ⟨C.next d, C.flip (C.next d), Setoid.refl' _ _, circleSetoid_left _ _ _,
      hW.next_mem d hdW, hlake d hd, hV.kind_end d hd⟩
  · rw [kind_unglue_of_not_mem hW hdW]
    cases hk : C.kind d with
    | cap => exact absurd hk (hcap d hd)
    | lake =>
      rw [decide_eq_true rfl]
      exact mark_unglue_of_mark hW (by rw [hfull d hd, hk]; rfl)
    | glued =>
      rw [decide_eq_false (by decide), ← Bool.not_eq_true, mark_unglue]
      rintro (h | ⟨x, y, hdx, -, hx, -, -⟩)
      · rw [hfull d hd, hk] at h
        exact absurd h (by decide)
      set g := C.glue d
      have hg : g ∈ V := hV.glue_mem_of_not_frontier hd hk hdW
      have hback : C.glue (C.next d) = C.next (C.next (C.next g)) := by
        refine C.next.injective ?_
        rw [hV.rim g hg]
        exact C.next_glue_next d hk
      have hend : C.kind (C.flip (C.glue (C.next d))) = .lake := by
        rw [hback]
        exact hV.kind_end _ (hV.next_next_mem g hg)
      have hnW : C.next d ∉ W := fun h => hdW ((hW.next_mem_iff d).1 h)
      have hfix : ∀ {v}, C.kind v = .lake → hW.keptGlue v = v := fun hv =>
        (hW.keptGlue_eq_self_iff _).2 (.inr (by simp [hv]))
      have h₁ : hW.splitEdgeSetoid (C.next d) (C.flip (C.next d)) := circleSetoid_left _ _ _
      have h₂ : hW.splitEdgeSetoid (C.next d) (C.flip (C.glue (C.next d))) := by
        have e := circleSetoid_right C.flip hW.keptGlue (C.next d)
        rw [hW.keptGlue_apply, if_neg hnW] at e
        exact Setoid.trans' _ e (circleSetoid_left _ _ _)
      have huniq : ∀ {v}, hW.keptGlue v = v → hW.splitEdgeSetoid (C.next d) v →
          v = C.flip (C.next d) ∨ v = chainEnd C.flip hW.keptGlue C.flip_flip C.flip_ne
            hW.keptGlue_keptGlue (C.flip (C.next d)) := fun hv e =>
        eq_or_eq_chainEnd C.flip_flip C.flip_ne hW.keptGlue_keptGlue (hfix (hV.kind_end d hd)) hv
          (Setoid.trans' _ (Setoid.symm' _ h₁) e)
      have hne : C.flip (C.glue (C.next d)) ≠ C.flip (C.next d) := fun e =>
        (C.glue_ne_iff _).2 ((C.kind_next d).trans hk) (C.flip.injective e)
      have hxk := hW.kind x hx
      rcases huniq ((hW.keptGlue_eq_self_iff x).2 (.inl hx)) hdx with e | e
      · rw [e, hV.kind_end d hd] at hxk
        cases hxk
      · rw [e, ← (huniq (hfix hend) h₂).resolve_left hne, hend] at hxk
        cases hxk

omit hV in
/-- Membership in a component. -/
theorem mem_baseComponent {d e : Fin C.size} :
    e ∈ C.baseComponent V d ↔ e ∈ V ∧ Relation.EqvGen (C.BaseStep V) d e := by
  classical
  simp only [baseComponent, mem_filter]

omit hV in
/-- The gluing keeps a component of a part glued to itself. -/
theorem glue_mem_baseComponent (hglue : ∀ d ∈ V, C.glue d ∈ V) {d e : Fin C.size}
    (he : e ∈ C.baseComponent V d) : C.glue e ∈ C.baseComponent V d := by
  obtain ⟨heV, hde⟩ := mem_baseComponent.1 he
  exact mem_baseComponent.2 ⟨hglue e heV,
    hde.trans _ _ _ (.rel _ _ ⟨heV, hglue e heV, .inr (.inr rfl)⟩)⟩

/-- **A component is a product part.** -/
theorem isProductSet_baseComponent (hglue : ∀ d ∈ V, C.glue d ∈ V) (v : Fin C.size) :
    C.IsProductSet (C.baseComponent V v) where
  flip_mem d hd := by
    obtain ⟨hdV, hr⟩ := mem_baseComponent.1 hd
    exact mem_baseComponent.2 ⟨hV.flip_mem d hdV,
      hr.trans _ _ _ (.rel _ _ ⟨hdV, hV.flip_mem d hdV, .inl rfl⟩)⟩
  rim d hd := hV.rim d (mem_baseComponent.1 hd).1
  next_next_mem d hd := by
    obtain ⟨hdV, hr⟩ := mem_baseComponent.1 hd
    exact mem_baseComponent.2 ⟨hV.next_next_mem d hdV,
      hr.trans _ _ _ (.rel _ _ ⟨hdV, hV.next_next_mem d hdV, .inr (.inl rfl)⟩)⟩
  next_next_ne d hd := hV.next_next_ne d (mem_baseComponent.1 hd).1
  next_not_mem d hd h := hV.next_not_mem d (mem_baseComponent.1 hd).1 (mem_baseComponent.1 h).1
  kind_end d hd := hV.kind_end d (mem_baseComponent.1 hd).1
  glue_mem d hd _ := glue_mem_baseComponent hglue hd

omit hV in
/-- The ends of a component are full. -/
theorem hasFullEnds_baseComponent (hfull : C.HasFullEnds V) (v : Fin C.size) :
    C.HasFullEnds (C.baseComponent V v) :=
  fun d hd => hfull d (mem_baseComponent.1 hd).1

end IsProductSet

end NormalSurfaces.Knottedness.PatternedComplex
