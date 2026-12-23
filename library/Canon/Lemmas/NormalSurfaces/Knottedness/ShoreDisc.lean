/-
The disc round a vertex where a rim leaves a seam between lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BandSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.VertexDisc

/-!
# Corners of rims along lakes

At the head of a dart of a glued region whose edge and the next one lead to lakes the vertex has
two corners, this one and the one glued to it, each with two lakes and a seam between them. The
disc round the vertex has one point on each of the four edges seen from glued regions, none on
bridges, twelve in all, and crosses the pattern at the two seams.

## Main definitions

* `PatternedComplex.IsShoreCorner`, with `IsShoreCorner.disc` and `IsShoreCorner.IsTriangle`.

## Main results

* `PatternedComplex.IsShoreCorner.vertexSetoid_iff`, `PatternedComplex.IsShoreCorner.cost_disc_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable (C : PatternedComplex)

/-- A dart of a glued region whose edge and the next one lead to lakes, in a good stage. -/
structure IsShoreCorner (x : Fin C.size) : Prop where
  /-- The stage is good. -/
  good : C.IsGoodStage
  /-- The region is glued. -/
  glued : C.kind x = .glued
  /-- The region across the edge is a lake. -/
  lake₀ : C.kind (C.flip x) = .lake
  /-- The region across the next edge is a lake. -/
  lake₁ : C.kind (C.flip (C.next x)) = .lake

variable {C} {x : Fin C.size}

/-- The second dart after the next one is the reversed dart. -/
theorem rot_rot_next (d : Fin C.size) : C.rot (C.rot (C.next d)) = C.flip d :=
  C.rot_rot_rot (C.flip d)

/-- The lakes across the rim at the next dart are those at the seam there. -/
theorem sameRegion_seam_next (x : Fin C.size) :
    C.SameRegion (C.flip (C.next x)) (C.rot (C.next x)) ∧
      C.SameRegion (C.flip (C.rot (C.next x))) (C.flip x) := by
  refine ⟨sameRegion_flip_rot _, ?_⟩
  have := sameRegion_flip_rot (C.rot (C.next x))
  rwa [rot_rot_next] at this

namespace IsShoreCorner

variable (h : C.IsShoreCorner x)
include h

/-- The next dart is of the same glued region. -/
theorem glued_next : C.kind (C.next x) = .glued := by
  rw [next_apply, C.kind_next, h.glued]

/-- The seam is a lake. -/
theorem kind_seam : C.kind (C.rot (C.next x)) = .lake :=
  (kind_rot _).trans h.lake₁

/-- The two lakes differ. -/
theorem not_sameRegion : ¬ C.SameRegion (C.flip x) (C.flip (C.next x)) := fun e =>
  h.good.bridgeless (C.rot (C.next x))
    (((sameRegion_seam_next x).1.symm.trans e.symm).trans (sameRegion_seam_next x).2.symm)

/-- The rim goes on to another dart. -/
theorem next_ne : C.next x ≠ x := fun e =>
  h.not_sameRegion (by rw [e]; exact Perm.SameCycle.refl _ _)

/-- The glued dart is the one after the glued next one. -/
theorem next_glue : C.next (C.glue (C.next x)) = C.glue x :=
  C.next_glue_next x h.glued

/-- The glued corner. -/
theorem rot_rot_glue : C.rot (C.rot (C.glue x)) = C.flip (C.glue (C.next x)) := by
  conv_lhs => rw [← h.next_glue]
  exact rot_rot_next _

/-- The kinds at the glued corner. -/
theorem kind_glue : C.kind (C.glue x) = .glued ∧ C.kind (C.glue (C.next x)) = .glued ∧
    C.kind (C.flip (C.glue x)) = .lake ∧ C.kind (C.rot (C.glue x)) = .lake ∧
      C.kind (C.flip (C.glue (C.next x))) = .lake := by
  have hk : C.kind (C.flip (C.glue x)) = .lake := (h.good.steady x h.glued).trans h.lake₀
  exact ⟨(C.kind_glue x).trans h.glued, (C.kind_glue _).trans h.glued_next, hk,
    (kind_rot _).trans hk, (h.good.steady _ h.glued_next).trans h.lake₁⟩

/-- The glued region is another one. -/
theorem not_sameRegion_glue {d : Fin C.size} (hd : C.SameRegion x d) :
    d ≠ C.glue x ∧ d ≠ C.glue (C.next x) :=
  ⟨fun e => C.glue_not_sameCycle x h.glued (e ▸ hd),
    fun e => C.glue_not_sameCycle _ h.glued_next
      ((sameRegion_iterate_next 1 x).symm.trans (e ▸ hd))⟩

/-- The darts of the vertex. -/
theorem vertexSetoid_iff {d : Fin C.size} :
    C.vertexSetoid (C.rot (C.next x)) d ↔
      C.rot.SameCycle (C.next x) d ∨ C.rot.SameCycle (C.glue x) d := by
  have hstep : C.vertexSetoid (C.next x) (C.glue x) := by
    refine Relation.EqvGen.rel _ _ (Or.inr ⟨h.glued_next, ?_⟩)
    exact h.next_glue.symm
  refine ⟨fun e => ?_, fun e => ?_⟩
  · let K : Fin C.size → Prop := fun d =>
      C.rot.SameCycle (C.next x) d ∨ C.rot.SameCycle (C.glue x) d
    have hrot : ∀ a, K (C.rot a) = K a := fun a => by
      simp only [K, Perm.sameCycle_apply_right]
    have hglue : ∀ a, C.kind a = .glued → K (C.next (C.glue a)) = K a := fun a ha => propext <| by
      have honly : ∀ b, K b → C.kind b = .glued → b = C.next x ∨ b = C.glue x := by
        rintro b (hb | hb) hk
        · rcases sameCycle_rot_iff.1 hb with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (h.kind_seam.symm.trans hk) (by decide)
          · rw [rot_rot_next, h.lake₀] at hk
            exact absurd hk (by decide)
        · rcases sameCycle_rot_iff.1 hb with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd (h.kind_glue.2.2.2.1.symm.trans hk) (by decide)
          · rw [h.rot_rot_glue, h.kind_glue.2.2.2.2] at hk
            exact absurd hk (by decide)
      have hg₁ : C.next (C.glue (C.glue x)) = C.next x := by rw [C.glue_glue]
      constructor
      · intro hK
        rcases honly _ hK ((kind_next_glue ha)) with e' | e'
        · have : a = C.glue x := by rw [← C.next.injective e', C.glue_glue]
          exact Or.inr (this ▸ Perm.SameCycle.refl _ _)
        · have e₁ := C.next.injective (e'.trans h.next_glue.symm)
          have : a = C.next x := C.glue.injective e₁
          exact Or.inl (this ▸ Perm.SameCycle.refl _ _)
      · intro hK
        rcases honly _ hK ha with rfl | rfl
        · exact Or.inr (h.next_glue ▸ Perm.SameCycle.refl _ _)
        · exact Or.inl (hg₁ ▸ Perm.SameCycle.refl _ _)
    have := eq_of_vertexSetoid hrot hglue e
    refine (iff_of_eq this).1 (Or.inl ?_)
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  · have h₀ : C.vertexSetoid (C.rot (C.next x)) (C.next x) := Setoid.symm' _ (vertexSetoid_rot _)
    have hcyc : ∀ {a b}, C.rot.SameCycle a b → C.vertexSetoid a b := fun {a b} hab => by
      rcases sameCycle_rot_iff.1 hab with rfl | rfl | rfl
      exacts [Setoid.refl' _ _, vertexSetoid_rot _,
        Setoid.trans' _ (vertexSetoid_rot _) (vertexSetoid_rot _)]
    rcases e with e | e
    · exact Setoid.trans' _ h₀ (hcyc e)
    · exact Setoid.trans' _ h₀ (Setoid.trans' _ hstep (hcyc e))

/-- The six darts. -/
theorem eq_of_vertex {d : Fin C.size} (hd : C.vertexSetoid (C.rot (C.next x)) d) :
    d = C.next x ∨ d = C.rot (C.next x) ∨ d = C.flip x ∨ d = C.glue x ∨ d = C.rot (C.glue x) ∨
      d = C.flip (C.glue (C.next x)) := by
  rcases h.vertexSetoid_iff.1 hd with hd | hd <;>
    rcases sameCycle_rot_iff.1 hd with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl (e.trans (rot_rot_next x))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e.trans h.rot_rot_glue)))))

/-- The glued darts at the vertex. -/
theorem eq_of_vertex_glued {d : Fin C.size} (hd : C.vertexSetoid (C.rot (C.next x)) d)
    (hk : C.kind d = .glued) : d = C.next x ∨ d = C.glue x := by
  have k := h.kind_glue
  rcases h.eq_of_vertex hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd (h.kind_seam.symm.trans hk) (by decide)
  · exact absurd (h.lake₀.symm.trans hk) (by decide)
  · exact Or.inr rfl
  · exact absurd (k.2.2.2.1.symm.trans hk) (by decide)
  · exact absurd (k.2.2.2.2.symm.trans hk) (by decide)

open Classical in
/-- The disc round the vertex. -/
noncomputable def disc : C.Pattern :=
  vertexDisc h.good.separateCaps h.good.regular h.kind_seam

/-- It has one point at every end at the vertex. -/
theorem count_disc (d : Fin C.size) : h.disc.count d =
    vertexLow (C.rot (C.next x)) d + vertexLow (C.rot (C.next x)) (C.next d) :=
  count_vertexDisc _ _ _ d

/-- Glued regions see four points at most. -/
theorem count_glued_le : ∑ d with C.kind d = .glued, h.disc.count d ≤ 4 := by
  classical
  simp only [h.count_disc, Finset.sum_add_distrib]
  have key : ∀ f : Fin C.size ≃ Fin C.size, (∀ d, C.kind (f d) = C.kind d) →
      ∑ d with C.kind d = .glued, vertexLow (C.rot (C.next x)) (f d) ≤ 2 := fun f hf => by
    simp only [vertexLow, Finset.sum_boole, Nat.cast_id]
    refine le_trans (Finset.card_le_card (t := ({f.symm (C.next x), f.symm (C.glue x)} :
      Finset (Fin C.size))) fun d hd => ?_) Finset.card_le_two
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rcases h.eq_of_vertex_glued hd.2 ((hf d).trans hd.1) with e | e <;> simp [← e]
  have h₁ := key (Equiv.refl _) fun _ => rfl
  have h₂ := key C.next fun d => C.kind_next d
  simp only [Equiv.refl_apply] at h₁
  omega

/-- Bridges carry none. -/
theorem count_bridge {d : Fin C.size} (hd : C.IsBridge d) : h.disc.count d = 0 := by
  have k := h.kind_glue
  have e₁ : ¬ C.vertexSetoid (C.rot (C.next x)) d := fun e => by
    rcases h.eq_of_vertex_glued e hd.1 with rfl | rfl
    · simp [IsBridge, h.lake₁, -next_apply] at hd
    · simp [IsBridge, k.2.2.1] at hd
  have e₂ : ¬ C.vertexSetoid (C.rot (C.next x)) (C.next d) := fun e => by
    have hk : C.kind (C.next d) = .glued := by rw [next_apply, C.kind_next, hd.1]
    rcases h.eq_of_vertex_glued e hk with e | e
    · rw [C.next.injective e] at hd
      simp [IsBridge, h.lake₀] at hd
    · rw [C.next.injective (e.trans h.next_glue.symm)] at hd
      simp [IsBridge, k.2.2.2.2, -next_apply] at hd
  rw [h.count_disc, vertexLow, vertexLow, if_neg e₁, if_neg e₂]

/-- There are twelve points at most. -/
theorem sum_count_disc_le : ∑ d, h.disc.count d ≤ 12 := by
  classical
  simp only [h.count_disc, Finset.sum_add_distrib]
  rw [Equiv.sum_comp C.next (vertexLow (C.rot (C.next x)))]
  have : ∑ d, vertexLow (C.rot (C.next x)) d ≤ 6 := by
    simp only [vertexLow, Finset.sum_boole, Nat.cast_id]
    refine le_trans (Finset.card_le_card (t := ({C.next x, C.rot (C.next x), C.flip x, C.glue x,
      C.rot (C.glue x), C.flip (C.glue (C.next x))} : Finset (Fin C.size))) fun d hd => ?_)
      Finset.card_le_six
    simpa [-next_apply] using h.eq_of_vertex (Finset.mem_filter.1 hd).2
  omega

/-- The points on the pattern are at the two seams. -/
theorem two_mul_crossings_disc_le : 2 * h.disc.crossings ≤
    2 * (if C.mark (C.rot (C.next x)) then 1 else 0) +
      2 * if C.mark (C.rot (C.glue x)) then 1 else 0 := by
  classical
  have k := h.kind_glue
  have hm : ∀ {d}, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake :=
    fun {d} => h.good.marksOnSeams d
  set y := C.rot (C.next x) with hy
  set y' := C.rot (C.glue x) with hy'
  have hv : ∀ {d}, C.vertexSetoid y d → C.mark d = true → d = y ∨ d = y' := fun {d} hd hmd => by
    rcases h.eq_of_vertex hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ((hm hmd).1.symm.trans h.glued_next) (by decide)
    · exact Or.inl rfl
    · exact absurd (((C.flip_flip x).symm ▸ h.glued).symm.trans (hm hmd).2) (by decide)
    · exact absurd ((hm hmd).1.symm.trans k.1) (by decide)
    · exact Or.inr rfl
    · have := (hm hmd).2
      rw [C.flip_flip, k.2.1] at this
      exact absurd this (by decide)
  rw [h.disc.two_mul_crossings]
  simp only [h.count_disc, Finset.sum_add_distrib, vertexLow, Finset.sum_boole, Nat.cast_id]
  have hw : ∀ z, (2 * if C.mark z then 1 else 0) =
      (({z} : Finset (Fin C.size)).filter fun d => C.mark d).card +
        (({C.flip z} : Finset (Fin C.size)).filter fun d => C.mark d).card := fun z => by
    by_cases e : C.mark z <;> simp [Finset.filter_singleton, C.mark_flip, e]
  rw [hw, hw]
  have b₁ : (Finset.univ.filter fun d => (C.mark d ∧ C.kind d = .lake) ∧
      C.vertexSetoid y d).card ≤ (({y} : Finset (Fin C.size)).filter fun d => C.mark d).card +
        (({y'} : Finset (Fin C.size)).filter fun d => C.mark d).card := by
    refine le_trans (Finset.card_le_card fun d hd => ?_) (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rcases hv hd.2 hd.1.1 with rfl | rfl <;> simp [hd.1.1]
  have b₂ : (Finset.univ.filter fun d => (C.mark d ∧ C.kind d = .lake) ∧
      C.vertexSetoid y (C.next d)).card ≤
        (({C.flip y} : Finset (Fin C.size)).filter fun d => C.mark d).card +
          (({C.flip y'} : Finset (Fin C.size)).filter fun d => C.mark d).card := by
    refine le_trans (Finset.card_le_card fun d hd => ?_) (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hd' : C.vertexSetoid y (C.flip d) :=
      ((isRunMarking_vertex h.good.separateCaps h.good.regular h.kind_seam).tail_flip d).2 hd.2
    rcases hv hd' (by rw [C.mark_flip]; exact hd.1.1) with e | e <;>
      simp [← e, C.flip_flip, hd.1.1]
  simp only [Finset.filter_filter, hy, hy'] at b₁ b₂ ⊢
  omega

/-- **The disc costs the marks of the two seams at most**, and the seams are marked alike. -/
theorem cost_disc_le : h.disc.cost ≤ (if C.mark (C.rot (C.next x)) then 1 else 0 : ℤ) +
      (if C.mark (C.rot (C.glue x)) then 1 else 0) ∧
    C.mark (C.rot (C.next x)) = C.mark (C.rot (C.glue x)) := by
  have e : h.disc.cost = h.disc.crossings :=
    cost_vertexDisc h.good.separateCaps h.good.regular h.kind_seam h.good.discLinks
  have hle := h.two_mul_crossings_disc_le
  have hcy : C.vertexSetoid (C.rot (C.next x)) (C.rot (C.glue x)) :=
    h.vertexSetoid_iff.2 (Or.inr (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)))
  have hpos : ∀ {d}, C.vertexSetoid (C.rot (C.next x)) d → C.kind d = .lake → C.mark d = true →
      2 ≤ h.disc.cost := fun {d} hd hk hm =>
    h.good.two_le_cost h.disc (vertexPoint h.good.separateCaps h.good.regular h.kind_seam hd) hm hk
  refine ⟨?_, ?_⟩
  · revert hle
    cases C.mark (C.rot (C.next x)) <;> cases C.mark (C.rot (C.glue x)) <;>
      simp only [if_true, Bool.false_eq_true, if_false] <;> omega
  · cases hm : C.mark (C.rot (C.next x)) <;> cases hm' : C.mark (C.rot (C.glue x)) <;>
      simp only [hm, hm', if_true, Bool.false_eq_true, if_false] at hle ⊢
    · have := hpos hcy h.kind_glue.2.2.2.1 hm'
      omega
    · have := hpos (Setoid.refl' _ _) h.kind_seam hm
      omega

/-- A point of the disc is on the short triangle at the corner of `e`. -/
def IsTriangle (e : Fin C.size) (o : Point h.disc.count) : Prop :=
  C.rot.SameCycle e (if o.2.1 < vertexLow (C.rot (C.next x)) o.1 then o.1 else C.next o.1)

/-- The triangles are closed along arcs and across edges. -/
theorem isTriangle_step (e : Fin C.size) (o : Point h.disc.count) :
    (h.IsTriangle e (h.disc.arc o) ↔ h.IsTriangle e o) ∧
      (h.IsTriangle e (h.disc.flipPoint o) ↔ h.IsTriangle e o) := by
  classical
  let hs := h.good.separateCaps
  let hr := h.good.regular
  have hhead : ∀ {f} (hh : IsVertexHead (C.rot (C.next x)) f),
      h.IsTriangle e (headPoint (tail := C.vertexSetoid (C.rot (C.next x))) hh) ↔
        C.rot.SameCycle e (C.next f) := fun {f} hh => by
    show C.rot.SameCycle e (if _ < vertexLow _ _ then _ else _) ↔ _
    rw [if_neg]
    · exact Iff.rfl
    show ¬ markCount _ _ f - 1 < vertexLow _ f
    have := h.count_disc f
    change markCount _ _ f = _ at this
    rw [this, show vertexLow (C.rot (C.next x)) (C.next f) = 1 from if_pos hh]
    omega
  have htail : ∀ {d} (hd : C.vertexSetoid (C.rot (C.next x)) d),
      h.IsTriangle e (vertexPoint hs hr h.kind_seam hd) ↔ C.rot.SameCycle e d := fun {d} hd => by
    show C.rot.SameCycle e (if 0 < vertexLow _ d then _ else _) ↔ _
    rw [if_pos]
    · exact Iff.rfl
    · simp [vertexLow, hd, -next_apply]
  have harc : ∀ {d} (hd : C.vertexSetoid (C.rot (C.next x)) d),
      h.IsTriangle e (h.disc.arc (vertexPoint hs hr h.kind_seam hd)) ↔
        h.IsTriangle e (vertexPoint hs hr h.kind_seam hd) := fun {d} hd => by
    obtain ⟨hh, e₁⟩ := arc_vertexPoint hs hr h.kind_seam hd
    rw [show h.disc.arc _ = _ from e₁, hhead hh, htail hd, Equiv.apply_symm_apply]
  have hflip : ∀ {d} (hd : C.vertexSetoid (C.rot (C.next x)) d),
      h.IsTriangle e (h.disc.flipPoint (vertexPoint hs hr h.kind_seam hd)) ↔
        h.IsTriangle e (vertexPoint hs hr h.kind_seam hd) := fun {d} hd => by
    obtain ⟨hh, e₁⟩ := flipPoint_vertexPoint hs hr h.kind_seam hd
    rw [show h.disc.flipPoint _ = _ from e₁, hhead hh, htail hd, next_apply, C.flip_flip,
      Perm.sameCycle_apply_right]
  obtain ⟨d, hd, ho⟩ := exists_vertexPoint hs hr h.kind_seam o
  rcases eq_tailPoint_or_headPoint o with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ⟨harc hf, hflip hf⟩
  have hfl : C.vertexSetoid (C.rot (C.next x)) (C.flip f) :=
    ((isRunMarking_vertex hs hr h.kind_seam).tail_flip f).2 hf
  have e₁ : h.disc.flipPoint (headPoint (tail := C.vertexSetoid (C.rot (C.next x))) hf) =
      vertexPoint hs hr h.kind_seam hfl := by
    obtain ⟨hh, e₂⟩ := flipPoint_vertexPoint hs hr h.kind_seam hfl
    rw [show (headPoint hf : Point h.disc.count) = headPoint hh from
      headPoint_congr (C.flip_flip f).symm hf hh, ← e₂]
    exact h.disc.flipPoint_flipPoint _
  refine ⟨?_, ?_⟩
  · rcases ho with e₂ | e₂
    · exact absurd e₂.symm (tailPoint_ne_headPoint hd hf)
    · rw [show h.disc.arc (headPoint hf) = vertexPoint hs hr h.kind_seam hd from
        (congrArg _ e₂).trans (h.disc.arc_arc _)]
      exact (harc hd).symm.trans (iff_of_eq (congrArg _ e₂.symm))
  · rw [e₁, htail hfl, hhead hf, next_apply, Perm.sameCycle_apply_right]

/-- The glued corner is not on the triangle of the first. -/
theorem not_sameCycle_glue : ¬ C.rot.SameCycle (C.next x) (C.glue x) := fun e => by
  rcases sameCycle_rot_iff.1 e with e | e | e
  · exact (h.not_sameRegion_glue (sameRegion_iterate_next 1 x)).1 e.symm
  · have := h.kind_glue.1
    rw [e, h.kind_seam] at this
    exact absurd this (by decide)
  · have := h.kind_glue.1
    rw [e, rot_rot_next, h.lake₀] at this
    exact absurd this (by decide)

end IsShoreCorner

end NormalSurfaces.Knottedness.PatternedComplex
