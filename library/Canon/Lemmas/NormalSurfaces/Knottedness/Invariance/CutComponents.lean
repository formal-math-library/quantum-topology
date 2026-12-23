/-
The components of a cut complex and their lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Exact
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariants
import Canon.Lemmas.NormalSurfaces.Knottedness.Rim
import Mathlib.Algebra.BigOperators.Fin

/-!
# Components of a cut complex

A component of a cut complex lies in one component of the complex and has a lake, and when every
component of the surface meets the boundary, every component of the new boundary holds part of an
old lake.

## Main results

* `PatternedComplex.Pattern.exists_seg_boundarySetoid`
* `PatternedComplex.Pattern.exists_componentSetoid_lake`
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- The differences along a permutation over a set that it maps into itself sum to zero. -/
theorem sum_sub_eq_zero_of_mapsTo {ι A : Type*} [DecidableEq ι] [AddCommGroup A] (σ : Perm ι)
    (S : Finset ι) (h : ∀ a ∈ S, σ a ∈ S) (q : ι → A) : ∑ a ∈ S, (q (σ a) - q a) = 0 := by
  have e : S.image σ = S :=
    Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact h a ha) (Finset.card_image_of_injective _ σ.injective).ge
  have e' : ∑ a ∈ S, q (σ a) = ∑ a ∈ S, q a := by
    conv_rhs => rw [← e, Finset.sum_image fun x _ y _ hxy => σ.injective hxy]
  rw [Finset.sum_sub_distrib, e', sub_self]

/-- The darts of one region are of one component. -/
theorem componentSetoid_of_sameRegion {d e : Fin C.size} (h : C.SameRegion d e) :
    C.componentSetoid d e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, next_apply]
    exact Setoid.trans' _ (ih ⟨n, by simp⟩) (Setoid.trans' _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))) (Relation.EqvGen.rel _ _ (Or.inl rfl)))

/-- A step along the rim of a lake stays on its boundary component. -/
theorem boundarySetoid_next {d : Fin C.size} (h : C.kind d = .lake) :
    C.boundarySetoid d (C.next d) :=
  Relation.EqvGen.rel _ _ ⟨h, (C.kind_next d).trans h, Or.inl rfl⟩

/-- With regular vertices and separate caps the boundary at one vertex is of one kind, and its
lakes are of one boundary component. -/
theorem HasRegularVertices.boundarySetoid_of_vertexSetoid (hr : C.HasRegularVertices)
    (hs : C.HasSeparateCaps) {d e : Fin C.size} (hd : C.kind d ≠ .glued)
    (he : C.kind e ≠ .glued) (h : C.vertexSetoid d e) :
    C.kind d = C.kind e ∧ (C.kind d = .lake → C.boundarySetoid d e) := by
  let r : Setoid C.BoundaryFlag :=
    { r := fun φ ψ => C.kind φ.1.1 = C.kind ψ.1.1 ∧
        (C.kind φ.1.1 = .lake → C.boundarySetoid φ.1.1 ψ.1.1)
      iseqv :=
        { refl := fun _ => ⟨rfl, fun _ => Setoid.refl' _ _⟩
          symm := fun hh => ⟨hh.1.symm, fun hl => Setoid.symm' _ (hh.2 (hh.1.trans hl))⟩
          trans := fun hh hh' => ⟨hh.1.trans hh'.1,
            fun hl => Setoid.trans' _ (hh.2 hl) (hh'.2 (hh.1.symm.trans hl))⟩ } }
  refine circleSetoid_le (r := r) (fun φ => ?_) (fun φ => ?_)
    (hr (⟨d, hd⟩, false) (⟨e, he⟩, false) h)
  · obtain ⟨⟨x, hx⟩, _ | _⟩ := φ
    · have hk : C.kind (C.next.symm x) = C.kind x := by
        conv_rhs => rw [← C.next.apply_symm_apply x, next_apply, C.kind_next]
      refine ⟨hk.symm, fun hl => Setoid.symm' _ ?_⟩
      have := boundarySetoid_next (hk.trans hl)
      rwa [Equiv.apply_symm_apply] at this
    · exact ⟨(C.kind_next x).symm, boundarySetoid_next⟩
  · obtain ⟨⟨x, hx⟩, t⟩ := φ
    have hk : C.kind (C.boundaryMate x) = C.kind x :=
      hs.kind_eq_of_flagSetoid (φ := (⟨x, hx⟩, t))
        (FlagSurface.flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm (⟨x, hx⟩, t))
    exact ⟨hk.symm, fun hl => Relation.EqvGen.rel _ _ ⟨hl, hk.trans hl, Or.inr rfl⟩⟩

/-- A dart of a lake and its mate are of one component, as are all darts of one boundary
component. -/
theorem componentSetoid_of_boundarySetoid {d e : Fin C.size} (h : C.boundarySetoid d e) :
    C.componentSetoid d e := by
  induction h with
  | rel x y hxy =>
    obtain ⟨-, -, rfl | rfl⟩ := hxy
    · exact componentSetoid_of_sameRegion ⟨1, by simp⟩
    · exact circleSetoid_le (r := C.componentSetoid)
        (fun z => Relation.EqvGen.rel z (C.flip z) (Or.inr (Or.inl rfl)))
        (fun z => Relation.EqvGen.rel z (C.glue z) (Or.inr (Or.inr rfl)))
        (circleSetoid_boundaryMate x)
  | refl x => exact Setoid.refl' _ x
  | symm x y _ ih => exact Setoid.symm' _ ih
  | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'

namespace Pattern

variable (P : C.Pattern)

/-- A component of the cut complex lies in one of the complex. -/
theorem componentSetoid_origin {u v : P.CutDart}
    (h : (C.cut P).componentSetoid (cutEquiv P u) (cutEquiv P v)) :
    C.componentSetoid (P.origin u) (P.origin v) := by
  have step : ∀ w, C.componentSetoid (P.origin w) (P.origin (P.cutNext w)) := fun w => by
    rcases w with x | p | p
    · exact componentSetoid_of_sameRegion (P.sameRegion_origin_cutNext (fun _ => by simp)).1
    · exact componentSetoid_of_sameRegion (P.sameRegion_origin_cutNext (fun _ => by simp)).1
    · change C.componentSetoid p.1 (P.arc (P.flipPoint p)).1
      have := componentSetoid_of_sameRegion (P.sameRegion_arc (P.flipPoint p))
      rw [fst_flipPoint] at this
      exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))) this
  have flip : ∀ w, C.componentSetoid (P.origin w) (P.origin (P.cutFlip w)) := fun w => by
    rcases w with x | p | p
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
    · exact Setoid.refl' _ _
    · exact Setoid.refl' _ _
  have glue : ∀ w, C.componentSetoid (P.origin w) (P.origin (P.cutGlue w)) := fun w => by
    by_cases hw : P.cutKind w = .glued
    · obtain ⟨d, hd, hd'⟩ := P.origin_cutGlue hw
      rw [hd']
      exact Setoid.trans' _ (componentSetoid_of_sameRegion hd)
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))
    · rw [not_not.1 (mt (P.cutGlue_ne_iff w).1 hw)]
  suffices ∀ d e, (C.cut P).componentSetoid d e →
      C.componentSetoid (P.origin ((cutEquiv P).symm d)) (P.origin ((cutEquiv P).symm e)) by
    simpa using this _ _ h
  intro d e hde
  induction hde with
  | rel x y hxy =>
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective x
    rcases hxy with rfl | rfl | rfl
    · rw [cut_rot]; simpa using Setoid.trans' _ (flip w) (step _)
    · rw [cut_flip]; simpa using flip w
    · rw [cut_glue]; simpa using glue w
  | refl x => exact Setoid.refl' _ _
  | symm x y _ ih => exact Setoid.symm' _ ih
  | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- The two new lake darts before and after a point are on one boundary component. -/
theorem boundarySetoid_beside_arc_flip (p : Point P.count) :
    (C.cut P).boundarySetoid (cutEquiv P (.beside p))
      (cutEquiv P (.beside (P.arc (P.flipPoint p)))) := by
  have := boundarySetoid_next (C := C.cut P) (d := cutEquiv P (.beside p)) (by simp [cutKind])
  rwa [cut_next] at this

/-- A new lake meets the new lake on its other side at a glued region, and the old lake at a
lake. -/
theorem boundarySetoid_beside (p : Point P.count) :
    (C.kind p.1 = .glued → (C.cut P).boundarySetoid (cutEquiv P (.beside p))
      (cutEquiv P (.beside (P.gluePoint (P.arc p))))) ∧
    (C.kind p.1 = .lake → (C.cut P).boundarySetoid (cutEquiv P (.beside p))
      (cutEquiv P (.along p))) := by
  set d := cutEquiv P (.beside p)
  have hd : (C.cut P).kind d ≠ .glued := by simp [d, cutKind]
  have hflip : circleSetoid (C.cut P).flip (C.cut P).glue d (cutEquiv P (.along p)) := by
    have := circleSetoid_left (C.cut P).flip (C.cut P).glue d
    rwa [show (C.cut P).flip d = cutEquiv P (.along p) from cut_flip P _] at this
  constructor <;> intro hk
  · have hg : circleSetoid (C.cut P).flip (C.cut P).glue d
        (cutEquiv P (.beside (P.gluePoint (P.arc p)))) := by
      refine Setoid.trans' _ hflip (Setoid.trans' _
        (circleSetoid_right (C.cut P).flip (C.cut P).glue _) ?_)
      rw [cut_glue, cutGlue, if_pos hk]
      have := circleSetoid_left (C.cut P).flip (C.cut P).glue
        (cutEquiv P (.along (P.gluePoint (P.arc p))))
      rwa [cut_flip] at this
    rcases eq_or_eq_boundaryMate hd (by simp [cutKind]) hg with e | e
    · refine absurd ?_ (C.glue_not_sameCycle (P.arc p).1 (by rw [P.kind_arc, hk]))
      have e' := congrArg Sigma.fst (CutDart.beside.inj ((cutEquiv P).injective e))
      rw [fst_gluePoint] at e'
      rw [e']
      exact (P.sameRegion_arc p).symm
    · exact Relation.EqvGen.rel _ _ ⟨by simp [d, cutKind], by simp [cutKind], Or.inr e⟩
  · rcases eq_or_eq_boundaryMate hd (by simp [cutKind, hk]) hflip with e | e
    · exact absurd ((cutEquiv P).injective e) (by simp)
    · exact Relation.EqvGen.rel _ _ ⟨by simp [d, cutKind], by simp [cutKind, hk], Or.inr e⟩

/-- When every component of the surface meets the boundary, the boundary component of a lake of
the cut complex holds a segment of an old lake. -/
theorem exists_seg_boundarySetoid
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q)
    {u : P.CutDart} (hu : P.cutKind u = .lake) :
    ∃ x : Place P.count, C.kind x.1 = .lake ∧
      (C.cut P).boundarySetoid (cutEquiv P u) (cutEquiv P (.seg x)) := by
  let S := (C.cut P).boundarySetoid
  let Good : Point P.count → Prop := fun p =>
    ∃ q, C.kind q.1 = .lake ∧ S (cutEquiv P (.beside p)) (cutEquiv P (.along q))
  have hcongr : ∀ {p p'}, S (cutEquiv P (.beside p)) (cutEquiv P (.beside p')) →
      (Good p ↔ Good p') := fun h =>
    ⟨fun ⟨q, hq, h'⟩ => ⟨q, hq, Setoid.trans' _ (Setoid.symm' _ h) h'⟩,
      fun ⟨q, hq, h'⟩ => ⟨q, hq, Setoid.trans' _ h h'⟩⟩
  have haf := fun p => hcongr (P.boundarySetoid_beside_arc_flip p)
  have hga := fun p hk => hcongr ((P.boundarySetoid_beside p).1 hk)
  have hall : ∀ p, Good p := by
    intro p
    obtain ⟨q, hq, hpq⟩ := hP p
    suffices ∀ x y, Relation.EqvGen
        (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) x y →
        ((Good x ∧ Good (P.arc x)) ↔ (Good y ∧ Good (P.arc y))) from
      ((this p q hpq).2 ⟨⟨q, hq, (P.boundarySetoid_beside q).2 hq⟩,
        P.arc q, (P.kind_arc q).trans hq,
        (P.boundarySetoid_beside _).2 ((P.kind_arc q).trans hq)⟩).1
    intro x y hxy
    induction hxy with
    | rel x y h =>
      rcases h with rfl | rfl | rfl
      · rw [P.arc_arc, and_comm]
      · rw [haf (P.flipPoint x), P.flipPoint_flipPoint, ← haf x, and_comm]
      · by_cases hk : C.kind x.1 = .glued
        · have h₂ := hga (P.arc x) ((P.kind_arc x).trans hk)
          rw [P.arc_arc] at h₂
          rw [P.arc_gluePoint, ← hga x hk, ← h₂, and_comm]
        · rw [P.gluePoint_eq_self hk]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have halong : ∀ q : Point P.count, C.kind q.1 = .lake →
      ∃ x : Place P.count, C.kind x.1 = .lake ∧
        S (cutEquiv P (.along q)) (cutEquiv P (.seg x)) := fun q hq => by
    refine ⟨(P.arc q).place, (P.kind_arc q).trans hq, ?_⟩
    have := boundarySetoid_next (C := C.cut P) (d := cutEquiv P (.along q)) (by simp [cutKind, hq])
    rwa [cut_next] at this
  rcases u with x | p | p
  · exact ⟨x, hu, Setoid.refl' _ _⟩
  · exact halong p hu
  · obtain ⟨q, hq, hpq⟩ := hall p
    obtain ⟨x, hx, hqx⟩ := halong q hq
    exact ⟨x, hx, Setoid.trans' _ hpq hqx⟩

/-- Every component of the cut complex has a lake. -/
theorem exists_componentSetoid_lake (hC : C.HasConnectedBoundary) (u : P.CutDart) :
    ∃ v, (C.cut P).componentSetoid (cutEquiv P u) v ∧ (C.cut P).kind v = .lake := by
  by_contra hcon
  push Not at hcon
  let S := (C.cut P).componentSetoid
  have hnext : ∀ w, S (cutEquiv P w) (cutEquiv P (P.cutNext w)) := fun w => by
    rw [← cut_next]
    exact componentSetoid_of_sameRegion ⟨1, by simp⟩
  have hflip : ∀ w, S (cutEquiv P w) (cutEquiv P (P.cutFlip w)) := fun w => by
    rw [← cut_flip]
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  have hzero : ∀ x : Place P.count, S (cutEquiv P u) (cutEquiv P (.seg x)) →
      P.count x.1 = 0 := fun x hx => by
    by_contra hne
    have hpt : ∃ p, S (cutEquiv P u) (cutEquiv P (.along p)) := by
      by_cases h : x.2.1 < P.count x.1
      · refine ⟨⟨x.1, ⟨x.2.1, h⟩⟩, Setoid.trans' _ hx ?_⟩
        have := hnext (.seg x)
        rwa [cutNext, dif_pos h] at this
      · have h2 := x.2.2
        let y : Place P.count :=
          ⟨C.flip x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_flip]; omega⟩⟩
        have hy : S (cutEquiv P u) (cutEquiv P (.seg y)) := Setoid.trans' _ hx (hflip (.seg x))
        have hlt : y.2.1 < P.count y.1 := by
          simp only [y, P.count_flip]
          omega
        refine ⟨⟨y.1, ⟨y.2.1, hlt⟩⟩, Setoid.trans' _ hy ?_⟩
        have := hnext (.seg y)
        rwa [cutNext, dif_pos hlt] at this
    obtain ⟨p, hp⟩ := hpt
    exact hcon _ (Setoid.trans' _ hp (hflip (.along p))) (by simp [cutFlip, cutKind])
  obtain ⟨x, hx⟩ : ∃ x : Place P.count, S (cutEquiv P u) (cutEquiv P (.seg x)) := by
    rcases u with x | p | p
    · exact ⟨x, Setoid.refl' _ _⟩
    · exact ⟨_, hnext _⟩
    · exact ⟨_, Setoid.trans' _ (hflip (.beside p)) (hnext (.along p))⟩
  have key : ∀ d e, C.componentSetoid d e →
      (S (cutEquiv P u) (cutEquiv P (.seg ⟨d, 0⟩)) ↔
        S (cutEquiv P u) (cutEquiv P (.seg ⟨e, 0⟩))) := by
    have hf : ∀ d, S (cutEquiv P u) (cutEquiv P (.seg ⟨d, 0⟩)) →
        S (cutEquiv P u) (cutEquiv P (.seg ⟨C.flip d, 0⟩)) := fun d hd => by
      refine Setoid.trans' _ hd ?_
      have := hflip (.seg ⟨d, 0⟩)
      simp only [cutFlip] at this
      have e : (⟨C.flip d, ⟨P.count d - ((0 : Fin (P.count d + 1)) : ℕ),
          by rw [P.count_flip]; omega⟩⟩ : Place P.count) = ⟨C.flip d, 0⟩ :=
        Place.ext_val rfl (by simpa using hzero _ hd)
      exact (congrArg (fun y : Place P.count =>
        S (cutEquiv P (.seg ⟨d, 0⟩)) (cutEquiv P (.seg y))) e).mp this
    have hr : ∀ d, S (cutEquiv P (.seg ⟨d, 0⟩)) (cutEquiv P (.seg ⟨C.rot d, 0⟩)) := fun d => by
      refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      rw [cut_rot]
      exact congrArg _ (P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip d).symm rfl).symm
    have hg : ∀ d, S (cutEquiv P u) (cutEquiv P (.seg ⟨d, 0⟩)) →
        S (cutEquiv P u) (cutEquiv P (.seg ⟨C.glue d, 0⟩)) := fun d hd => by
      by_cases hk : C.kind d = .glued
      · refine Setoid.trans' _ hd (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ?_)))
        rw [cut_glue, cutGlue, if_pos hk]
        exact congrArg _ (congrArg CutDart.seg
          (Place.ext_val rfl (by simpa using (hzero _ hd).symm)))
      · rwa [C.glue_eq_self hk]
    intro d e h
    induction h with
    | rel d e h =>
      rcases h with rfl | rfl | rfl
      · exact ⟨fun h => Setoid.trans' _ h (hr d),
          fun h => Setoid.trans' _ h (Setoid.symm' _ (hr d))⟩
      · exact ⟨hf d, fun h => C.flip_flip d ▸ hf _ h⟩
      · exact ⟨hg d, fun h => C.glue_glue d ▸ hg _ h⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨e, he, hke⟩ := hC.1 x.1
  have hx0 : S (cutEquiv P u) (cutEquiv P (.seg ⟨x.1, 0⟩)) := by
    have h0 := hzero x hx
    have h2 := x.2.2
    rwa [show x = ⟨x.1, 0⟩ from Place.ext_val rfl (by simp; omega)] at hx
  exact hcon _ ((key _ _ he).1 hx0) (by simp [cutKind, hke])

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
