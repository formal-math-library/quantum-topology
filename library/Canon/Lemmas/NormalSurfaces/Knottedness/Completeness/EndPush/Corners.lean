/-
The corners at the ends of the edges leaving end lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndLakes
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Opened
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal

/-!
# Corners at end lakes

When the bridges are steady, the vertex at the end of an edge that leaves an end lake has just one
such edge: at each of its corners one dart starts it, with a lake opposite. The edges of the rims
of the end lakes have both ends at such vertices, and at both ends the nearest points of one curve.

## Main definitions

* `PatternedComplex.Pattern.IsEndRim`: the edges of the rims.
* `PatternedComplex.Pattern.IsEndCorner`: the corners.
* `PatternedComplex.Pattern.endOwner`: the curve at a corner.

## Main results

* `IsEndLakes.not_isEndVertical_rot`, `IsEndLakes.isEndCorner_next_glue`.
* `IsEndLakes.isEndCorner_of_isEndRim`, `IsEndLakes.endOwner_next`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- With separate caps no lake meets a cap inside a cell. -/
theorem HasSeparateCaps.kind_flip_ne_cap_of_lake (h : C.HasSeparateCaps) {d : Fin C.size}
    (hd : C.kind d = .lake) : C.kind (C.flip d) ≠ .cap := fun hc => by
  have := h d hd
  rw [boundaryMate_eq_flip (by simp [hd]) (by simp [hc]), hc] at this
  cases this

namespace Pattern

variable (P : C.Pattern) (K : Finset (Fin C.size))

/-- The edge of the dart is one of the rims of the lakes. -/
def IsEndRim (d : Fin C.size) : Prop :=
  ∃ e ∈ K, circleSetoid C.flip C.glue e d

/-- The corner at the tail holds the end of an edge that leaves one of the lakes. -/
def IsEndCorner (d : Fin C.size) : Prop :=
  IsEndVertical K d ∨ IsEndVertical K (C.rot d) ∨ IsEndVertical K (C.rot (C.rot d))

open Classical in
/-- The curve at the first point of a dart. -/
noncomputable def firstCurve (d : Fin C.size) :
    Option (Quotient (circleSetoid P.arc P.flipPoint)) :=
  if h : 0 < P.count d then some ⟦⟨d, ⟨0, h⟩⟩⟧ else none

open Classical in
/-- The curve at the nearest point on the edge that leaves the lakes at the corner. -/
noncomputable def endOwner (d : Fin C.size) : Option (Quotient (circleSetoid P.arc P.flipPoint)) :=
  if IsEndVertical K d then P.firstCurve d
  else if IsEndVertical K (C.rot d) then P.firstCurve (C.rot d)
  else if IsEndVertical K (C.rot (C.rot d)) then P.firstCurve (C.rot (C.rot d))
  else none

variable {P K} {s : Point P.count → Bool} {b : Bool}

/-- The edge of a rim is one from both sides. -/
theorem isEndRim_flip (d : Fin C.size) : IsEndRim K (C.flip d) ↔ IsEndRim K d :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (circleSetoid_left _ _ _)),
      fun h => Setoid.trans' _ h (circleSetoid_left _ _ _)⟩

/-- The edge of a rim is one from glued regions. -/
theorem isEndRim_glue (d : Fin C.size) : IsEndRim K (C.glue d) ↔ IsEndRim K d :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (circleSetoid_right _ _ _)),
      fun h => Setoid.trans' _ h (circleSetoid_right _ _ _)⟩

/-- A corner is one from each of its three darts. -/
theorem isEndCorner_rot (d : Fin C.size) : IsEndCorner K (C.rot d) ↔ IsEndCorner K d := by
  simp only [IsEndCorner, C.rot_rot_rot]
  tauto

/-- The first curve of a dart that has a point. -/
theorem firstCurve_of_pos {d : Fin C.size} (h : 0 < P.count d) :
    P.firstCurve d = some ⟦⟨d, ⟨0, h⟩⟩⟧ :=
  dif_pos h

/-- The first point of a glued dart, seen from the other end across its region. -/
theorem flipPoint_gluePoint_first {v : Fin C.size} (hv : C.kind v = .glued) (a : 0 < P.count v)
    (a' : 0 < P.count (C.flip (C.glue v))) :
    P.flipPoint (P.gluePoint ⟨v, ⟨0, a⟩⟩) = ⟨C.flip (C.glue v), ⟨0, a'⟩⟩ := by
  refine Point.ext_val (by simp) ?_
  rw [val_flipPoint, P.val_gluePoint hv]
  simp [P.count_glue]

/-- The last point of a glued dart, seen from the glued region. -/
theorem gluePoint_flipPoint_first {v : Fin C.size} (hv : C.kind (C.flip v) = .glued)
    (a : 0 < P.count v) (a' : 0 < P.count (C.glue (C.flip v))) :
    P.gluePoint (P.flipPoint ⟨v, ⟨0, a⟩⟩) = ⟨C.glue (C.flip v), ⟨0, a'⟩⟩ := by
  refine Point.ext_val (by simp) ?_
  rw [P.val_gluePoint (by rw [fst_flipPoint]; exact hv), val_flipPoint]
  simp [P.count_flip]

namespace IsEndLakes

variable (hK : P.IsEndLakes s b K)
include hK

/-- The lakes are whole regions. -/
theorem mem_of_sameRegion {e e' : Fin C.size} (he : e ∈ K) (h : C.SameRegion e e') : e' ∈ K := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate h
  clear h
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hK.next_mem _ ih

/-- The dart before one of the lakes along its rim is one of them. -/
theorem flip_rot_rot_mem {e : Fin C.size} (he : e ∈ K) : C.flip (C.rot (C.rot e)) ∈ K :=
  hK.mem_of_sameRegion he (by
    have h := sameRegion_iterate_next (C := C) 1 (C.flip (C.rot (C.rot e)))
    rw [Function.iterate_one, next_flip_rot_rot] at h
    exact h.symm)

/-- The rims are not crossed. -/
theorem count_eq_zero {d : Fin C.size} (h : IsEndRim K d) : P.count d = 0 := by
  obtain ⟨e, he, hed⟩ := h
  rw [P.count_eq_of_circleSetoid hed]
  exact (hK.isEndLake e he).count_eq e (Perm.SameCycle.refl _ _)

/-- An edge that leaves a lake is crossed. -/
theorem count_rot_pos {e : Fin C.size} (he : e ∈ K) : 0 < P.count (C.rot e) :=
  (hK.isEndLake e he).count_pos e (Perm.SameCycle.refl _ _)

variable (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)
include hS hcap hs

/-- **What holds at the end of an edge that leaves the lakes.** -/
theorem of_isEndVertical {d : Fin C.size} (h : IsEndVertical K d) :
    (C.kind d ≠ .cap ∧ C.kind (C.rot d) ≠ .cap ∧ C.kind (C.rot (C.rot d)) = .lake) ∧
    ((C.kind d ≠ .glued → IsEndRim K (C.rot d)) ∧
      (C.kind (C.rot d) ≠ .glued → IsEndRim K (C.rot (C.rot d)))) ∧
    ∃ a : 0 < P.count d, s ⟨d, ⟨0, a⟩⟩ = b := by
  let I : Fin C.size → Prop := fun d =>
    (C.kind d ≠ .cap ∧ C.kind (C.rot d) ≠ .cap ∧ C.kind (C.rot (C.rot d)) = .lake) ∧
    ((C.kind d ≠ .glued → IsEndRim K (C.rot d)) ∧
      (C.kind (C.rot d) ≠ .glued → IsEndRim K (C.rot (C.rot d)))) ∧
    ∃ a : 0 < P.count d, s ⟨d, ⟨0, a⟩⟩ = b
  obtain ⟨e, he, hed⟩ := h
  have hstep : ∀ x, C.kind x = .glued → (I x ↔ I (C.flip (C.glue x))) := by
    intro x hx
    have hr : C.rot (C.flip (C.glue x)) = C.next (C.glue x) := (C.next_apply _).symm
    have k₀ : C.kind (C.flip (C.glue x)) = C.kind (C.rot x) := (hS x hx).trans (kind_rot x).symm
    have k₁ : C.kind (C.rot (C.flip (C.glue x))) = .glued := by rw [hr, kind_next_glue hx]
    have k₂ : C.kind (C.rot (C.rot (C.flip (C.glue x)))) = C.kind (C.rot (C.rot x)) := by
      rw [hr, hS.kind_rot_next_glue hx]
    have hrim : IsEndRim K (C.rot (C.flip (C.glue x))) ↔ IsEndRim K (C.rot (C.rot x)) := by
      rw [hr, ← rot_inv_apply, ← flip_glue_next_glue hx, isEndRim_flip, isEndRim_glue]
    have hcnt : P.count (C.flip (C.glue x)) = P.count x := by rw [P.count_flip, P.count_glue]
    have hpt : ∀ (a : 0 < P.count x) (a' : 0 < P.count (C.flip (C.glue x))),
        s ⟨C.flip (C.glue x), ⟨0, a'⟩⟩ = s ⟨x, ⟨0, a⟩⟩ := by
      intro a a'
      have he := (flipPoint_gluePoint_first hx a a').symm
      rw [he, hs.flip, hs.glue _ hx, Bool.not_not]
    simp only [I, k₀, k₁, k₂, hrim, hx, ne_eq, not_true_eq_false, false_implies, true_and,
      and_true, reduceCtorEq, not_false_eq_true]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨a, h⟩
      exact ⟨hcnt ▸ a, (hpt a _).trans h⟩
    · rintro ⟨a, h⟩
      exact ⟨hcnt ▸ a, (hpt _ a).symm.trans h⟩
  have hI : ∀ x y, C.endSetoid x y → (I x ↔ I y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact hxy.2 ▸ hstep x hxy.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine (hI _ _ hed).1 ⟨⟨?_, ?_, ?_⟩, ⟨fun _ => ?_, fun _ => ?_⟩, ?_⟩
  · rw [kind_rot]
    exact hcap.kind_flip_ne_cap_of_lake (hK.isEndLake e he).kind_eq
  · intro hc
    refine hcap.kind_flip_ne_cap_of_lake
      (d := C.flip (C.rot (C.rot e))) ?_ (by rw [C.flip_flip, hc])
    rw [kind_flip_rot_rot]
    exact (hK.isEndLake e he).kind_eq
  · rw [C.rot_rot_rot]
    exact (hK.isEndLake e he).kind_eq
  · exact ⟨_, hK.flip_rot_rot_mem he, by
      have := circleSetoid_left C.flip C.glue (C.flip (C.rot (C.rot e)))
      rwa [C.flip_flip] at this⟩
  · exact ⟨e, he, by rw [C.rot_rot_rot]⟩
  · exact ⟨hK.count_rot_pos he, hK.sign_eq e he _⟩

/-- The edges that leave the lakes are not on their rims. -/
theorem not_isEndRim_of_isEndVertical {d : Fin C.size} (h : IsEndVertical K d) :
    ¬ IsEndRim K d := fun hr =>
  (hK.of_isEndVertical hS hcap hs h).2.2.elim fun a _ => absurd (hK.count_eq_zero hr) (by omega)

/-- **At a corner one edge leaves the lakes.** -/
theorem not_isEndVertical_rot {d : Fin C.size} (h : IsEndVertical K d) :
    ¬ IsEndVertical K (C.rot d) := fun h' => by
  have hd : C.kind d = .lake := by
    simpa [C.rot_rot_rot] using (hK.of_isEndVertical hS hcap hs h').1.2.2
  exact hK.not_isEndRim_of_isEndVertical hS hcap hs h'
    ((hK.of_isEndVertical hS hcap hs h).2.1.1 (by simp [hd]))

/-- At a corner one edge leaves the lakes, seen backwards. -/
theorem not_isEndVertical_rot_rot {d : Fin C.size} (h : IsEndVertical K d) :
    ¬ IsEndVertical K (C.rot (C.rot d)) := fun h' =>
  hK.not_isEndVertical_rot hS hcap hs h' (by rwa [C.rot_rot_rot])

/-- No corner at a cap is one. -/
theorem not_isEndCorner_of_cap {d : Fin C.size} (hd : C.kind d = .cap) : ¬ IsEndCorner K d := by
  rintro (h | h | h)
  · exact (hK.of_isEndVertical hS hcap hs h).1.1 hd
  · have := (hK.of_isEndVertical hS hcap hs h).1.2.2
    rw [C.rot_rot_rot, hd] at this
    cases this
  · exact (hK.of_isEndVertical hS hcap hs h).1.2.1 (by rw [C.rot_rot_rot, hd])

/-- The corners are those of whole vertices. -/
theorem isEndCorner_next_glue {d : Fin C.size} (hd : C.kind d = .glued) :
    IsEndCorner K (C.next (C.glue d)) ↔ IsEndCorner K d := by
  suffices key : ∀ x, C.kind x = .glued → IsEndCorner K x →
      IsEndCorner K (C.next (C.glue x)) by
    refine ⟨fun h => ?_, key d hd⟩
    have := key _ (kind_next_glue hd) h
    rwa [next_glue_next_glue hd] at this
  intro x hx h
  rcases h with h | h | h
  · obtain ⟨e, he, hex⟩ := h
    rw [show C.next (C.glue x) = C.rot (C.flip (C.glue x)) from C.next_apply _, isEndCorner_rot]
    exact Or.inl ⟨e, he, Setoid.trans' _ hex (Relation.EqvGen.rel _ _ ⟨hx, rfl⟩)⟩
  · have := (hK.of_isEndVertical hS hcap hs h).1.2.2
    rw [C.rot_rot_rot, hx] at this
    cases this
  · obtain ⟨e, he, hex⟩ := h
    refine Or.inl ⟨e, he, Setoid.trans' _ hex (Setoid.symm' _ (Relation.EqvGen.rel _ _
      ⟨kind_next_glue hx, ?_⟩))⟩
    rw [flip_glue_next_glue hx, rot_inv_apply]

omit hcap hs in
/-- The darts of the edge of a rim: the two in the cell of the lake and, across a glued region,
the two in the next cell. -/
theorem exists_of_isEndRim {x : Fin C.size} (h : IsEndRim K x) :
    ∃ e ∈ K, x = e ∨ x = C.flip e ∨
      (C.kind (C.flip e) = .glued ∧ (x = C.glue (C.flip e) ∨ x = C.flip (C.glue (C.flip e)))) := by
  obtain ⟨e, he, hex⟩ := h
  refine ⟨e, he, ?_⟩
  have hk : C.kind e = .lake := (hK.isEndLake e he).kind_eq
  let S : Fin C.size → Prop := fun x => x = e ∨ x = C.flip e ∨
    (C.kind (C.flip e) = .glued ∧ (x = C.glue (C.flip e) ∨ x = C.flip (C.glue (C.flip e))))
  have hflip : ∀ x, S x → S (C.flip x) := by
    rintro x (rfl | rfl | ⟨hg, rfl | rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (C.flip_flip _)
    · exact Or.inr (Or.inr ⟨hg, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨hg, Or.inl (C.flip_flip _)⟩)
  have hglue : ∀ x, S x → S (C.glue x) := by
    rintro x (rfl | rfl | ⟨hg, rfl | rfl⟩)
    · exact Or.inl (C.glue_eq_self (by simp [hk]))
    · by_cases hg : C.kind (C.flip e) = .glued
      · exact Or.inr (Or.inr ⟨hg, Or.inl rfl⟩)
      · exact Or.inr (Or.inl (C.glue_eq_self hg))
    · exact Or.inr (Or.inl (C.glue_glue _))
    · refine Or.inr (Or.inr ⟨hg, Or.inr (C.glue_eq_self ?_)⟩)
      rw [hS _ hg, C.flip_flip]
      simp [hk]
  refine Iff.mp (iff_of_eq (circleSetoid_le (r := Setoid.ker S) (fun z => propext
    ⟨hflip z, fun h => ?_⟩) (fun z => propext ⟨hglue z, fun h => ?_⟩) hex)) (Or.inl rfl)
  · simpa [C.flip_flip] using hflip _ h
  · simpa [C.glue_glue] using hglue _ h

omit hK hS hcap hs in
/-- The edge leaving a lake makes the corner at its tail one. -/
theorem isEndCorner_of_mem {e : Fin C.size} (he : e ∈ K) : IsEndCorner K e :=
  Or.inr (Or.inl ⟨e, he, Setoid.refl' _ _⟩)

/-- **The rims run between such corners.** -/
theorem isEndCorner_of_isEndRim {x : Fin C.size} (h : IsEndRim K x) :
    IsEndCorner K x ∧ IsEndCorner K (C.next x) := by
  obtain ⟨e, he, hx⟩ := hK.exists_of_isEndRim hS h
  have h₀ := isEndCorner_of_mem he
  have h₁ := isEndCorner_of_mem (hK.next_mem e he)
  have hn : ∀ y, IsEndCorner K (C.flip y) ↔ IsEndCorner K (C.next y) := fun y => by
    rw [next_apply, isEndCorner_rot]
  have hf : ∀ y, IsEndCorner K y ∧ IsEndCorner K (C.next y) →
      IsEndCorner K (C.flip y) ∧ IsEndCorner K (C.next (C.flip y)) := fun y hy =>
    ⟨(hn y).2 hy.2, by rw [C.next_flip, isEndCorner_rot]; exact hy.1⟩
  rcases hx with rfl | rfl | ⟨hg, hx⟩
  · exact ⟨h₀, h₁⟩
  · exact hf e ⟨h₀, h₁⟩
  · have hg' : IsEndCorner K (C.glue (C.flip e)) ∧
        IsEndCorner K (C.next (C.glue (C.flip e))) := by
      obtain ⟨a₀, a₁⟩ := hf e ⟨h₀, h₁⟩
      refine ⟨?_, (hK.isEndCorner_next_glue hS hcap hs hg).2 a₀⟩
      have hk : C.kind (C.next (C.flip e)) = .glued := by
        rw [next_apply, C.kind_next]
        exact hg
      have := (hK.isEndCorner_next_glue hS hcap hs hk).2 a₁
      have e' := C.next_glue_next _ hg
      simp only [next_apply] at this e' ⊢
      rwa [e'] at this
    rcases hx with rfl | rfl
    · exact hg'
    · exact hf _ hg'

/-- The curve at a corner from the edge that leaves the lakes there. -/
theorem endOwner_eq {d v : Fin C.size} (hv : IsEndVertical K v)
    (hd : d = v ∨ d = C.rot v ∨ d = C.rot (C.rot v)) : P.endOwner K d = P.firstCurve v := by
  have n₁ := hK.not_isEndVertical_rot hS hcap hs hv
  have n₂ := hK.not_isEndVertical_rot_rot hS hcap hs hv
  rcases hd with rfl | rfl | rfl <;> simp [endOwner, C.rot_rot_rot, hv, n₁, n₂]

/-- The curve is one at all three darts of a corner. -/
theorem endOwner_rot (d : Fin C.size) : P.endOwner K (C.rot d) = P.endOwner K d := by
  by_cases h : IsEndCorner K d
  · rcases h with h | h | h
    · rw [hK.endOwner_eq hS hcap hs h (.inr (.inl rfl)), hK.endOwner_eq hS hcap hs h (.inl rfl)]
    · rw [hK.endOwner_eq hS hcap hs h (.inl rfl),
        hK.endOwner_eq hS hcap hs h (d := d) (.inr (.inr (C.rot_rot_rot d).symm))]
    · rw [hK.endOwner_eq hS hcap hs h (d := C.rot d) (.inr (.inr (C.rot_rot_rot _).symm)),
        hK.endOwner_eq hS hcap hs h (d := d) (.inr (.inl (C.rot_rot_rot d).symm))]
  · have h' : ¬ IsEndCorner K (C.rot d) := by rwa [isEndCorner_rot]
    simp only [IsEndCorner, not_or] at h h'
    simp [endOwner, h, h'.2.2]

/-- **Along a rim the curve stays.** -/
theorem endOwner_next {x : Fin C.size} (h : IsEndRim K x) :
    P.endOwner K (C.next x) = P.endOwner K x := by
  obtain ⟨e, he, hx⟩ := hK.exists_of_isEndRim hS h
  have hf : ∀ y, P.endOwner K (C.next y) = P.endOwner K y →
      P.endOwner K (C.next (C.flip y)) = P.endOwner K (C.flip y) := fun y hy => by
    rw [C.next_flip, hK.endOwner_rot hS hcap hs, ← hy, next_apply,
      hK.endOwner_rot hS hcap hs]
  have hne := hK.next_mem e he
  have hv : IsEndVertical K (C.rot e) := ⟨e, he, Setoid.refl' _ _⟩
  have hv' : IsEndVertical K (C.rot (C.next e)) := ⟨_, hne, Setoid.refl' _ _⟩
  have a := hK.count_rot_pos he
  have a' := hK.count_rot_pos hne
  have harc := (hK.isEndLake e he).arc_eq e (Perm.SameCycle.refl _ _) a a'
  have hbase : P.endOwner K (C.next e) = P.endOwner K e := by
    rw [hK.endOwner_eq hS hcap hs hv' (.inr (.inr (C.rot_rot_rot _).symm)),
      hK.endOwner_eq hS hcap hs hv (.inr (.inr (C.rot_rot_rot _).symm)),
      firstCurve_of_pos a, firstCurve_of_pos a']
    refine congrArg some (Quotient.sound (Setoid.symm' _ ?_))
    refine Setoid.trans' _ (circleSetoid_left P.arc P.flipPoint _) ?_
    rw [harc]
    exact Setoid.symm' _ (circleSetoid_right P.arc P.flipPoint _)
  rcases hx with rfl | rfl | ⟨hg, hx⟩
  · exact hbase
  · exact hf e hbase
  · suffices hglue : P.endOwner K (C.next (C.glue (C.flip e))) =
        P.endOwner K (C.glue (C.flip e)) by
      rcases hx with rfl | rfl
      exacts [hglue, hf _ hglue]
    set v := C.rot e with hv₀
    set v' := C.rot (C.next e) with hv₁
    have hk : C.kind v = .glued := (kind_rot e).trans hg
    have hx' : C.next (C.flip v') = C.flip e := by
      simp [hv₁, next_apply, C.flip_flip, C.rot_rot_rot]
    have hk' : C.kind (C.flip v') = .glued := by
      rw [← C.kind_next (C.flip v'), ← next_apply, hx']
      exact hg
    have ht : C.glue (C.flip e) = C.rot (C.flip (C.glue v)) := by
      have h := C.next_glue_next (C.flip e) hg
      simp only [C.flip_flip] at h
      exact h.symm
    have hh : C.next (C.glue (C.flip e)) = C.glue (C.flip v') := by
      rw [← hx']
      have h := C.next_glue_next _ hk'
      simp only [next_apply] at h ⊢
      exact h
    have h₀ : IsEndVertical K (C.flip (C.glue v)) :=
      ⟨e, he, Relation.EqvGen.rel _ _ ⟨hk, rfl⟩⟩
    have h₁ : IsEndVertical K (C.glue (C.flip v')) :=
      ⟨_, hne, Setoid.symm' _ (Relation.EqvGen.rel _ _
        ⟨(C.kind_glue _).trans hk', by rw [C.glue_glue, C.flip_flip]⟩)⟩
    have a₀ : 0 < P.count (C.flip (C.glue v)) := by rwa [P.count_flip, P.count_glue]
    have a₁ : 0 < P.count (C.glue (C.flip v')) := by rwa [P.count_glue, P.count_flip]
    rw [hh, hK.endOwner_eq hS hcap hs h₁ (.inl rfl),
      hK.endOwner_eq hS hcap hs h₀ (.inr (.inl ht)), firstCurve_of_pos a₀, firstCurve_of_pos a₁]
    refine congrArg some (Quotient.sound ?_)
    have p₀ := (flipPoint_gluePoint_first (P := P) hk a a₀).symm
    have p₁ := (gluePoint_flipPoint_first (P := P) hk' a' a₁).symm
    rw [p₀, p₁, ← harc, ← P.arc_gluePoint]
    exact Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left P.arc P.flipPoint _))
      (circleSetoid_right P.arc P.flipPoint _)

end IsEndLakes

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
