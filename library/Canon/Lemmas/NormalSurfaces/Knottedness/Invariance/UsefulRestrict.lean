/-
Useful complexes stay useful on closed lists of darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Restrict
import Canon.Lemmas.NormalSurfaces.Knottedness.Relabel
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# Usefulness and closed lists of darts

A closed list of darts is a union of components. A surface on it is a surface of the complex
without points elsewhere; when it is a connected one with a point on a lake, the side of its
boundary that is trivial lies on the list.

## Main definitions

* `PatternedComplex.IsClosedList.extendPattern`: a pattern on the list as one of the complex.

## Main results

* `PatternedComplex.IsUseful.restrict`: usefulness passes to closed lists of darts.
* `PatternedComplex.IsRelabelling.isUseful`: usefulness does not depend on the numbering.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- An injective map onto a union of classes of a relation, carrying one relation to the other,
reflects the generated equivalence. -/
theorem eqvGen_iff_of_saturated {X Y : Type*} (g : X → Y) (hg : Function.Injective g)
    {r : X → X → Prop} {s : Y → Y → Prop} (hfwd : ∀ x y, r x y → s (g x) (g y))
    (hout : ∀ x v, s (g x) v → ∃ y, g y = v ∧ r x y)
    (hin : ∀ u y, s u (g y) → ∃ x, g x = u ∧ r x y) (x y : X) :
    Relation.EqvGen s (g x) (g y) ↔ Relation.EqvGen r x y := by
  constructor
  · intro h
    suffices ∀ u v, Relation.EqvGen s u v →
        ((∃ x, g x = u) ↔ ∃ y, g y = v) ∧
          ∀ x y, g x = u → g y = v → Relation.EqvGen r x y from
      (this _ _ h).2 x y rfl rfl
    intro u v huv
    induction huv with
    | rel u v h' =>
      refine ⟨⟨fun ⟨x, hx⟩ => ?_, fun ⟨y, hy⟩ => ?_⟩, fun x y hx hy => ?_⟩
      · obtain ⟨y, hy, -⟩ := hout x v (hx ▸ h')
        exact ⟨y, hy⟩
      · obtain ⟨x, hx, -⟩ := hin u y (hy ▸ h')
        exact ⟨x, hx⟩
      · obtain ⟨y', hy', hr⟩ := hout x v (hx ▸ h')
        exact hg (hy'.trans hy.symm) ▸ Relation.EqvGen.rel _ _ hr
    | refl u => exact ⟨Iff.rfl, fun x y hx hy => hg (hx.trans hy.symm) ▸ Relation.EqvGen.refl _⟩
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun x y hx hy => Relation.EqvGen.symm _ _ (ih.2 y x hy hx)⟩
    | trans u w v _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun x y hx hy => ?_⟩
      obtain ⟨z, hz⟩ := ih.1.1 ⟨x, hx⟩
      exact Relation.EqvGen.trans _ _ _ (ih.2 x z hx hz) (ih'.2 z y hz hy)
  · intro h
    induction h with
    | rel a b h' => exact Relation.EqvGen.rel _ _ (hfwd a b h')
    | refl a => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

namespace PatternedComplex

namespace IsClosedList

variable {C : PatternedComplex} {L : List (Fin C.size)} (h : C.IsClosedList L)
  (Q : (C.restrict L h).Pattern)

/-- The numbers of points of a pattern on the list, none elsewhere. -/
def extendCount (d : Fin C.size) : ℕ :=
  if hd : d ∈ L then Q.count (h.placeEquiv ⟨d, hd⟩) else 0

/-- On the list the numbers are the given ones. -/
theorem extendCount_get (i : Fin (C.restrict L h).size) :
    h.extendCount Q (L.get i) = Q.count i := by
  rw [extendCount, dif_pos (List.get_mem L i)]
  exact congrArg Q.count (h.get_injective (h.get_placeEquiv _))

/-- Points of the extension lie on the list. -/
theorem mem_of_extendCount {d : Fin C.size} (hd : h.extendCount Q d ≠ 0) : d ∈ L := by
  by_contra hn
  exact hd (dif_neg hn)

/-- A point on the list as one of the complex. -/
def extendPoint (p : Point Q.count) : Point (h.extendCount Q) :=
  ⟨L.get p.1, ⟨p.2.1, by rw [h.extendCount_get Q]; exact p.2.2⟩⟩

/-- A place on the list as one of the complex. -/
def extendPlace (x : Place Q.count) : Place (h.extendCount Q) :=
  ⟨L.get x.1, ⟨x.2.1, by rw [h.extendCount_get Q]; exact x.2.2⟩⟩

/-- Different places stay different. -/
theorem extendPlace_injective : Function.Injective (h.extendPlace Q) := fun _ _ e =>
  Place.ext_val (h.get_injective (congrArg Sigma.fst e))
    (congrArg (fun z : Place (h.extendCount Q) => z.2.1) e)

/-- Every place on the list is reached. -/
theorem exists_extendPlace {z : Place (h.extendCount Q)} (hz : z.1 ∈ L) :
    ∃ x, h.extendPlace Q x = z := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hz
  refine ⟨⟨i, ⟨z.2.1, ?_⟩⟩, Place.ext_val hi rfl⟩
  have := z.2.2
  have e := h.extendCount_get Q i
  rw [hi] at e
  omega

/-- Points and places on the list correspond. -/
theorem place_extendPoint (p : Point Q.count) :
    (h.extendPoint Q p).place = h.extendPlace Q p.place :=
  Place.ext_val rfl rfl

/-- The points of the extension are those on the list. -/
noncomputable def extendEquiv : Point Q.count ≃ Point (h.extendCount Q) :=
  Equiv.ofBijective (h.extendPoint Q) ⟨fun _ _ e =>
    Point.ext_val (h.get_injective (congrArg Sigma.fst e))
      (congrArg (fun z : Point (h.extendCount Q) => z.2.1) e), fun q => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1
      (h.mem_of_extendCount Q (d := q.1) (by have := q.2.2; omega))
    refine ⟨⟨i, ⟨q.2.1, ?_⟩⟩, Point.ext_val hi rfl⟩
    have := q.2.2
    have e := h.extendCount_get Q i
    rw [hi] at e
    omega⟩

/-- The place after a place corresponds. -/
theorem succPlace_extendPlace (x : Place Q.count) :
    succPlace (h.extendCount Q) (h.extendPlace Q x) =
      h.extendPlace Q (succPlace Q.count x) := by
  by_cases hx : x.2.1 < Q.count x.1
  · have hy : (h.extendPlace Q x).2.1 < h.extendCount Q (h.extendPlace Q x).1 := by
      show x.2.1 < h.extendCount Q (L.get x.1)
      rwa [h.extendCount_get]
    rw [succPlace, dif_pos hy, succPlace, dif_pos hx]
    exact Place.ext_val rfl rfl
  · have hy : ¬ (h.extendPlace Q x).2.1 < h.extendCount Q (h.extendPlace Q x).1 := by
      show ¬ x.2.1 < h.extendCount Q (L.get x.1)
      rwa [h.extendCount_get]
    rw [succPlace, dif_neg hy, succPlace, dif_neg hx]
    exact Place.ext_val (h.get_next _).symm rfl

/-- The cyclic order of places corresponds. -/
theorem between_extendPlace_iff (x y z : Place Q.count) :
    Between (h.extendPlace Q x) (h.extendPlace Q y) (h.extendPlace Q z) ↔ Between x y z := by
  have key : ∀ k, (succPlace (h.extendCount Q))^[k] (h.extendPlace Q x) =
      h.extendPlace Q ((succPlace Q.count)^[k] x) := fun k =>
    ((Function.Semiconj.iterate_right (fun w => (h.succPlace_extendPlace Q w).symm) k).eq x).symm
  simp only [Between, key, (h.extendPlace_injective Q).eq_iff, ne_eq]

/-- Carrying points along corresponding maps of the darts corresponds. -/
theorem reversePoint_extendPoint {f : Perm (Fin C.size)} {hf : ∀ d, f (f d) = d}
    {hc : ∀ d, h.extendCount Q (f d) = h.extendCount Q d} {f' : Perm (Fin (C.restrict L h).size)}
    {hf' : ∀ i, f' (f' i) = i} {hc' : ∀ i, Q.count (f' i) = Q.count i}
    (hff : ∀ i, L.get (f' i) = f (L.get i)) (p : Point Q.count) :
    reversePoint f hf hc (h.extendPoint Q p) =
      h.extendPoint Q (reversePoint (C := C.restrict L h) f' hf' hc' p) := by
  by_cases e : f' p.1 = p.1
  · have e' : f (h.extendPoint Q p).1 = (h.extendPoint Q p).1 :=
      (hff p.1).symm.trans (congrArg L.get e)
    rw [reversePoint_apply_of_eq e', reversePoint_apply_of_eq e]
  · have e' : f (h.extendPoint Q p).1 ≠ (h.extendPoint Q p).1 := fun e' =>
      e (h.get_injective ((hff p.1).trans e'))
    rw [reversePoint_apply_of_ne e', reversePoint_apply_of_ne e]
    exact Point.ext_val (hff p.1).symm (by simp [extendPoint, extendCount_get])

/-- The bijection of points is that of places. -/
theorem extendEquiv_apply (p : Point Q.count) : h.extendEquiv Q p = h.extendPoint Q p :=
  rfl

/-- The numbers agree on the two ends of an edge. -/
theorem extendCount_flip (d : Fin C.size) : h.extendCount Q (C.flip d) = h.extendCount Q d := by
  by_cases hd : d ∈ L
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hd
    rw [← get_restrict_flip h i]
    exact (h.extendCount_get Q _).trans ((Q.count_flip i).trans (h.extendCount_get Q i).symm)
  · rw [extendCount, extendCount, dif_neg hd, dif_neg fun e => hd ((h.flip_mem_iff d).1 e)]

/-- The numbers agree on glued edges. -/
theorem extendCount_glue (d : Fin C.size) : h.extendCount Q (C.glue d) = h.extendCount Q d := by
  by_cases hd : d ∈ L
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hd
    rw [← get_restrict_glue h i]
    exact (h.extendCount_get Q _).trans ((Q.count_glue i).trans (h.extendCount_get Q i).symm)
  · rw [extendCount, extendCount, dif_neg hd, dif_neg fun e => hd ((h.glue_mem_iff d).1 e)]

/-- A pattern on a closed list as a pattern of the complex. -/
noncomputable def extendPattern : C.Pattern where
  count := h.extendCount Q
  count_flip := h.extendCount_flip Q
  count_glue := h.extendCount_glue Q
  count_eq_zero_of_cap d hd := by
    by_contra hn
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (h.mem_of_extendCount Q hn)
    exact hn ((h.extendCount_get Q i).trans (Q.count_eq_zero_of_cap i hd))
  arc := (h.extendEquiv Q).permCongr Q.arc
  arc_arc q := by simp [Q.arc_arc]
  arc_ne q e := by
    obtain ⟨p, rfl⟩ := (h.extendEquiv Q).surjective q
    simp [Q.arc_ne] at e
  sameRegion_arc q := by
    obtain ⟨p, rfl⟩ := (h.extendEquiv Q).surjective q
    rw [permCongr_apply, symm_apply_apply]
    exact (h.sameRegion_iff _ _).1 (Q.sameRegion_arc p)
  between_arc p q := by
    obtain ⟨p, rfl⟩ := (h.extendEquiv Q).surjective p
    obtain ⟨q, rfl⟩ := (h.extendEquiv Q).surjective q
    rw [permCongr_apply, permCongr_apply, symm_apply_apply, symm_apply_apply,
      h.extendEquiv_apply Q, h.extendEquiv_apply Q, h.extendEquiv_apply Q, h.extendEquiv_apply Q,
      h.place_extendPoint Q, h.place_extendPoint Q, h.place_extendPoint Q, h.place_extendPoint Q,
      h.between_extendPlace_iff Q, h.between_extendPlace_iff Q]
    exact Q.between_arc p q
  arc_glue q := by
    obtain ⟨p, rfl⟩ := (h.extendEquiv Q).surjective q
    have hg : ∀ p, reversePoint C.glue C.glue_glue (h.extendCount_glue Q) (h.extendPoint Q p) =
        h.extendPoint Q (Q.gluePoint p) := fun p =>
      h.reversePoint_extendPoint Q (get_restrict_glue h) p
    rw [permCongr_apply, permCongr_apply, symm_apply_apply, h.extendEquiv_apply Q p,
      h.extendEquiv_apply Q (Q.arc p), hg, hg, ← h.extendEquiv_apply Q (Q.gluePoint p),
      symm_apply_apply, h.extendEquiv_apply Q, Q.arc_gluePoint]

/-- The arcs correspond. -/
theorem arc_extendPoint (p : Point Q.count) :
    (h.extendPattern Q).arc (h.extendPoint Q p) = h.extendPoint Q (Q.arc p) :=
  (congrArg (fun z => h.extendEquiv Q (Q.arc z))
    ((h.extendEquiv Q).symm_apply_apply p) :)

/-- The other sides of points correspond. -/
theorem flipPoint_extendPoint (p : Point Q.count) :
    (h.extendPattern Q).flipPoint (h.extendPoint Q p) = h.extendPoint Q (Q.flipPoint p) :=
  h.reversePoint_extendPoint Q (get_restrict_flip h) p

/-- The glued points correspond. -/
theorem gluePoint_extendPoint (p : Point Q.count) :
    (h.extendPattern Q).gluePoint (h.extendPoint Q p) = h.extendPoint Q (Q.gluePoint p) :=
  h.reversePoint_extendPoint Q (get_restrict_glue h) p

/-- The extension of a disc is a disc. -/
theorem isDisc_extendPattern (hQ : Q.IsDisc) : (h.extendPattern Q).IsDisc := by
  obtain ⟨hc, hχ, p, hp⟩ := hQ
  refine ⟨fun a b => ?_, ?_, h.extendPoint Q p, hp⟩
  · obtain ⟨a, rfl⟩ := (h.extendEquiv Q).surjective a
    obtain ⟨b, rfl⟩ := (h.extendEquiv Q).surjective b
    refine (Setoid.eqvGen_le (s := Relation.EqvGen.setoid (fun x y : Point (h.extendCount Q) =>
      y = (h.extendPattern Q).arc x ∨ y = (h.extendPattern Q).flipPoint x ∨
        y = (h.extendPattern Q).gluePoint x) |>.comap (h.extendPoint Q)) ?_ (hc a b) :)
    intro x y hxy
    refine Relation.EqvGen.rel _ _ ?_
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl (h.arc_extendPoint Q x).symm
    · exact Or.inr (Or.inl (h.flipPoint_extendPoint Q x).symm)
    · exact Or.inr (Or.inr (h.gluePoint_extendPoint Q x).symm)
  · rw [← hχ, Pattern.eulerChar, Pattern.eulerChar,
      numCircles_congr (h.extendEquiv Q) (a' := (h.extendPattern Q).flipPoint)
        (b' := (h.extendPattern Q).gluePoint) (fun x => (h.flipPoint_extendPoint Q x).symm)
        (fun x => (h.gluePoint_extendPoint Q x).symm),
      numCircles_congr (h.extendEquiv Q) (a' := (h.extendPattern Q).arc)
        (b' := (h.extendPattern Q).gluePoint) (fun x => (h.arc_extendPoint Q x).symm)
        (fun x => (h.gluePoint_extendPoint Q x).symm),
      numCircles_congr (h.extendEquiv Q) (a' := (h.extendPattern Q).arc)
        (b' := (h.extendPattern Q).flipPoint) (fun x => (h.arc_extendPoint Q x).symm)
        (fun x => (h.flipPoint_extendPoint Q x).symm)]
    rfl

/-- The extension crosses the marks as often. -/
theorem crossings_extendPattern : (h.extendPattern Q).crossings = Q.crossings := by
  classical
  simp only [Pattern.crossings, Finset.sum_filter]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image L.get)) fun d _ hd => ?_,
    Finset.sum_image fun a _ b _ e => h.get_injective e]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [show (h.extendPattern Q).count (L.get i) = Q.count i from h.extendCount_get Q i]
      rfl
  · have hd' : d ∉ L := fun e => hd <| by
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 e
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    rw [show (h.extendPattern Q).count d = 0 from dif_neg hd']
    simp

/-- Segments correspond. -/
theorem gapSetoid_extendPlace_iff (x y : Place Q.count) :
    (h.extendPattern Q).gapSetoid (h.extendPlace Q x) (h.extendPlace Q y) ↔ Q.gapSetoid x y := by
  have hflip : ∀ x, (h.extendPattern Q).reverseGap C.flip (h.extendCount_flip Q)
      (h.extendPlace Q x) = h.extendPlace Q (Q.reverseGap (C.restrict L h).flip Q.count_flip x) :=
    fun x => Place.ext_val (get_restrict_flip h x.1).symm
      (congrArg (· - x.2.1) (h.extendCount_get Q x.1))
  have hglue : ∀ x, (h.extendPattern Q).reverseGap C.glue (h.extendCount_glue Q)
      (h.extendPlace Q x) = h.extendPlace Q (Q.reverseGap (C.restrict L h).glue Q.count_glue x) :=
    fun x => Place.ext_val (get_restrict_glue h x.1).symm
      (congrArg (· - x.2.1) (h.extendCount_get Q x.1))
  have hne : ∀ x : Place Q.count, C.glue (L.get x.1) ≠ L.get x.1 ↔
      (C.restrict L h).glue x.1 ≠ x.1 := fun x => by
    rw [← get_restrict_glue h x.1]
    exact h.get_injective.ne_iff
  refine eqvGen_iff_of_saturated (h.extendPlace Q) (h.extendPlace_injective Q) ?_ ?_ ?_ x y
  · rintro a b (rfl | ⟨ha, rfl⟩)
    · exact Or.inl (hflip a).symm
    · exact Or.inr ⟨(hne a).2 ha, (hglue a).symm⟩
  · rintro a v (rfl | ⟨ha, rfl⟩)
    · exact ⟨_, (hflip a).symm, Or.inl rfl⟩
    · exact ⟨_, (hglue a).symm, Or.inr ⟨(hne a).1 ha, rfl⟩⟩
  · rintro u b (e | ⟨hu, e⟩)
    · obtain ⟨a, rfl⟩ := h.exists_extendPlace Q (z := u) ((h.flip_mem_iff u.1).1
        (Eq.subst (motive := fun z => z ∈ L) (congrArg Sigma.fst e) (List.get_mem L b.1)))
      exact ⟨a, rfl, Or.inl (h.extendPlace_injective Q (e.trans (hflip a)))⟩
    · obtain ⟨a, rfl⟩ := h.exists_extendPlace Q (z := u) ((h.glue_mem_iff u.1).1
        (Eq.subst (motive := fun z => z ∈ L) (congrArg Sigma.fst e) (List.get_mem L b.1)))
      exact ⟨a, rfl, Or.inr ⟨(hne a).1 hu, h.extendPlace_injective Q (e.trans (hglue a))⟩⟩

/-- The next gaps correspond. -/
theorem nextGap_extendPlace (x : Place Q.count) :
    (h.extendPattern Q).nextGap (h.extendPlace Q x) = h.extendPlace Q (Q.nextGap x) := by
  by_cases hx : x.2.1 < Q.count x.1
  · have hy : (h.extendPlace Q x).2.1 < h.extendCount Q (h.extendPlace Q x).1 := by
      show x.2.1 < h.extendCount Q (L.get x.1)
      rwa [h.extendCount_get]
    refine (dif_pos hy).trans (Eq.trans ?_ (congrArg (h.extendPlace Q) (dif_pos hx)).symm)
    rw [← h.place_extendPoint, ← h.arc_extendPoint]
    exact congrArg (fun z => ((h.extendPattern Q).arc z).place) (Point.ext_val rfl rfl)
  · have hy : ¬ (h.extendPlace Q x).2.1 < h.extendCount Q (h.extendPlace Q x).1 := by
      show ¬ x.2.1 < h.extendCount Q (L.get x.1)
      rwa [h.extendCount_get]
    refine (dif_neg hy).trans (Eq.trans ?_ (congrArg (h.extendPlace Q) (dif_neg hx)).symm)
    exact Place.ext_val (h.get_next _).symm rfl

/-- The next gap of a place on the list is on it, and conversely. -/
theorem nextGap_mem_iff (u : Place (h.extendPattern Q).count) :
    ((h.extendPattern Q).nextGap u).1 ∈ L ↔ u.1 ∈ L := by
  by_cases hu : u.2.1 < (h.extendPattern Q).count u.1
  · have hmem := h.mem_of_extendCount Q (d := u.1) (Nat.ne_zero_of_lt hu)
    rw [Pattern.nextGap, dif_pos hu]
    exact iff_of_true
      (h.mem_of_extendCount Q (d := ((h.extendPattern Q).arc ⟨u.1, ⟨u.2.1, hu⟩⟩).1)
        (Nat.ne_zero_of_lt ((h.extendPattern Q).arc ⟨u.1, ⟨u.2.1, hu⟩⟩).2.2)) hmem
  · rw [Pattern.nextGap, dif_neg hu]
    exact (h.rot_mem_iff _).trans (h.flip_mem_iff u.1)

/-- Faces correspond. -/
theorem faceSetoid_extendPlace_iff (x y : Place Q.count) :
    (h.extendPattern Q).faceSetoid (h.extendPlace Q x) (h.extendPlace Q y) ↔
      Q.faceSetoid x y := by
  refine eqvGen_iff_of_saturated (h.extendPlace Q) (h.extendPlace_injective Q) ?_ ?_ ?_ x y
  · rintro a b rfl
    exact (h.nextGap_extendPlace Q a).symm
  · rintro a v rfl
    exact ⟨_, (h.nextGap_extendPlace Q a).symm, rfl⟩
  · intro u b e
    obtain ⟨a, rfl⟩ := h.exists_extendPlace Q (z := u)
      ((h.nextGap_mem_iff Q u).1
        (Eq.subst (motive := fun z => z ∈ L) (congrArg Sigma.fst e) (List.get_mem L b.1)))
    exact ⟨a, rfl, h.extendPlace_injective Q (e.trans (h.nextGap_extendPlace Q a))⟩

/-- Vertices correspond. -/
theorem vertexSetoid_get_iff (i j : Fin (C.restrict L h).size) :
    C.vertexSetoid (L.get i) (L.get j) ↔ (C.restrict L h).vertexSetoid i j := by
  refine eqvGen_iff_of_saturated L.get h.get_injective ?_ ?_ ?_ i j
  · rintro a b (rfl | ⟨hk, rfl⟩)
    · exact Or.inl (get_restrict_rot h a)
    · exact Or.inr ⟨hk, (h.get_next _).trans (congrArg C.next (get_restrict_glue h a))⟩
  · rintro a v (rfl | ⟨hk, rfl⟩)
    · exact ⟨_, get_restrict_rot h a, Or.inl rfl⟩
    · exact ⟨_, (h.get_next _).trans (congrArg C.next (get_restrict_glue h a)),
        Or.inr ⟨hk, rfl⟩⟩
  · rintro u b (e | ⟨hk, e⟩)
    · obtain ⟨a, rfl⟩ := List.mem_iff_get.1 ((h.rot_mem_iff u).1 (e ▸ List.get_mem L b))
      exact ⟨a, rfl, Or.inl (h.get_injective (e.trans (get_restrict_rot h a).symm))⟩
    · obtain ⟨a, rfl⟩ := List.mem_iff_get.1 ((h.glue_mem_iff u).1 ((h.flip_mem_iff _).1
        ((h.rot_mem_iff _).1 (e ▸ List.get_mem L b))))
      exact ⟨a, rfl, Or.inr ⟨hk, h.get_injective
        (e.trans ((h.get_next _).trans (congrArg C.next (get_restrict_glue h a))).symm)⟩⟩

/-- All gaps of a trivial side of the extension lie on the list. -/
theorem mem_of_isTrivialSide (hQ : Q.IsDisc) {col : Place (h.extendPattern Q).count → Bool}
    (ht : (h.extendPattern Q).IsTrivialSide col) :
    ∀ z : (h.extendPattern Q).sideGaps col, z.1.1 ∈ L := by
  classical
  have hc := ht.isColouring
  obtain ⟨hdisc, -⟩ := ht.isDiscSide
  obtain ⟨-, -, p, hp⟩ := hQ
  have hp' : C.kind (L.get p.1) = .lake := hp
  have hpt := hc.point (h.extendPoint Q p) hp'
  obtain ⟨z₀, hz₀⟩ : ∃ z : (h.extendPattern Q).sideGaps col, z.1.1 ∈ L := by
    cases hb : col ((h.extendPattern Q).gapBefore (h.extendPoint Q p))
    · rw [hb] at hpt
      exact ⟨⟨_, hp', hpt⟩, List.get_mem L p.1⟩
    · exact ⟨⟨_, hp', hb⟩, List.get_mem L p.1⟩
  intro z
  suffices hiff : ∀ a b : Place (h.extendCount Q), (h.extendPattern Q).gapSetoid a b ∨
      (h.extendPattern Q).faceSetoid a b → (a.1 ∈ L ↔ b.1 ∈ L) by
    exact (Iff.of_eq (Setoid.eqvGen_le (s := Setoid.ker
      fun w : (h.extendPattern Q).sideGaps col => w.1.1 ∈ L)
      (fun _ _ e => propext (hiff _ _ e)) (hdisc z₀ z))).1 hz₀
  rintro a b (hab | hab)
  · refine Iff.of_eq (Setoid.eqvGen_le (s := Setoid.ker fun w : Place (h.extendCount Q) =>
      w.1 ∈ L) ?_ hab)
    rintro u v (rfl | ⟨-, rfl⟩)
    · exact propext (h.flip_mem_iff u.1).symm
    · exact propext (h.glue_mem_iff u.1).symm
  · refine Iff.of_eq (Setoid.eqvGen_le (s := Setoid.ker fun w : Place (h.extendCount Q) =>
      w.1 ∈ L) ?_ hab)
    rintro u v rfl
    exact propext (h.nextGap_mem_iff Q u).symm

/-- **A trivial side of an extension is one on the list.** -/
theorem isTrivialSide_of_extendPattern (hQ : Q.IsDisc)
    {col : Place (h.extendPattern Q).count → Bool}
    (ht : (h.extendPattern Q).IsTrivialSide col) :
    Q.IsTrivialSide fun x => col (h.extendPlace Q x) := by
  classical
  have hc := ht.isColouring
  let cQ : Place Q.count → Bool := fun x => col (h.extendPlace Q x)
  obtain ⟨hdisc, hcount⟩ := ht.isDiscSide
  -- the side has a gap on the list, so all of its gaps are there
  have hmem := h.mem_of_isTrivialSide (Q := Q) hQ ht
  let e : Q.sideGaps cQ ≃ (h.extendPattern Q).sideGaps col :=
    Equiv.ofBijective (fun x => ⟨h.extendPlace Q x.1, x.2⟩)
      ⟨fun _ _ hxy => Subtype.ext (h.extendPlace_injective Q (congrArg Subtype.val hxy)),
        fun z => by
          obtain ⟨x, hx⟩ := h.exists_extendPlace Q (hmem z)
          have hz : C.kind (L.get x.1) = .lake ∧ col (h.extendPlace Q x) = true := by
            have := z.2
            rw [← hx] at this
            exact this
          exact ⟨⟨x, hz⟩, Subtype.ext hx⟩⟩
  have htail : ∀ i : Fin (C.restrict L h).size,
      h.extendPlace Q ⟨i, 0⟩ = ⟨L.get i, 0⟩ := fun i => Place.ext_val rfl rfl
  have hmark : ∀ i, Q.IsMarkedTail cQ i ↔ (h.extendPattern Q).IsMarkedTail col (L.get i) :=
    fun i => by
      simp only [Pattern.IsMarkedTail, cQ, htail]
      rfl
  have hvmem : ∀ d, C.kind d = .lake → col ⟨d, 0⟩ = true → d ∈ L := fun d hd hd' =>
    hmem ⟨⟨d, 0⟩, hd, hd'⟩
  refine ⟨⟨fun x y hxy => hc.segment _ _ ((h.gapSetoid_extendPlace_iff Q x y).2 hxy),
    fun i hi => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨fun x y => ?_, ?_⟩, fun i j hi hj => ?_,
    fun A hA heven => ?_⟩
  · have := hc.corner (L.get i) hi
    rw [← h.get_next i] at this
    refine (congrArg col (htail _)).trans (this.trans (congrArg col ?_))
    exact Place.ext_val rfl (by simp [extendPlace, extendCount_get, extendPattern])
  · exact (congrArg col (h.place_extendPoint Q p).symm).trans
      ((hc.point (h.extendPoint Q p) hp).trans
        (congrArg (fun z => !col z) (Place.ext_val rfl rfl)))
  · have e := hc.arc (h.extendPoint Q p) hp
    rw [h.arc_extendPoint] at e
    exact (congrArg col (h.place_extendPoint Q (Q.arc p))).symm.trans
      (e.trans (congrArg col (Place.ext_val rfl rfl)))
  · refine (eqvGen_iff_of_saturated e e.injective (fun a b hab => ?_) (fun a v hav => ?_)
      (fun u b hub => ?_) x y).1 (hdisc (e x) (e y))
    · exact hab.imp (h.gapSetoid_extendPlace_iff Q _ _).2 (h.faceSetoid_extendPlace_iff Q _ _).2
    · obtain ⟨b, rfl⟩ := e.surjective v
      exact ⟨b, rfl, hav.imp (h.gapSetoid_extendPlace_iff Q _ _).1
        (h.faceSetoid_extendPlace_iff Q _ _).1⟩
    · obtain ⟨a, rfl⟩ := e.surjective u
      exact ⟨a, rfl, hub.imp (h.gapSetoid_extendPlace_iff Q _ _).1
        (h.faceSetoid_extendPlace_iff Q _ _).1⟩
  · let eV : {i // (C.restrict L h).kind i = .lake ∧ cQ ⟨i, 0⟩ = true} ≃
        {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} :=
      Equiv.ofBijective (fun i => ⟨L.get i.1, i.2.1, htail i.1 ▸ i.2.2⟩)
        ⟨fun _ _ hij => Subtype.ext (h.get_injective (congrArg Subtype.val hij)), fun d => by
          obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hvmem d.1 d.2.1 d.2.2)
          have hd : C.kind (L.get i) = .lake ∧ col ⟨L.get i, 0⟩ = true := hi ▸ d.2
          exact ⟨⟨i, hd.1, (congrArg col (htail i)).trans hd.2⟩, Subtype.ext hi⟩⟩
    have ev := Nat.card_congr (Quotient.congr
      (ra := (C.restrict L h).vertexSetoid.comap Subtype.val)
      (rb := C.vertexSetoid.comap Subtype.val) eV fun i j => (h.vertexSetoid_get_iff i.1 j.1).symm)
    have eg := Nat.card_congr (Quotient.congr (ra := Q.gapSetoid.comap Subtype.val)
      (rb := (h.extendPattern Q).gapSetoid.comap Subtype.val) e
      fun a b => (h.gapSetoid_extendPlace_iff Q a.1 b.1).symm)
    have ef := Nat.card_congr (Quotient.congr (ra := Q.faceSetoid.comap Subtype.val)
      (rb := (h.extendPattern Q).faceSetoid.comap Subtype.val) e
      fun a b => (h.faceSetoid_extendPlace_iff Q a.1 b.1).symm)
    omega
  · have hbr : ∀ k, Q.IsBranch cQ k → (h.extendPattern Q).IsBranch col (L.get k) := fun k hk =>
      ⟨(hmark k).1 hk.1, hk.2.trans (Nat.card_le_card_of_injective
        (fun m : {m // Q.IsMarkedTail cQ m ∧ (C.restrict L h).vertexSetoid k m} =>
          (⟨L.get m.1, (hmark _).1 m.2.1, (h.vertexSetoid_get_iff _ _).2 m.2.2⟩ :
            {d // (h.extendPattern Q).IsMarkedTail col d ∧ C.vertexSetoid (L.get k) d}))
        fun _ _ hkl => Subtype.ext (h.get_injective (congrArg Subtype.val hkl)))⟩
    exact (h.vertexSetoid_get_iff i j).1 (ht.branch_unique _ _ (hbr i hi) (hbr j hj))
  · have himg := ht.no_circle (L.get '' A) (fun d hd => ?_) fun d hd => ?_
    · exact Set.image_eq_empty.1 himg
    · obtain ⟨i, hi, rfl⟩ := hd
      obtain ⟨h1, h2, j, hj, hne, hg⟩ := hA i hi
      refine ⟨(hmark i).1 h1, (h.extendCount_get Q i).trans h2, L.get j, ⟨j, hj, rfl⟩,
        fun e' => hne (h.get_injective e'), ?_⟩
      exact (Iff.of_eq (congrArg₂ (fun a b => (h.extendPattern Q).gapSetoid a b) (htail i)
        (htail j))).1 ((h.gapSetoid_extendPlace_iff Q _ _).2 hg)
    · obtain ⟨i, hi, rfl⟩ := hd
      rw [Nat.card_congr (Equiv.ofBijective
        (fun k : {j // j ∈ A ∧ (C.restrict L h).vertexSetoid i j} =>
          (⟨L.get k.1, ⟨k.1, k.2.1, rfl⟩, (h.vertexSetoid_get_iff _ _).2 k.2.2⟩ :
            {d // d ∈ L.get '' A ∧ C.vertexSetoid (L.get i) d}))
        ⟨fun _ _ hkl => Subtype.ext (h.get_injective (congrArg Subtype.val hkl)), fun d => by
          obtain ⟨⟨j, hj, hjd⟩, hv⟩ := d.2
          exact ⟨⟨j, hj, (h.vertexSetoid_get_iff _ _).1 (hjd ▸ hv)⟩, Subtype.ext hjd⟩⟩).symm]
      exact heven i hi

end IsClosedList

/-- **Usefulness passes to closed lists of darts.** -/
theorem IsUseful.restrict {C : PatternedComplex} (hC : C.IsUseful) {L : List (Fin C.size)}
    (h : C.IsClosedList L) : (C.restrict L h).IsUseful := fun Q hQ hx => by
  obtain ⟨col, ht⟩ := hC (h.extendPattern Q) (h.isDisc_extendPattern Q hQ)
    (by rw [h.crossings_extendPattern]; exact hx)
  exact ⟨_, h.isTrivialSide_of_extendPattern Q hQ ht⟩

/-- **Usefulness does not depend on the numbering of the darts.** -/
theorem IsRelabelling.isUseful {C C' : PatternedComplex} {e : Fin C.size ≃ Fin C'.size}
    (h : IsRelabelling e) (hC : C.IsUseful) : C'.IsUseful := by
  have hmem : ∀ d, d ∈ List.ofFn e.symm := fun d => List.mem_ofFn.2 ⟨e d, e.symm_apply_apply d⟩
  have hL : C.IsClosedList (List.ofFn e.symm) :=
    ⟨List.nodup_ofFn.2 e.symm.injective, fun d _ => hmem _, fun d _ => hmem _, fun d _ => hmem _⟩
  have hsize : (C.restrict _ hL).size = C'.size := List.length_ofFn
  have hget : ∀ j : Fin (C.restrict _ hL).size,
      (List.ofFn e.symm).get j = e.symm (Fin.cast hsize j) := fun j => List.get_ofFn _ _
  have htable : (C.restrict _ hL).table = C'.table := by
    refine List.ext_getElem (by simp [hsize]) fun i hi hi' => ?_
    rw [length_table] at hi hi'
    have key : ∀ {f : Perm (Fin C.size)} {f' : Perm (Fin C'.size)}
        {g : Perm (Fin (C.restrict _ hL).size)}, (∀ d, e.symm (f' d) = f (e.symm d)) →
        (∀ j, (List.ofFn e.symm).get (g j) = f ((List.ofFn e.symm).get j)) →
        (g ⟨i, hi⟩ : ℕ) = f' ⟨i, hi'⟩ := by
      intro f f' g hf hg
      exact congrArg (fun z : Fin C'.size => (z : ℕ)) (e.symm.injective
        ((hget (g ⟨i, hi⟩)).symm.trans ((hg ⟨i, hi⟩).trans ((congrArg f (hget ⟨i, hi⟩)).trans
          (hf (Fin.cast hsize ⟨i, hi⟩)).symm))))
    simp only [table, List.getElem_ofFn]
    refine Prod.ext (key (fun d => (h.symm.rot d).symm) (get_restrict_rot hL))
      (Prod.ext (key (fun d => (h.symm.flip d).symm) (get_restrict_flip hL))
        (Prod.ext ?_ (Prod.ext (key (fun d => (h.symm.glue d).symm) (get_restrict_glue hL)) ?_)))
    · exact congrArg RegionKind.code ((congrArg C.kind (hget ⟨i, hi⟩)).trans (h.symm.kind _))
    · exact (congrArg C.mark (hget ⟨i, hi⟩)).trans (h.symm.mark _)
  rw [← table_injective htable]
  exact hC.restrict hL

end PatternedComplex

end NormalSurfaces.Knottedness
