/-
Plate data taken back along a part map.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafGroup
import Canon.Lemmas.NormalSurfaces.Knottedness.Relabel

/-!
# Plates in a part

Plates that are glued into a part of a complex are plates of the part: putting them into the part
and putting them into the complex gives the same cells.

## Main results

* `PatternedComplex.IsPartMap.exists_pullback`: plate data inside the image of a part map come from
  plate data of the part, and the plated complexes are relabellings of one another.
-/

namespace NormalSurfaces.Knottedness

open Equiv

namespace PatternedComplex.IsPartMap

variable {X U : PatternedComplex} {f : Fin X.size → Fin U.size} (h : IsPartMap f)
include h

/-- Steps along a rim correspond. -/
theorem next_iterate (n : ℕ) (x : Fin X.size) : U.next^[n] (f x) = f (X.next^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h.next]

omit h in
/-- A bijection of the darts of two sets of plates that keeps the structure is a relabelling of
the plated complexes. -/
private theorem exists_isRelabelling_plated {D' : X.PlateData} {D : U.PlateData}
    (M : D'.PlateDart → D.PlateDart) (hM : Function.Bijective M)
    (hnext : ∀ u, M (D'.plateNext u) = D.plateNext (M u))
    (hflip : ∀ u, M (D'.plateFlip u) = D.plateFlip (M u))
    (hglue : ∀ u, M (D'.plateGlue u) = D.plateGlue (M u))
    (hkind : ∀ u, D.plateKind (M u) = D'.plateKind u)
    (hmark : ∀ u, D.plateMark (M u) = D'.plateMark u) :
    ∃ e : Fin (X.plated D').size ≃ Fin (U.plated D).size, IsRelabelling e ∧
      ∀ u, e (D'.dartNumber u) = D.dartNumber (M u) := by
  let e : Fin (X.plated D').size ≃ Fin (U.plated D).size :=
    D'.dartNumber.symm.trans ((Equiv.ofBijective M hM).trans D.dartNumber)
  have he : ∀ u, e (D'.dartNumber u) = D.dartNumber (M u) := fun u => by simp [e]
  refine ⟨e, ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩, he⟩
  all_goals obtain ⟨u, rfl⟩ := D'.dartNumber.surjective z
  · rw [he, PlateData.plated_rot_apply, PlateData.plated_rot_apply, he, hnext, hflip]
  · rw [he, PlateData.plated_flip_apply, PlateData.plated_flip_apply, he, hflip]
  · rw [he, PlateData.plated_glue_apply, PlateData.plated_glue_apply, he, hglue]
  · rw [he, PlateData.plated_kind_apply, PlateData.plated_kind_apply, hkind]
  · rw [he, PlateData.plated_mark_apply, PlateData.plated_mark_apply, hmark]

open scoped Classical in
/-- The side of a plate read in the part. -/
private noncomputable def pullSide (_h : IsPartMap f) (D : U.PlateData) (i : Fin D.sides) :
    Option (Fin X.size) :=
  (D.side i).bind fun d => if hd : ∃ x, f x = d then some hd.choose else none

/-- A side read in the part is the one that goes to it. -/
private theorem pullSide_eq_some {D : U.PlateData} {i : Fin D.sides} {x : Fin X.size} :
    h.pullSide D i = some x ↔ D.side i = some (f x) := by
  classical
  constructor
  · intro e
    obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e with hx
    cases e
    rw [hx.choose_spec, hd]
  · intro e
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    simp [pullSide, e, hx, h.injective (hx.choose_spec)]

variable {D : U.PlateData} (hkept : ∀ d ∈ D.kept, d ∈ Set.range f)
include hkept

/-- Each side of a plate inside the image is read in the part. -/
private theorem exists_pullSide {i : Fin D.sides} {d : Fin U.size} (e : D.side i = some d) :
    ∃ x, f x = d ∧ h.pullSide D i = some x := by
  obtain ⟨x, rfl⟩ := hkept d (D.side_mem i d e)
  exact ⟨x, rfl, h.pullSide_eq_some.2 e⟩

/-- A side is none in the part only when it is none. -/
private theorem pullSide_eq_none {i : Fin D.sides} :
    h.pullSide D i = none ↔ D.side i = none := by
  classical
  refine ⟨fun e => ?_, fun e => by simp [pullSide, e]⟩
  cases hd : D.side i with
  | none => rfl
  | some d =>
    obtain ⟨x, -, hx⟩ := h.exists_pullSide hkept hd
    simp [e] at hx

/-- Whether a side is one is read alike in the part. -/
private theorem isSome_pullSide (i : Fin D.sides) :
    (h.pullSide D i).isSome = (D.side i).isSome ∧ (h.pullSide D i).isNone = (D.side i).isNone := by
  cases hd : D.side i with
  | none => rw [(h.pullSide_eq_none hkept).2 hd]; exact ⟨rfl, rfl⟩
  | some d =>
    obtain ⟨x, -, hx⟩ := h.exists_pullSide hkept hd
    rw [hx]
    exact ⟨rfl, rfl⟩

/-- The plates of the part. -/
private noncomputable abbrev pullPlates : X.PlateData :=
  { kept := Finset.univ.filter fun x => f x ∈ D.kept
    sides := D.sides
    succ := D.succ
    side := h.pullSide D
    line := D.line
    rot_mem := fun x hx => by simpa [← h.rot] using D.rot_mem _ (Finset.mem_filter.1 hx).2
    flip_mem := fun x hx => by simpa [← h.flip] using D.flip_mem _ (Finset.mem_filter.1 hx).2
    rim := fun i x hx => h.injective (by
      rw [← h.next, ← h.next, ← h.next, ← h.next]
      exact D.rim i _ (h.pullSide_eq_some.1 hx))
    corner_injective := fun x y d e hd he hde =>
      D.corner_injective x y _ _ (h.pullSide_eq_some.1 hd) (h.pullSide_eq_some.1 he) (by
        rw [h.next_iterate, h.next_iterate, hde])
    side_mem := fun i x hx => by simpa using D.side_mem i _ (h.pullSide_eq_some.1 hx)
    side_glued := fun i x hx => (h.kind x).symm.trans (D.side_glued i _ (h.pullSide_eq_some.1 hx))
    glue_mem := fun x hx hc => by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h.glue x ▸ D.glue_mem _
        (Finset.mem_filter.1 hx).2 fun i d j hd e => ?_⟩
      obtain ⟨y, rfl, hy⟩ := h.exists_pullSide hkept hd
      rw [h.next_iterate] at e
      exact hc i y j hy (h.injective e)
    glue_side_not_mem := fun i x j hx hm => by
      refine D.glue_side_not_mem i _ j (h.pullSide_eq_some.1 hx) ?_
      rw [h.next_iterate, h.glue]
      exact (Finset.mem_filter.1 hm).2
    mark_side := fun i x j hx => by
      rw [← h.mark, ← h.next_iterate]
      exact D.mark_side i _ j (h.pullSide_eq_some.1 hx)
    line_spec := fun i hi => ⟨(h.pullSide_eq_none hkept).2 (D.line_spec i hi).1,
      (h.pullSide_eq_none hkept).2 (D.line_spec i hi).2⟩ }

omit hkept in
open scoped Classical in
/-- **Plate data inside the image of a part map come from plate data of the part**, and the two
plated complexes are one up to the numbering of the darts. -/
theorem exists_pullback (D : U.PlateData) (hkept : ∀ d ∈ D.kept, d ∈ Set.range f) :
    ∃ (D' : X.PlateData) (e : Fin (X.plated D').size ≃ Fin (U.plated D).size),
      IsRelabelling e ∧ (∀ x, x ∈ D'.kept ↔ f x ∈ D.kept) ∧
      (∀ x (hx : x ∈ D'.kept) (hfx : f x ∈ D.kept),
        e (D'.dartNumber (.old ⟨x, hx⟩)) = D.dartNumber (.old ⟨f x, hfx⟩)) ∧
      (List.ofFn fun i => (D'.side i, (D'.succ i : ℕ), D'.line i)).map
          (fun row => (row.1.map f, row.2)) =
        List.ofFn fun i => (D.side i, (D.succ i : ℕ), D.line i) := by
  let side := h.pullSide D
  have hside : ∀ {i x}, side i = some x ↔ D.side i = some (f x) := h.pullSide_eq_some
  have hback := fun {i d} e => h.exists_pullSide hkept (i := i) (d := d) e
  have hnone : ∀ {i}, side i = none ↔ D.side i = none := h.pullSide_eq_none hkept
  let D' : X.PlateData := h.pullPlates hkept
  have hmem : ∀ x, x ∈ D'.kept ↔ f x ∈ D.kept := fun x => by
    show x ∈ Finset.univ.filter (fun x => f x ∈ D.kept) ↔ _
    simp
  have hcorner : ∀ {p x}, D'.IsCorner p x ↔ D.IsCorner p (f x) := fun {p x} => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f y, hside.1 hy, h.next_iterate _ y⟩
    · rintro ⟨d, hd, e⟩
      obtain ⟨y, rfl, hy⟩ := hback hd
      exact ⟨y, hy, h.injective ((h.next_iterate _ y).symm.trans e)⟩
  let M : D'.PlateDart → D.PlateDart
    | .old x => .old ⟨f x.1, (hmem x.1).1 x.2⟩
    | .side p => .side p
    | .cover i b => .cover i b
  have hM : Function.Bijective M := by
    refine ⟨fun u v e => ?_, fun v => ?_⟩
    · rcases u with ⟨x, hx⟩ | p | ⟨i, b⟩ <;> rcases v with ⟨y, hy⟩ | q | ⟨k, c⟩ <;>
        simp only [M, reduceCtorEq, PlateData.PlateDart.old.injEq, Subtype.mk.injEq,
          PlateData.PlateDart.side.injEq, PlateData.PlateDart.cover.injEq] at e ⊢
      · exact h.injective e
      all_goals exact e
    · rcases v with ⟨d, hd⟩ | p | ⟨i, b⟩
      · obtain ⟨x, rfl⟩ := hkept d hd
        exact ⟨.old ⟨x, (hmem x).2 hd⟩, rfl⟩
      · exact ⟨.side p, rfl⟩
      · exact ⟨.cover i b, rfl⟩
  have hnext : ∀ u, M (D'.plateNext u) = D.plateNext (M u) := fun u => by
    rcases u with x | ⟨i, j⟩ | ⟨i, _ | _⟩
    · simp only [M, PlateData.plateNext, h.next]
    all_goals rfl
  have hflip : ∀ u, M (D'.plateFlip u) = D.plateFlip (M u) := fun u => by
    rcases u with x | ⟨i, j⟩ | ⟨i, _ | _⟩
    · simp only [M, PlateData.plateFlip, h.flip]
    · fin_cases j <;> rfl
    all_goals rfl
  have hglue : ∀ u, M (D'.plateGlue u) = D.plateGlue (M u) := fun u => by
    rcases u with ⟨x, hx⟩ | p | ⟨i, b⟩
    · by_cases hc : ∃ p, D'.IsCorner p x
      · obtain ⟨p, hp⟩ := hc
        rw [D'.plateGlue_corner hp]
        exact (D.plateGlue_corner (hcorner.1 hp)).symm
      · rw [D'.plateGlue_old hx hc]
        refine Eq.trans ?_ (D.plateGlue_old ((hmem x).1 hx)
          fun ⟨p, hp⟩ => hc ⟨p, hcorner.2 hp⟩).symm
        simp only [M, h.glue]
    · rcases D'.exists_isCorner_or_none p with ⟨c, hp⟩ | hn
      · rw [D'.plateGlue_side hp]
        exact (D.plateGlue_side (hcorner.1 hp)).symm
      · rw [D'.plateGlue_side_none hn]
        exact (D.plateGlue_side_none (hnone.1 hn)).symm
    · rfl
  have hsome : ∀ i, (D'.side i).isSome = (D.side i).isSome ∧
      (D'.side i).isNone = (D.side i).isNone := h.isSome_pullSide hkept
  have hkind : ∀ u, D.plateKind (M u) = D'.plateKind u := fun u => by
    rcases u with x | p | ⟨i, b⟩
    · exact h.kind x.1
    · simp only [M, PlateData.plateKind, (hsome p.1).1]
    · rfl
  have hmark : ∀ u, D.plateMark (M u) = D'.plateMark u := fun u => by
    rcases u with x | ⟨i, j⟩ | ⟨i, b⟩
    · exact h.mark x.1
    · simp only [M, PlateData.plateMark, (hsome i).2]
      fin_cases j <;> rfl
    · simp only [M, PlateData.plateMark, (hsome i).2]
  obtain ⟨e, hrel, he⟩ := exists_isRelabelling_plated M hM hnext hflip hglue hkind hmark
  refine ⟨D', e, hrel, hmem, fun x hx hfx => he _, ?_⟩
  · rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    show (Option.map f (h.pullSide D i), _) = _
    cases hd : D.side i with
    | none => rw [(h.pullSide_eq_none hkept).2 hd]; rfl
    | some d =>
      obtain ⟨x, rfl, hx⟩ := hback hd
      rw [hx]
      rfl

end PatternedComplex.IsPartMap

end NormalSurfaces.Knottedness
