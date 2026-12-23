/-
Plates in place of parts of a complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Plates

When a complex is purged, a part of it that meets the rest in chains of four-sided regions is
replaced by plates. A plate is a prism whose two ends are lakes. Some of its sides are glued to the
regions of the chains, the others are lakes; the edges at an end of such a side are marked, and
the edge between two of them may be. The sides are numbered, a permutation says which side follows
which, and each of its cycles gives one plate.

## Main definitions

* `PatternedComplex.PlateData`: the kept darts and the chains of regions that receive plates.
* `PatternedComplex.plated`: the complex with the plates.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- A part of a complex to be kept and glued to plates along four-sided regions. -/
structure PlateData where
  /-- The kept darts. -/
  kept : Finset (Fin C.size)
  /-- The number of sides of all plates. -/
  sides : ℕ
  /-- The next side round its plate. -/
  succ : Perm (Fin sides)
  /-- A dart of the region to which a side is glued, on the edge at an end of the plate; `none`
  for a side that is a lake. -/
  side : Fin sides → Option (Fin C.size)
  /-- Whether the edge between a side and the next one is marked. -/
  line : Fin sides → Bool
  /-- The kept darts are closed under the rotation. -/
  rot_mem : ∀ d ∈ kept, C.rot d ∈ kept
  /-- The kept darts are closed under the flip. -/
  flip_mem : ∀ d ∈ kept, C.flip d ∈ kept
  /-- The regions that receive plates have four sides. -/
  rim : ∀ i d, side i = some d → C.next (C.next (C.next (C.next d))) = d
  /-- No dart of these regions is met twice. -/
  corner_injective : ∀ (x y : Fin sides × Fin 4) d e, side x.1 = some d → side y.1 = some e →
    C.next^[x.2] d = C.next^[y.2] e → x = y
  /-- These regions are kept. -/
  side_mem : ∀ i d, side i = some d → d ∈ kept
  /-- These regions are glued. -/
  side_glued : ∀ i d, side i = some d → C.kind d = .glued
  /-- Elsewhere the kept darts are closed under the gluing. -/
  glue_mem : ∀ d ∈ kept, (∀ i e (j : Fin 4), side i = some e → C.next^[j] e ≠ d) →
    C.glue d ∈ kept
  /-- These regions are glued to darts that are not kept. -/
  glue_side_not_mem : ∀ i d (j : Fin 4), side i = some d → C.glue (C.next^[j] d) ∉ kept
  /-- These regions have no marks. -/
  mark_side : ∀ i d (j : Fin 4), side i = some d → C.mark (C.next^[j] d) = false
  /-- Only edges between two lakes are marked. -/
  line_spec : ∀ i, line i = true → side i = none ∧ side (succ i) = none

namespace PlateData

variable {C} (D : C.PlateData)

/-- The dart `c` is the one with number `x.2` of the region to which the side `x.1` is glued. -/
def IsCorner (x : Fin D.sides × Fin 4) (c : Fin C.size) : Prop :=
  ∃ d, D.side x.1 = some d ∧ C.next^[x.2] d = c

/-- The darts of the plated complex. -/
inductive PlateDart
  /-- A kept dart. -/
  | old (d : D.kept)
  /-- The dart of a side of a plate. -/
  | side (x : Fin D.sides × Fin 4)
  /-- The dart of an end of a plate at a side; `true` is the end after next. -/
  | cover (i : Fin D.sides) (far : Bool)
  deriving DecidableEq

/-- The darts of the plated complex as a sum. -/
def plateDartEquiv : D.PlateDart ≃ D.kept ⊕ ((Fin D.sides × Fin 4) ⊕ (Fin D.sides × Bool)) where
  toFun
    | .old d => .inl d
    | .side x => .inr (.inl x)
    | .cover i b => .inr (.inr (i, b))
  invFun
    | .inl d => .old d
    | .inr (.inl x) => .side x
    | .inr (.inr (i, b)) => .cover i b
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- The plated complex has finitely many darts. -/
instance instFintypePlateDart : Fintype D.PlateDart :=
  Fintype.ofEquiv _ D.plateDartEquiv.symm

/-- The next dart along a rim of a kept region is kept. -/
theorem next_mem {d : Fin C.size} (h : d ∈ D.kept) : C.next d ∈ D.kept :=
  D.rot_mem _ (D.flip_mem _ h)

variable {D}

/-- A corner has one number. -/
theorem IsCorner.unique {x y : Fin D.sides × Fin 4} {c : Fin C.size} (hx : D.IsCorner x c)
    (hy : D.IsCorner y c) : x = y := by
  obtain ⟨d, hd, rfl⟩ := hx
  obtain ⟨e, he, h⟩ := hy
  exact D.corner_injective x y d e hd he h.symm

/-- All darts of the regions at sides are kept. -/
theorem IsCorner.mem {x : Fin D.sides × Fin 4} {c : Fin C.size} (h : D.IsCorner x c) :
    c ∈ D.kept := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨i, j⟩ := x
  have h := D.side_mem i d hd
  fin_cases j
  · exact h
  · exact D.next_mem h
  · exact D.next_mem (D.next_mem h)
  · exact D.next_mem (D.next_mem (D.next_mem h))

/-- The regions at sides are glued. -/
theorem IsCorner.kind_eq {x : Fin D.sides × Fin 4} {c : Fin C.size} (h : D.IsCorner x c) :
    C.kind c = .glued := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨i, j⟩ := x
  have h := D.side_glued i d hd
  fin_cases j <;> simp [C.kind_next, h]

/-- The regions at sides have no marks. -/
theorem IsCorner.mark_eq {x : Fin D.sides × Fin 4} {c : Fin C.size} (h : D.IsCorner x c) :
    C.mark c = false := by
  obtain ⟨d, hd, rfl⟩ := h
  exact D.mark_side _ d _ hd

/-- The darts of a region at a side in their order along the rim. -/
theorem IsCorner.next {i : Fin D.sides} {j : Fin 4} {c : Fin C.size} (h : D.IsCorner (i, j) c) :
    D.IsCorner (i, j + 1) (C.next c) := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨d, hd, ?_⟩
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact (D.rim i d hd).symm

/-- A dart whose successor is in a region at a side is there too. -/
theorem exists_isCorner_of_next {c : Fin C.size} (h : ∃ x, D.IsCorner x (C.next c)) :
    ∃ x, D.IsCorner x c := by
  obtain ⟨⟨i, j⟩, hx⟩ := h
  obtain ⟨d, hd, hc⟩ := id hx
  have h₁ : D.IsCorner (i, j - 1) (C.next^[(j - 1 : Fin 4)] d) := ⟨d, hd, rfl⟩
  have h₂ := h₁.next
  rw [sub_add_cancel] at h₂
  obtain ⟨e, he, hec⟩ := h₂
  cases hd.symm.trans he
  exact ⟨_, C.next.injective (hec.symm.trans hc) ▸ h₁⟩

variable (D)

/-- The kinds in the plated complex. -/
def plateKind : D.PlateDart → RegionKind
  | .old d => C.kind d
  | .side x => if (D.side x.1).isSome then .glued else .lake
  | .cover _ _ => .lake

/-- The marks in the plated complex: the ends of lake sides, and the given lines. -/
def plateMark : D.PlateDart → Bool
  | .old d => C.mark d
  | .side (i, j) =>
    (![(D.side i).isNone, D.line i, (D.side i).isNone, D.line (D.succ.symm i)] : Fin 4 → Bool) j
  | .cover i _ => (D.side i).isNone

/-- The next dart along a rim of the plated complex: the sides of plates run against the regions
that they meet, and the two ends run in opposite senses. -/
def plateNext : D.PlateDart → D.PlateDart
  | .old d => .old ⟨C.next d, D.next_mem d.2⟩
  | .side (i, j) => .side (i, j - 1)
  | .cover i false => .cover (D.succ i) false
  | .cover i true => .cover (D.succ.symm i) true

/-- The same edge of a cell of the plated complex from the other end. -/
def plateFlip : D.PlateDart → D.PlateDart
  | .old d => .old ⟨C.flip d, D.flip_mem _ d.2⟩
  | .side (i, j) =>
    (![.cover i false, .side (D.succ i, 3), .cover i true, .side (D.succ.symm i, 1)] :
      Fin 4 → D.PlateDart) j
  | .cover i false => .side (i, 0)
  | .cover i true => .side (i, 2)

open Classical in
/-- The gluing of the plated complex. -/
noncomputable def plateGlue : D.PlateDart → D.PlateDart
  | .old d => if h : ∃ x, D.IsCorner x d then .side h.choose
      else .old ⟨C.glue d, D.glue_mem _ d.2 fun i e j he hc => h ⟨(i, j), e, he, hc⟩⟩
  | .side x => if h : ∃ c, D.IsCorner x c then .old ⟨h.choose, h.choose_spec.mem⟩ else .side x
  | .cover i b => .cover i b

/-- A dart of a region at a side is glued to its plate. -/
theorem plateGlue_corner {x : Fin D.sides × Fin 4} {c : Fin C.size} (hx : D.IsCorner x c) :
    D.plateGlue (.old ⟨c, hx.mem⟩) = .side x := by
  have h : ∃ y, D.IsCorner y c := ⟨x, hx⟩
  rw [plateGlue, dif_pos h, h.choose_spec.unique hx]

/-- A side is glued to the dart of its region. -/
theorem plateGlue_side {x : Fin D.sides × Fin 4} {c : Fin C.size} (hx : D.IsCorner x c) :
    D.plateGlue (.side x) = .old ⟨c, hx.mem⟩ := by
  have h : ∃ c, D.IsCorner x c := ⟨c, hx⟩
  rw [plateGlue, dif_pos h]
  obtain ⟨d, hd, hdc⟩ := h.choose_spec
  obtain ⟨e, he, hec⟩ := hx
  cases hd.symm.trans he
  exact congrArg PlateDart.old (Subtype.ext (hdc.symm.trans hec))

/-- A side that is a lake is fixed. -/
theorem plateGlue_side_none {x : Fin D.sides × Fin 4} (h : D.side x.1 = none) :
    D.plateGlue (.side x) = .side x := by
  rw [plateGlue, dif_neg]
  rintro ⟨c, d, hd, -⟩
  simp [h] at hd

/-- Elsewhere the gluing is the old one. -/
theorem plateGlue_old {d : Fin C.size} (hd : d ∈ D.kept) (h : ¬ ∃ x, D.IsCorner x d) :
    D.plateGlue (.old ⟨d, hd⟩) =
      .old ⟨C.glue d, D.glue_mem _ hd fun i e j he hc => h ⟨(i, j), e, he, hc⟩⟩ := by
  rw [plateGlue, dif_neg h]

/-- The partner of a dart off the regions at sides is off them. -/
theorem not_exists_isCorner_glue {d : Fin C.size} (hd : d ∈ D.kept) :
    ¬ ∃ x, D.IsCorner x (C.glue d) := by
  rintro ⟨x, e, he, hx⟩
  refine D.glue_side_not_mem x.1 e x.2 he ?_
  rw [hx, C.glue_glue]
  exact hd

/-- A side is glued or a lake. -/
theorem exists_isCorner_or_none (x : Fin D.sides × Fin 4) :
    (∃ c, D.IsCorner x c) ∨ D.side x.1 = none := by
  rcases h : D.side x.1 with _ | d
  · exact .inr rfl
  · exact .inl ⟨_, d, h, rfl⟩

/-- The rotation has order three. -/
theorem plateNext_plateFlip_iterate (u : D.PlateDart) :
    D.plateNext (D.plateFlip (D.plateNext (D.plateFlip (D.plateNext (D.plateFlip u))))) = u := by
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · simp [plateNext, plateFlip, C.flip_flip, C.rot_rot_rot]
  · fin_cases j <;> simp [plateNext, plateFlip]; rfl
  · simp [plateNext, plateFlip]
  · simp [plateNext, plateFlip]

/-- Flipping twice does nothing. -/
theorem plateFlip_plateFlip (u : D.PlateDart) : D.plateFlip (D.plateFlip u) = u := by
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · simp [plateFlip, C.flip_flip]
  · fin_cases j <;> simp [plateFlip]
  · simp [plateFlip]
  · simp [plateFlip]

/-- Gluing twice does nothing. -/
theorem plateGlue_plateGlue (u : D.PlateDart) : D.plateGlue (D.plateGlue u) = u := by
  rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
  · by_cases h : ∃ x, D.IsCorner x d
    · obtain ⟨x, hx⟩ := h
      rw [D.plateGlue_corner hx, D.plateGlue_side hx]
    · rw [D.plateGlue_old hd h, D.plateGlue_old _ (D.not_exists_isCorner_glue hd)]
      simp [C.glue_glue]
  · rcases D.exists_isCorner_or_none x with ⟨c, hc⟩ | hn
    · rw [D.plateGlue_side hc, D.plateGlue_corner hc]
    · rw [D.plateGlue_side_none hn, D.plateGlue_side_none hn]
  · rfl

/-- No dart is alone at its tail. -/
theorem plateNext_plateFlip_ne (u : D.PlateDart) : D.plateNext (D.plateFlip u) ≠ u := by
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · simp [plateNext, plateFlip, C.flip_flip, C.rot_ne, Subtype.ext_iff]
  · fin_cases j <;> simp [plateNext, plateFlip]
  · simp [plateNext, plateFlip]
  · simp [plateNext, plateFlip]

/-- An edge has two ends. -/
theorem plateFlip_ne (u : D.PlateDart) : D.plateFlip u ≠ u := by
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · simp [plateFlip, C.flip_ne, Subtype.ext_iff]
  · fin_cases j <;> simp [plateFlip]
  · simp [plateFlip]
  · simp [plateFlip]

/-- A side at a corner is glued. -/
theorem plateKind_side {x : Fin D.sides × Fin 4} {c : Fin C.size} (h : D.IsCorner x c) :
    D.plateKind (.side x) = .glued := by
  obtain ⟨d, hd, -⟩ := h
  simp [plateKind, hd]

/-- Exactly the darts of glued regions are moved. -/
theorem plateGlue_ne_iff (u : D.PlateDart) : D.plateGlue u ≠ u ↔ D.plateKind u = .glued := by
  rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
  · by_cases h : ∃ x, D.IsCorner x d
    · obtain ⟨x, hx⟩ := h
      rw [D.plateGlue_corner hx]
      simp [plateKind, hx.kind_eq]
    · rw [D.plateGlue_old hd h]
      simpa [plateKind, Subtype.ext_iff] using C.glue_ne_iff d
  · rcases D.exists_isCorner_or_none x with ⟨c, hc⟩ | hn
    · rw [D.plateGlue_side hc, D.plateKind_side hc]
      simp
    · rw [D.plateGlue_side_none hn]
      simp [plateKind, hn]
  · simp [plateGlue, plateKind]

/-- The gluing keeps the kinds. -/
theorem plateKind_plateGlue (u : D.PlateDart) : D.plateKind (D.plateGlue u) = D.plateKind u := by
  rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
  · by_cases h : ∃ x, D.IsCorner x d
    · obtain ⟨x, hx⟩ := h
      rw [D.plateGlue_corner hx, D.plateKind_side hx]
      exact hx.kind_eq.symm
    · rw [D.plateGlue_old hd h]
      exact C.kind_glue d
  · rcases D.exists_isCorner_or_none x with ⟨c, hc⟩ | hn
    · rw [D.plateGlue_side hc, D.plateKind_side hc]
      exact hc.kind_eq
    · rw [D.plateGlue_side_none hn]
  · rfl

/-- The gluing reverses the rims. -/
theorem plateNext_plateGlue_plateNext (u : D.PlateDart) (hu : D.plateKind u = .glued) :
    D.plateNext (D.plateGlue (D.plateNext u)) = D.plateGlue u := by
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
  · by_cases h : ∃ x, D.IsCorner x d
    · obtain ⟨⟨i, j⟩, hx⟩ := h
      rw [D.plateGlue_corner hx]
      simp only [plateNext, D.plateGlue_corner hx.next, add_sub_cancel_right]
    · have h' : ¬ ∃ x, D.IsCorner x (C.next d) := fun e => h (exists_isCorner_of_next e)
      rw [D.plateGlue_old hd h, plateNext, D.plateGlue_old _ h', plateNext]
      exact congrArg PlateDart.old (Subtype.ext (C.next_glue_next d hu))
  · rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc⟩ | hn
    · obtain ⟨d, hd, hdc⟩ := id hc
      have h₁ : D.IsCorner (i, j - 1) (C.next^[(j - 1 : Fin 4)] d) := ⟨d, hd, rfl⟩
      have h₂ := h₁.next
      rw [sub_add_cancel] at h₂
      simp only [plateNext, D.plateGlue_side hc, D.plateGlue_side h₁]
      obtain ⟨e, he, hec⟩ := h₂
      cases hd.symm.trans he
      exact congrArg PlateDart.old (Subtype.ext (hec.symm.trans hdc))
    · simp only at hn
      simp [plateKind, hn] at hu
  · cases hu

/-- Marks belong to edges. -/
theorem plateMark_plateFlip (u : D.PlateDart) : D.plateMark (D.plateFlip u) = D.plateMark u := by
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · exact C.mark_flip _
  · fin_cases j <;> simp [plateFlip, plateMark]
  · rfl
  · rfl

/-- Marks belong to edges of the complex. -/
theorem plateMark_plateGlue (u : D.PlateDart) : D.plateMark (D.plateGlue u) = D.plateMark u := by
  have key : ∀ {x : Fin D.sides × Fin 4} {c : Fin C.size}, D.IsCorner x c →
      D.plateMark (.side x) = false := by
    rintro ⟨i, j⟩ c ⟨d, hd, -⟩
    simp only at hd
    have h₁ : D.line i = false := by
      by_contra h
      simp [(D.line_spec i (by simpa using h)).1] at hd
    have h₃ : D.line (D.succ.symm i) = false := by
      by_contra h
      have := (D.line_spec _ (by simpa using h)).2
      simp [hd] at this
    fin_cases j <;> simp [plateMark, hd, h₁, h₃]
  rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
  · by_cases h : ∃ x, D.IsCorner x d
    · obtain ⟨x, hx⟩ := h
      rw [D.plateGlue_corner hx, key hx]
      exact hx.mark_eq.symm
    · rw [D.plateGlue_old hd h]
      exact C.mark_glue d
  · rcases D.exists_isCorner_or_none x with ⟨c, hc⟩ | hn
    · rw [D.plateGlue_side hc, key hc]
      exact hc.mark_eq
    · rw [D.plateGlue_side_none hn]
  · rfl

/-- The rims of kept regions and of plates are apart. -/
theorem plateNext_iterate_old (d : D.kept) (n : ℕ) :
    ∃ h, D.plateNext^[n] (.old d) = .old ⟨C.next^[n] d, h⟩ := by
  induction n with
  | zero => exact ⟨d.2, rfl⟩
  | succ n ih =>
    obtain ⟨h, e⟩ := ih
    simp only [Function.iterate_succ_apply', e]
    exact ⟨D.next_mem h, rfl⟩

/-- The rim of a side of a plate stays on that side. -/
theorem plateNext_iterate_side (x : Fin D.sides × Fin 4) (n : ℕ) :
    ∃ y, D.plateNext^[n] (.side x) = .side y := by
  induction n with
  | zero => exact ⟨x, rfl⟩
  | succ n ih =>
    obtain ⟨y, e⟩ := ih
    exact ⟨_, by rw [Function.iterate_succ_apply', e]; rfl⟩

/-- No region of the plated complex is glued to itself. -/
theorem plateNext_iterate_ne_plateGlue (u : D.PlateDart) (hu : D.plateKind u = .glued) (n : ℕ) :
    D.plateNext^[n] u ≠ D.plateGlue u := by
  rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
  · obtain ⟨hm, e⟩ := D.plateNext_iterate_old ⟨d, hd⟩ n
    rw [e]
    by_cases h : ∃ x, D.IsCorner x d
    · obtain ⟨x, hx⟩ := h
      rw [D.plateGlue_corner hx]
      simp
    · rw [D.plateGlue_old hd h]
      intro he
      injection he with he
      refine C.glue_not_sameCycle d hu ⟨n, ?_⟩
      rw [zpow_natCast, Perm.coe_pow]
      exact congrArg Subtype.val he
  · obtain ⟨y, e⟩ := D.plateNext_iterate_side x n
    rcases D.exists_isCorner_or_none x with ⟨c, hc⟩ | hn
    · rw [e, D.plateGlue_side hc]
      simp
    · simp [plateKind, hn] at hu
  · cases hu

/-- The rotation of the plated complex. -/
def plateRotPerm : Perm D.PlateDart where
  toFun u := D.plateNext (D.plateFlip u)
  invFun u := D.plateNext (D.plateFlip (D.plateNext (D.plateFlip u)))
  left_inv := D.plateNext_plateFlip_iterate
  right_inv := D.plateNext_plateFlip_iterate

/-- The flip of the plated complex. -/
def plateFlipPerm : Perm D.PlateDart where
  toFun := D.plateFlip
  invFun := D.plateFlip
  left_inv := D.plateFlip_plateFlip
  right_inv := D.plateFlip_plateFlip

/-- The gluing of the plated complex. -/
noncomputable def plateGluePerm : Perm D.PlateDart where
  toFun := D.plateGlue
  invFun := D.plateGlue
  left_inv := D.plateGlue_plateGlue
  right_inv := D.plateGlue_plateGlue

end PlateData

variable {C}

/-- The kept part of a complex with the plates. -/
noncomputable def plated (D : C.PlateData) : PatternedComplex where
  size := Fintype.card D.PlateDart
  rot := (Fintype.equivFin D.PlateDart).permCongr D.plateRotPerm
  flip := (Fintype.equivFin D.PlateDart).permCongr D.plateFlipPerm
  kind d := D.plateKind ((Fintype.equivFin D.PlateDart).symm d)
  glue := (Fintype.equivFin D.PlateDart).permCongr D.plateGluePerm
  mark d := D.plateMark ((Fintype.equivFin D.PlateDart).symm d)
  rot_rot_rot d := by simp [PlateData.plateRotPerm, D.plateNext_plateFlip_iterate]
  rot_ne d h := D.plateNext_plateFlip_ne ((Fintype.equivFin D.PlateDart).symm d)
    (by simpa [PlateData.plateRotPerm, Equiv.eq_symm_apply] using h)
  flip_flip d := by simp [PlateData.plateFlipPerm, D.plateFlip_plateFlip]
  flip_ne d h := D.plateFlip_ne ((Fintype.equivFin D.PlateDart).symm d)
    (by simpa [PlateData.plateFlipPerm, Equiv.eq_symm_apply] using h)
  kind_next d := by
    simp only [PlateData.plateRotPerm, PlateData.plateFlipPerm, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, D.plateFlip_plateFlip]
    rcases (Fintype.equivFin D.PlateDart).symm d with e | ⟨i, j⟩ | ⟨i, _ | _⟩
    · exact C.kind_next _
    · fin_cases j <;> rfl
    · rfl
    · rfl
  glue_glue d := by simp [PlateData.plateGluePerm, D.plateGlue_plateGlue]
  glue_ne_iff d := by
    rw [← D.plateGlue_ne_iff ((Fintype.equivFin D.PlateDart).symm d)]
    simp [PlateData.plateGluePerm, Equiv.eq_symm_apply]
  kind_glue d := by simp [PlateData.plateGluePerm, D.plateKind_plateGlue]
  next_glue_next d h := by
    simp [PlateData.plateRotPerm, PlateData.plateFlipPerm, PlateData.plateGluePerm,
      D.plateFlip_plateFlip, D.plateNext_plateGlue_plateNext _ h]
  glue_not_sameCycle d h hs := by
    obtain ⟨u, rfl⟩ := (Fintype.equivFin D.PlateDart).surjective d
    replace h : D.plateKind u = .glued := by simpa using h
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    have key : ∀ m, (((Fintype.equivFin D.PlateDart).permCongr D.plateRotPerm *
        (Fintype.equivFin D.PlateDart).permCongr D.plateFlipPerm) ^ m)
          (Fintype.equivFin D.PlateDart u) =
        Fintype.equivFin D.PlateDart (D.plateNext^[m] u) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
        simp [PlateData.plateRotPerm, PlateData.plateFlipPerm, D.plateFlip_plateFlip]
    exact D.plateNext_iterate_ne_plateGlue u h n
      (by simpa [PlateData.plateGluePerm] using (key n).symm.trans hn)
  mark_flip d := by simp [PlateData.plateFlipPerm, D.plateMark_plateFlip]
  mark_glue d := by simp [PlateData.plateGluePerm, D.plateMark_plateGlue]
  kind_ne_cap_of_mark d h := by
    rcases he : (Fintype.equivFin D.PlateDart).symm d with e | x | ⟨i, b⟩ <;>
      simp only [he, PlateData.plateMark, PlateData.plateKind] at h ⊢
    · exact C.kind_ne_cap_of_mark _ h
    · split_ifs <;> simp
    · simp

end NormalSurfaces.Knottedness.PatternedComplex
