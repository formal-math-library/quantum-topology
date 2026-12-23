/-
Cells carried to another complex with some glued regions turned into lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.StagePotential

/-!
# Cells carried to another complex

A cell is carried to a cell of another complex when its darts go one to one, respecting rotation
and flip, with their kinds kept or glued ones turned into lakes, as plating, ungluing and leaving
out parts do.  Prisms stay prisms, the weight does not rise, and neither does the rank when the
glued darts meet the core in the new complex only where they did before.

## Main definitions

* `PatternedComplex.IsCellMap`.

## Main results

* `PatternedComplex.IsCellMap.isPrismCell`.
* `PatternedComplex.IsCellMap.complexity_le`, `PatternedComplex.IsCellMap.cellRank_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C C' : PatternedComplex}

/-- Two darts of one region are in one cell. -/
theorem next_mem_cellDarts {d x : Fin C.size} (hx : x ∈ cellDarts d) : C.next x ∈ cellDarts d :=
  mem_cellDarts.2 (Setoid.trans' _ (mem_cellDarts.1 hx)
    (cellSetoid_of_sameRegion (sameRegion_iterate_next 1 x)))

/-- A dart of the cell has its flip in it. -/
theorem flip_mem_cellDarts {d x : Fin C.size} (hx : x ∈ cellDarts d) : C.flip x ∈ cellDarts d :=
  mem_cellDarts.2 (Setoid.trans' _ (mem_cellDarts.1 hx) (circleSetoid_right C.rot C.flip x))

/-- A dart of the cell has its rotation in it. -/
theorem rot_mem_cellDarts {d x : Fin C.size} (hx : x ∈ cellDarts d) : C.rot x ∈ cellDarts d :=
  mem_cellDarts.2 (Setoid.trans' _ (mem_cellDarts.1 hx) (circleSetoid_left C.rot C.flip x))

/-- The map carries the cell of `d` to a cell, with glued darts glued or turned into lakes. -/
structure IsCellMap (g : Fin C.size → Fin C'.size) (d : Fin C.size) : Prop where
  /-- The darts of the cell stay different. -/
  injOn : Set.InjOn g ↑(cellDarts d)
  /-- The rotation is kept. -/
  rot : ∀ x ∈ cellDarts d, g (C.rot x) = C'.rot (g x)
  /-- The flip is kept. -/
  flip : ∀ x ∈ cellDarts d, g (C.flip x) = C'.flip (g x)
  /-- The kinds stay or glued darts become lakes. -/
  kind : ∀ x ∈ cellDarts d,
    C'.kind (g x) = C.kind x ∨ (C.kind x = .glued ∧ C'.kind (g x) = .lake)

namespace IsCellMap

variable {g : Fin C.size → Fin C'.size} {d : Fin C.size} (h : IsCellMap g d)
include h

/-- The rims are kept. -/
theorem next {x : Fin C.size} (hx : x ∈ cellDarts d) : g (C.next x) = C'.next (g x) := by
  rw [next_apply, next_apply, h.rot _ (flip_mem_cellDarts hx), h.flip x hx]

/-- The rims are kept over several edges. -/
theorem iterate_next {x : Fin C.size} (hx : x ∈ cellDarts d) (n : ℕ) :
    C.next^[n] x ∈ cellDarts d ∧ g (C.next^[n] x) = C'.next^[n] (g x) := by
  induction n with
  | zero => exact ⟨hx, rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', h.next ih.1, ih.2]
    exact ⟨next_mem_cellDarts ih.1, rfl⟩

/-- Regions go to regions. -/
theorem sameRegion_iff {x y : Fin C.size} (hx : x ∈ cellDarts d) (hy : y ∈ cellDarts d) :
    C'.SameRegion (g x) (g y) ↔ C.SameRegion x y := by
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := SameRegion.exists_iterate hs
    rw [← (h.iterate_next hx n).2] at hn
    exact (h.injOn (h.iterate_next hx n).1 hy hn) ▸ sameRegion_iterate_next n x
  · intro hs
    obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hs
    rw [(h.iterate_next hx n).2]
    exact sameRegion_iterate_next n (g x)

/-- The cell goes onto a cell. -/
theorem cellDarts_eq : cellDarts (g d) = (cellDarts d).image g := by
  have hd : d ∈ cellDarts d := mem_cellDarts.2 (Setoid.refl' _ d)
  refine Finset.Subset.antisymm (cellDarts_subset_of_closed (fun e he => ?_) (fun e he => ?_)
    (Finset.mem_image_of_mem g hd)) fun e he => ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    exact Finset.mem_image.2 ⟨_, rot_mem_cellDarts hx, h.rot x hx⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    exact Finset.mem_image.2 ⟨_, flip_mem_cellDarts hx, h.flip x hx⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    let S : Finset (Fin C.size) := {y | y ∈ cellDarts d ∧ g y ∈ cellDarts (g d)}
    have hsub : cellDarts d ⊆ S := cellDarts_subset_of_closed (fun y hy => ?_) (fun y hy => ?_)
      (Finset.mem_filter.2 ⟨Finset.mem_univ d, hd, mem_cellDarts.2 (Setoid.refl' _ _)⟩)
    · exact (Finset.mem_filter.1 (hsub hx)).2.2
    · obtain ⟨-, hy, hy'⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, rot_mem_cellDarts hy, ?_⟩
      rw [h.rot y hy, mem_cellDarts]
      exact Setoid.trans' _ (mem_cellDarts.1 hy') (circleSetoid_left _ _ _)
    · obtain ⟨-, hy, hy'⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, flip_mem_cellDarts hy, ?_⟩
      rw [h.flip y hy, mem_cellDarts]
      exact Setoid.trans' _ (mem_cellDarts.1 hy') (circleSetoid_right _ _ _)

/-- A dart that is glued afterwards was glued. -/
theorem kind_eq_glued {x : Fin C.size} (hx : x ∈ cellDarts d) (hk : C'.kind (g x) = .glued) :
    C.kind x = .glued :=
  (h.kind x hx).elim (fun e => e.symm.trans hk) And.left

/-- **Prisms stay prisms.** -/
theorem isPrismCell (hp : IsPrismCell d) : IsPrismCell (g d) := by
  obtain ⟨V, hV⟩ := hp
  have hsub : ∀ v ∈ V, v ∈ cellDarts d := fun v hv => by
    rw [← hV.darts]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  refine ⟨V.image g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.cellDarts_eq, ← hV.darts]
    simp only [productDarts, Finset.image_union, Finset.image_image]
    exact congrArg₂ (· ∪ ·) (congrArg (V.image g ∪ ·)
      (Finset.image_congr fun v hv => (h.rot v (hsub v hv)).symm))
      (Finset.image_congr fun v hv => by
        simp only [comp_apply]
        rw [h.rot _ (rot_mem_cellDarts (hsub v hv)), h.rot v (hsub v hv)])
  all_goals
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    have hc := hsub v hv
    have hn := next_mem_cellDarts hc
  · exact Finset.mem_image.2 ⟨_, hV.flip_mem v hv, h.flip v hc⟩
  · rw [← h.next hc, ← h.next hn, ← h.next (next_mem_cellDarts hn),
      ← h.next (next_mem_cellDarts (next_mem_cellDarts hn)), hV.rim v hv]
  · rw [← h.next hc, ← h.next hn]
    exact fun e => hV.next_next_ne v hv (h.injOn (next_mem_cellDarts hn) hc e)
  · exact Finset.mem_image.2 ⟨_, hV.next_next_mem v hv, by rw [h.next hn, h.next hc]⟩
  · rw [← h.next hc]
    intro hm
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 hm
    exact hV.next_not_mem v hv (h.injOn (hsub w hw) hn hwe ▸ hw)
  · rw [← h.next hc, ← h.flip _ hn]
    rcases h.kind _ (flip_mem_cellDarts hn) with hk | hk
    · exact hk.trans (hV.kind_end v hv)
    · exact hk.2

/-- The bridges after were bridges. -/
theorem bridgeDarts_subset :
    bridgeDarts (cellDarts (g d)) ⊆ (bridgeDarts (cellDarts d)).image g := fun e he => by
  obtain ⟨hm, h₁, h₂⟩ := Finset.mem_filter.1 he
  rw [h.cellDarts_eq] at hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
  rw [← h.flip x hx] at h₂
  exact Finset.mem_image_of_mem g (Finset.mem_filter.2
    ⟨hx, h.kind_eq_glued hx h₁, h.kind_eq_glued (flip_mem_cellDarts hx) h₂⟩)

/-- The darts of the new cell are as many. -/
theorem card_cellDarts : (cellDarts (g d)).card = (cellDarts d).card := by
  rw [h.cellDarts_eq, Finset.card_image_of_injOn h.injOn]

/-- **The weight does not rise.** -/
theorem weight_le : weight (cellDarts (g d)) ≤ weight (cellDarts d) :=
  Nat.add_le_add (le_of_eq h.card_cellDarts) (Nat.mul_le_mul le_rfl
    ((Finset.card_le_card h.bridgeDarts_subset).trans Finset.card_image_le))

/-- Without a change of kinds the lakes are as many. -/
theorem card_lakes (hk : ∀ x ∈ cellDarts d, C'.kind (g x) = C.kind x) :
    (lakes (cellDarts (g d))).card = (lakes (cellDarts d)).card := by
  have h₁ : lakes (cellDarts (g d)) =
      ({x ∈ cellDarts d | C.kind x = .lake} : Finset (Fin C.size)).image
        (regionKey ∘ g) := by
    rw [lakes, h.cellDarts_eq, Finset.filter_image, Finset.image_image]
    exact congrArg (Finset.image _) (Finset.filter_congr fun x hx => by rw [hk x hx])
  have h₂ : ({x ∈ cellDarts d | C.kind x = .lake} : Finset (Fin C.size)).image
      (regionKey ∘ g) = (lakes (cellDarts d)).image (regionKey ∘ g) := by
    ext k
    simp only [lakes, Finset.mem_image, Finset.mem_filter, comp_apply]
    constructor
    · rintro ⟨x, ⟨hx, hxk⟩, rfl⟩
      exact ⟨regionKey x, ⟨x, ⟨hx, hxk⟩, rfl⟩, regionKey_eq_iff.2
        ((h.sameRegion_iff (mem_cellDarts.2 (Setoid.trans' _ (mem_cellDarts.1 hx)
          (cellSetoid_of_sameRegion (sameRegion_regionKey x)))) hx).2
          (sameRegion_regionKey x).symm)⟩
    · rintro ⟨_, ⟨x, ⟨hx, hxk⟩, rfl⟩, rfl⟩
      have hr := sameRegion_regionKey x
      exact ⟨regionKey x, ⟨mem_cellDarts.2 (Setoid.trans' _ (mem_cellDarts.1 hx)
        (cellSetoid_of_sameRegion hr)), (C.kind_eq_of_sameRegion hr).trans hxk⟩, rfl⟩
  rw [h₁, h₂]
  refine Finset.card_image_of_injOn fun a ha b hb e => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
  have hm : ∀ z ∈ ({x ∈ cellDarts d | C.kind x = .lake} : Finset (Fin C.size)),
      regionKey z ∈ cellDarts d := fun z hz => mem_cellDarts.2 (Setoid.trans' _
    (mem_cellDarts.1 (Finset.mem_filter.1 hz).1)
    (cellSetoid_of_sameRegion (sameRegion_regionKey z)))
  exact regionKey_eq_iff.2 ((sameRegion_regionKey x).trans
    (((h.sameRegion_iff (hm x hx) (hm y hy)).1 (regionKey_eq_iff.1 e)).trans
      (sameRegion_regionKey y).symm))

/-- **The complexity does not rise.** -/
theorem complexity_le (hw : weight (cellDarts d) ≤ 120) :
    complexity (cellDarts (g d)) ≤ complexity (cellDarts d) := by
  have himg := h.cellDarts_eq
  have hcap : (capDarts (cellDarts (g d))).card = (capDarts (cellDarts d)).card := by
    rw [capDarts, himg, Finset.filter_image,
      Finset.card_image_of_injOn (h.injOn.mono (Finset.filter_subset _ _))]
    refine congrArg Finset.card (Finset.filter_congr fun x hx => ?_)
    rcases h.kind x hx with hk | ⟨hk, hk'⟩
    · rw [hk]
    · simp [hk, hk']
  have hinj : ∀ s ⊆ cellDarts d, (s.image g).card = s.card := fun s hs =>
    Finset.card_image_of_injOn (h.injOn.mono hs)
  have hb := Finset.card_le_card h.bridgeDarts_subset
  rw [hinj (bridgeDarts (cellDarts d)) (Finset.filter_subset _ _)] at hb
  obtain ⟨hK₁, hK₂, hK₃, hK₄, hK₅⟩ := card_le_weight (cellDarts d)
  obtain ⟨hK₁', hK₂', hK₃', hK₄', hK₅'⟩ := card_le_weight (cellDarts (g d))
  have hcard := h.card_cellDarts
  by_cases heq : (bridgeDarts (cellDarts (g d))).card = (bridgeDarts (cellDarts d)).card
  swap
  · simp only [complexity, censusCode, weight] at hw hK₁ hK₂ hK₁' hK₂' ⊢
    omega
  -- with the bridges kept no flip of a glued rim dart gains
  have hall := Finset.eq_of_subset_of_card_le h.bridgeDarts_subset
    (by rw [hinj (bridgeDarts (cellDarts d)) (Finset.filter_subset _ _), heq])
  have hbk : ∀ x ∈ cellDarts d, C.IsBridge x → C'.IsBridge (g x) := fun x hx hxb => by
    have hmem : g x ∈ bridgeDarts (cellDarts (g d)) := by
      rw [hall]
      exact Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hx, hxb⟩)
    exact (Finset.mem_filter.1 hmem).2
  have hrim : rimDarts (cellDarts (g d)) ⊆
      ({x ∈ rimDarts (cellDarts d) | C'.kind (g x) = .glued} : Finset (Fin C.size)).image g :=
    fun e he => by
      obtain ⟨hm, h₁, h₂⟩ := Finset.mem_filter.1 he
      rw [himg] at hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
      refine Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨hx, h.kind_eq_glued hx h₁, fun hf => h₂ ?_⟩, h₁⟩)
      exact (hbk x hx ⟨h.kind_eq_glued hx h₁, hf⟩).2
  by_cases hsame : ∀ x ∈ cellDarts d, C'.kind (g x) = C.kind x
  · have hr := (Finset.card_le_card hrim).trans
      (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have hl := h.card_lakes hsame
    simp only [complexity, censusCode, weight] at hw hK₁ hK₂ hK₁' hK₂' ⊢
    omega
  · obtain ⟨x₀, hx₀, hne⟩ : ∃ x ∈ cellDarts d, C'.kind (g x) ≠ C.kind x := by simpa using hsame
    obtain ⟨hg₀, hl₀⟩ := (h.kind x₀ hx₀).resolve_left hne
    have hmem : x₀ ∈ rimDarts (cellDarts d) := Finset.mem_filter.2 ⟨hx₀, hg₀, fun hf => by
      have hk := (hbk x₀ hx₀ ⟨hg₀, hf⟩).1
      rw [hl₀] at hk
      exact RegionKind.noConfusion hk⟩
    have hlt : ({x ∈ rimDarts (cellDarts d) | C'.kind (g x) = .glued} : Finset (Fin C.size)).card <
        (rimDarts (cellDarts d)).card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x₀, hmem, by simp [hl₀]⟩)
    have hr := ((Finset.card_le_card hrim).trans Finset.card_image_le).trans_lt hlt
    simp only [complexity, censusCode, weight] at hw hK₁ hK₂ hK₁' hK₂' ⊢
    omega

/-- The glued darts at the core come from such darts. -/
theorem card_coreGluedDarts_le (hglue : ∀ x ∈ cellDarts d, C'.kind (g x) = .glued →
    C'.IsCore (C'.glue (g x)) → C.IsCore (C.glue x)) :
    (C'.coreGluedDarts (g d)).card ≤ (C.coreGluedDarts d).card := by
  refine (Finset.card_le_card fun e he => ?_).trans
    (Finset.card_image_le (f := g) (s := C.coreGluedDarts d))
  obtain ⟨hm, hk, hc⟩ := Finset.mem_filter.1 he
  rw [h.cellDarts_eq] at hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
  exact Finset.mem_image_of_mem g
    (Finset.mem_filter.2 ⟨hx, h.kind_eq_glued hx hk, hglue x hx hk hc⟩)

/-- **The rank does not rise.** -/
theorem cellRank_le (hw : weight (cellDarts d) ≤ 120)
    (hglue : ∀ x ∈ cellDarts d, C'.kind (g x) = .glued →
      C'.IsCore (C'.glue (g x)) → C.IsCore (C.glue x)) :
    C'.cellRank (g d) ≤ C.cellRank d :=
  PatternedComplex.cellRank_le (h.weight_le.trans hw) (h.complexity_le hw)
    fun _ => h.card_coreGluedDarts_le hglue

end IsCellMap

end NormalSurfaces.Knottedness.PatternedComplex
