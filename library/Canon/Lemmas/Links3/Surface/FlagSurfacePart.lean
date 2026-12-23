import Canon.Lemmas.Links3.Surface.FlagSurface
import Canon.Published3.Surface.FlagSurfacePart

/-!
# Parts of surfaces given by flags

* `Published3.FlagSurface.mem_component_iff`: the flags of a component.
* `Published3.FlagSurface.cellOf_restrict_eq_iff`: the cells of a part.
* `Published3.FlagSurface.eulerChar_restrict`: its Euler characteristic.
* `Published3.FlagSurface.eulerChar_restrict_add`: the Euler characteristic is additive.
* `Published3.FlagSurface.eulerChar_of_polygon`: the Euler characteristic of a polygon.
-/

namespace Published3.FlagSurface

variable {Φ : Type*} {S : FlagSurface Φ} {k : Fin 3} {x y : Φ} {A : Set Φ}

/-- The flags of a component are those that the switches join to one of them. -/
theorem mem_component_iff :
    y ∈ S.component x ↔ Relation.EqvGen (fun a b => ∃ j, b = S.switch j a) x y := by
  have h : (fun a b => ∃ g ∈ Set.range S.switch, b = g a) = fun a b => ∃ j, b = S.switch j a := by
    ext a b
    simp
  rw [← h, ← orbitRel_closure_iff, MulAction.orbitRel_apply]
  exact MulAction.mem_orbit_symm

/-- A step stays in a component. -/
theorem switch_mem_component_iff : S.switch k y ∈ S.component x ↔ y ∈ S.component x := by
  rw [mem_component_iff, mem_component_iff]
  exact ⟨fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ ⟨k, rfl⟩)),
    fun h => .trans _ _ _ h (.rel _ _ ⟨k, rfl⟩)⟩

/-- A set of flags that the switches preserve contains the component of each of its flags. -/
theorem component_subset (hx : x ∈ A) (hA : ∀ k, ∀ y ∈ A, S.switch k y ∈ A) :
    S.component x ⊆ A := by
  have key : ∀ {a b : Φ}, Relation.EqvGen (fun a b => ∃ j, b = S.switch j a) a b →
      (a ∈ A ↔ b ∈ A) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨j, rfl⟩ := h
      exact ⟨hA j a, fun h => S.switch_switch j a ▸ hA j _ h⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact fun y hy => (key (mem_component_iff.1 hy)).1 hx

/-- The flags of a cell are all in the part or all outside it. -/
theorem mem_iff_of_cellOf_eq (hA : ∀ k x, S.switch k x ∈ A ↔ x ∈ A)
    (h : S.cellOf k x = S.cellOf k y) : x ∈ A ↔ y ∈ A := by
  replace h := cellOf_eq_iff.1 h
  induction h with
  | rel a b h =>
    obtain ⟨j, -, rfl⟩ := h
    exact (hA j a).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **The cells of a part** are cells of the surface. -/
theorem cellOf_restrict_eq_iff {hA : ∀ k x, S.switch k x ∈ A ↔ x ∈ A} {x y : A} :
    (S.restrict A hA).cellOf k x = (S.restrict A hA).cellOf k y ↔
      S.cellOf k (x : Φ) = S.cellOf k (y : Φ) := by
  constructor
  · intro h
    replace h := cellOf_eq_iff.1 h
    induction h with
    | rel a b h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact (cellOf_switch hj (a : Φ)).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · have key : ∀ {a b : Φ}, Relation.EqvGen (fun a b => ∃ j ≠ k, b = S.switch j a) a b →
        ∀ (ha : a ∈ A) (hb : b ∈ A),
          (S.restrict A hA).cellOf k ⟨a, ha⟩ = (S.restrict A hA).cellOf k ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | rel a b h =>
        obtain ⟨j, hj, rfl⟩ := h
        exact fun ha _ => (cellOf_switch hj (⟨a, ha⟩ : A)).symm
      | refl a => exact fun _ _ => rfl
      | symm a b _ ih => exact fun ha hb => (ih hb ha).symm
      | trans a b c h _ ih ih' =>
        exact fun ha hc =>
          have hb := (mem_iff_of_cellOf_eq hA (cellOf_eq_iff.2 h)).1 ha
          (ih ha hb).trans (ih' hb hc)
    exact fun h => key (cellOf_eq_iff.1 h) x.2 y.2

/-- The cells of a part are those with a flag in it. -/
theorem card_cell_restrict (hA : ∀ k x, S.switch k x ∈ A ↔ x ∈ A) :
    Nat.card ((S.restrict A hA).Cell k) = Nat.card (S.cellOf k '' A) :=
  card_cell_of_name (fun x : A => ⟨S.cellOf k x, x, x.2, rfl⟩)
    (fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩)
    (fun _ hj x => Subtype.ext (cellOf_switch hj (x : Φ)))
    fun _ _ h => cellOf_restrict_eq_iff.2 (congrArg Subtype.val h)

/-- The Euler characteristic of a part counts the cells with a flag in it. -/
theorem eulerChar_restrict [Finite Φ] (hA : ∀ k x, S.switch k x ∈ A ↔ x ∈ A) :
    (S.restrict A hA).eulerChar =
      Nat.card (S.cellOf 0 '' A) - Nat.card (S.cellOf 1 '' A) + Nat.card (S.cellOf 2 '' A) := by
  rw [eulerChar, card_cell_restrict, card_cell_restrict, card_cell_restrict]

/-- **The Euler characteristic is additive.** -/
theorem eulerChar_restrict_add [Finite Φ] (hA : ∀ k x, S.switch k x ∈ A ↔ x ∈ A) :
    (S.restrict A hA).eulerChar + (S.restrict Aᶜ fun k x => not_congr (hA k x)).eulerChar =
      S.eulerChar := by
  have h : ∀ k, Nat.card (S.cellOf k '' A) + Nat.card (S.cellOf k '' Aᶜ) = Nat.card (S.Cell k) := by
    intro k
    have hcompl : S.cellOf k '' Aᶜ = (S.cellOf k '' A)ᶜ := by
      ext c
      obtain ⟨x, rfl⟩ := S.cellOf_surjective k c
      exact ⟨fun ⟨y, hy, h⟩ ⟨z, hz, h'⟩ => hy ((mem_iff_of_cellOf_eq hA (h'.trans h.symm)).1 hz),
        fun h => ⟨x, fun hx => h ⟨x, hx, rfl⟩, rfl⟩⟩
    rw [hcompl]
    exact Set.ncard_add_ncard_compl _
  rw [eulerChar_restrict, eulerChar_restrict, eulerChar, ← h 0, ← h 1, ← h 2]
  push_cast
  ring

/-- A connected surface in which no side is glued is a polygon, of Euler characteristic one. -/
theorem eulerChar_of_polygon [Finite Φ] (h : ∀ y, S.switch 2 y = y)
    (hx : S.component x = Set.univ) : S.eulerChar = 1 := by
  have hfix : Nat.card {y // S.switch 2 y = y} = Nat.card Φ :=
    Nat.card_congr (Equiv.subtypeUnivEquiv h)
  have hV := S.two_mul_card_boundary_vertices
  have hE := S.four_mul_card_edges
  rw [hfix] at hV hE
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun v => ?_)] at hV
  · have hF : Nat.card (S.Cell 2) = 1 := by
      have hy : ∀ y, S.cellOf 2 y = S.cellOf 2 x := fun y => by
        refine component_subset (A := {y | S.cellOf 2 y = S.cellOf 2 x}) rfl
          (fun k z hz => ?_) (hx.ge (Set.mem_univ y))
        by_cases hk : k = 2
        · rw [hk, h]
          exact hz
        · exact (cellOf_switch hk z).trans hz
      rw [← Nat.card_unique (α := Unit)]
      exact card_cell_of_name (fun _ => ()) (fun _ => ⟨x, rfl⟩) (fun _ _ _ => rfl)
        fun y z _ => (hy y).trans (hy z).symm
    rw [eulerChar, hF]
    omega
  · obtain ⟨y, rfl⟩ := S.cellOf_surjective 0 v
    exact ⟨y, h y, rfl⟩

end Published3.FlagSurface
