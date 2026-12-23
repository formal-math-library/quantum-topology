import Canon.Lemmas.Links3.Surface.FlagSurfaceBoundary
import Mathlib.Data.Set.Card

/-!
# Components of surfaces given by flags

* `Published3.FlagSurface.card_cell_eq_sum`: the cells of a surface are those of its components.
* `Published3.FlagSurface.component_restrict`: the surface made of one component is connected.
* `Published3.FlagSurface.eulerChar_le_two`: the Euler characteristic of a connected surface is at
  most two.
-/

namespace Published3.FlagSurface

variable {Φ : Type*}

/-- A connected surface has one component. -/
theorem ncard_range_component (S : FlagSurface Φ) {x : Φ} (h : S.component x = Set.univ) :
    (Set.range S.component).ncard = 1 := by
  have hr : Set.range S.component = {Set.univ} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨x, h⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact isConnected_iff.2 (isConnected_iff.1 h)
  rw [hr, Set.ncard_singleton]

/-- A surface without boundary has no boundary components. -/
theorem card_boundaryComponent_eq_zero (S : FlagSurface Φ) (hS : ∀ y, S.switch 2 y ≠ y) :
    Nat.card S.BoundaryComponent = 0 := by
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨Quot.ind fun y => hS y y.2⟩

/-- A component is the component of each of its flags. -/
theorem component_eq (S : FlagSurface Φ) {C : Set Φ} (hC : C ∈ Set.range S.component) {x : Φ}
    (hx : x ∈ C) : S.component x = C := by
  obtain ⟨y, rfl⟩ := hC
  exact MulAction.orbit_eq_iff.2 hx

/-- The cells of a surface are those of its components. -/
theorem card_cell_eq_sum [Finite Φ] (S : FlagSurface Φ) (k : Fin 3)
    [Fintype (Set.range S.component)] :
    Nat.card (S.Cell k) = ∑ C : Set.range S.component, Nat.card (S.cellOf k '' C) := by
  rw [← Nat.card_sigma]
  refine (Nat.card_eq_of_bijective
    (fun p : (C : Set.range S.component) × S.cellOf k '' (C : Set Φ) => p.2.1) ⟨?_, ?_⟩).symm
  · rintro ⟨C, v⟩ ⟨C', v'⟩ hv
    have hC : C = C' := by
      obtain ⟨x, hx, h⟩ := v.2
      obtain ⟨x', hx', h'⟩ := v'.2
      have hxx : S.cellOf k x = S.cellOf k x' := h.trans (Eq.trans hv h'.symm)
      refine Subtype.ext ?_
      rw [← component_eq S C.2 hx, ← component_eq S C'.2 hx']
      exact (component_eq S ⟨x, rfl⟩ ((mem_iff_of_cellOf_eq (fun _ _ => switch_mem_component_iff)
        hxx).1 (MulAction.mem_orbit_self _))).symm
    subst hC
    exact congrArg (Sigma.mk C) (Subtype.ext hv)
  · intro v
    obtain ⟨x, rfl⟩ := S.cellOf_surjective k v
    exact ⟨⟨⟨_, x, rfl⟩, _, x, MulAction.mem_orbit_self x, rfl⟩, rfl⟩

/-- The surface made of one component is connected. -/
theorem component_restrict (S : FlagSurface Φ) (x : Φ) (y : S.component x) :
    (S.restrict (S.component x) fun _ _ => switch_mem_component_iff).component y = Set.univ := by
  set T := S.restrict (S.component x) fun _ _ => switch_mem_component_iff
  have h : S.component y ⊆ Subtype.val '' T.component y :=
    component_subset ⟨y, MulAction.mem_orbit_self _, rfl⟩ <| by
      rintro k _ ⟨z, hz, rfl⟩
      exact ⟨T.switch k z, switch_mem_component_iff.2 hz, rfl⟩
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨w, hw, hz⟩ := h ((component_eq S ⟨x, rfl⟩ y.2).ge z.2)
  exact Subtype.ext hz ▸ hw

/-- The Euler characteristic of a connected surface with boundary is at most one. -/
theorem eulerChar_le_one [Finite Φ] (S : FlagSurface Φ) {x : Φ} (h : S.component x = Set.univ)
    (hx : x ∈ S.boundary) : S.eulerChar ≤ 1 := by
  rw [eulerChar_eq]
  exact S.isBorderedSurface.eulerChar_le_one (isConnected_iff.1 h) hx

/-- The Euler characteristic of a connected surface is at most two. -/
theorem eulerChar_le_two [Finite Φ] (S : FlagSurface Φ) {x : Φ} (h : S.component x = Set.univ) :
    S.eulerChar ≤ 2 := by
  by_cases hb : ∃ y, S.switch 2 y = y
  · obtain ⟨y, hy⟩ := hb
    have := S.eulerChar_le_one (isConnected_iff.2 (isConnected_iff.1 h)) hy
    omega
  · have hS := S.isBorderedSurface
    have : _root_.FlagSurface.IsFlagSurface (S.switch 0) (S.switch 1) (S.switch 2) :=
      ⟨hS.invol₀, hS.invol₁, hS.invol₂, hS.ne₀, hS.ne₁, fun y hy => hb ⟨y, hy⟩, hS.comm, hS.ne₀₂⟩
    rw [eulerChar_eq]
    exact this.eulerChar_le_two (isConnected_iff.1 h)

end Published3.FlagSurface
