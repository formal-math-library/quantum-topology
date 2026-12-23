import Canon.Lemmas.Links3.Surface.FlagSurfaceComponents

/-!
# Surfaces whose components are discs

* `Published3.FlagSurface.eulerChar_eq_sum`: the Euler characteristic is that of the components.
* `Published3.FlagSurface.isDisc_restrict_component_iff`: a component is a disc when it has a
  boundary and the Euler characteristic one.
* `Published3.FlagSurface.forall_isDisc_iff`: all components are discs when all have a boundary and
  their number is the Euler characteristic.
-/

namespace Published3.FlagSurface

variable {Φ : Type*} [Finite Φ]

/-- The Euler characteristic of a surface is the sum of those of its components. -/
theorem eulerChar_eq_sum (S : FlagSurface Φ) [Fintype (Set.range S.component)] :
    S.eulerChar = ∑ C : Set.range S.component, ((Nat.card (S.cellOf 0 '' C) : ℤ) -
      Nat.card (S.cellOf 1 '' C) + Nat.card (S.cellOf 2 '' C)) := by
  simp only [eulerChar, card_cell_eq_sum, Nat.cast_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- A component is a disc when it has a boundary and the Euler characteristic one. -/
theorem isDisc_restrict_component_iff (S : FlagSurface Φ) (x : Φ) :
    (S.restrict (S.component x) fun _ _ => switch_mem_component_iff).IsDisc ↔
      (∃ y ∈ S.component x, y ∈ S.boundary) ∧
        (S.restrict (S.component x) fun _ _ => switch_mem_component_iff).eulerChar = 1 := by
  refine and_congr_left fun _ => ⟨fun ⟨y, hy, _⟩ => ⟨y, y.2, congrArg Subtype.val hy⟩,
    fun ⟨y, hy, hy'⟩ => ⟨⟨y, hy⟩, Subtype.ext hy', component_restrict S x _⟩⟩

/-- All components of a surface are discs when all of them have a boundary and their number is the
Euler characteristic. -/
theorem forall_isDisc_iff (S : FlagSurface Φ) :
    (∀ x, (S.restrict (S.component x) fun _ _ => switch_mem_component_iff).IsDisc) ↔
      (∀ x, ∃ y ∈ S.component x, y ∈ S.boundary) ∧
        S.eulerChar = (Set.range S.component).ncard := by
  have := Fintype.ofFinite (Set.range S.component)
  simp only [isDisc_restrict_component_iff, forall_and]
  refine and_congr_right fun hb => ?_
  have hle : ∀ C ∈ (Finset.univ : Finset (Set.range S.component)),
      (Nat.card (S.cellOf 0 '' C) : ℤ) - Nat.card (S.cellOf 1 '' C) + Nat.card (S.cellOf 2 '' C) ≤
        1 := by
    rintro ⟨_, x, rfl⟩ -
    obtain ⟨y, hy, hy'⟩ := hb x
    rw [← eulerChar_restrict fun _ _ => switch_mem_component_iff]
    exact eulerChar_le_one _ (component_restrict S x ⟨y, hy⟩) (Subtype.ext hy')
  have hcard : ((Set.range S.component).ncard : ℤ) = ∑ _C : Set.range S.component, 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
  rw [eulerChar_eq_sum, hcard, Finset.sum_eq_sum_iff_of_le hle]
  simp only [eulerChar_restrict, Finset.mem_univ, true_imp_iff]
  exact ⟨fun h C => by obtain ⟨_, x, rfl⟩ := C; exact h x, fun h x => h ⟨_, x, rfl⟩⟩

end Published3.FlagSurface
