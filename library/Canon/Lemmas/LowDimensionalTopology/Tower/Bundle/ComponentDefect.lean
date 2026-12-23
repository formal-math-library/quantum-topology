/-
The defect of some components of a flag surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ComponentPart

/-!
# The defect of some components

The cells of a surface are over its components, so the defect is additive on disjoint sets of
components.  By the forests it is at least minus twice the components.

## Main definitions and results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.cellsOn`, `defectOn`.
* `LowDimensionalTopology.Tower.Bundle.FlagSurface.eulerDefect_restrict`: the defect of invariant flags.
* `LowDimensionalTopology.Tower.Bundle.FlagSurface.neg_two_mul_le_defectOn`: the lower bound.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle.FlagSurface

variable {Φ : Type} (B : FlagSurface Φ) {p : Φ → Prop}

/-- The cells of a kind over a set of components. -/
def cellsOn (k : Fin 3) (K : Set B.Component) : Set (B.Cell k) :=
  B.cellOf k '' (B.componentOf ⁻¹' K)

/-- Edges less vertices and faces over a set of components. -/
def defectOn (K : Set B.Component) : ℤ :=
  ((B.cellsOn 1 K).ncard : ℤ) - (B.cellsOn 0 K).ncard - (B.cellsOn 2 K).ncard

variable {B}

/-- Invariant flags are the flags over their components. -/
theorem IsInvariant.preimage_componentOf (h : B.IsInvariant p) :
    B.componentOf ⁻¹' (B.componentOf '' {φ | p φ}) = {φ | p φ} :=
  (subset_preimage_image _ _).antisymm' fun _ ⟨_, hψ, e⟩ => (h.iff_of_componentOf e).1 hψ

/-- The defect of flags with an invariant property is that over their components. -/
theorem eulerDefect_restrict (h : B.IsInvariant p) :
    (B.restrict h).eulerDefect = B.defectOn (B.componentOf '' {φ | p φ}) := by
  simp only [eulerDefect, defectOn, cellsOn, h.preimage_componentOf, card_cell_restrict h]

/-- Components of flags with an invariant property are those over flags with it. -/
theorem card_component_restrict (h : B.IsInvariant p) :
    Nat.card (B.restrict h).Component = (B.componentOf '' {φ | p φ}).ncard := by
  let f : (B.restrict h).Component → B.componentOf '' {φ | p φ} :=
    Quotient.lift (fun φ => ⟨B.componentOf φ.1, φ.1, φ.2, rfl⟩) fun a b e =>
      Subtype.ext ((componentOf_restrict h).1 (Quotient.sound e))
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective f ⟨fun a b => ?_, ?_⟩
  · induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact fun e => (componentOf_restrict h).2 (congrArg Subtype.val e)
  · rintro ⟨_, φ, hφ, rfl⟩
    exact ⟨(B.restrict h).componentOf ⟨φ, hφ⟩, rfl⟩

variable [Finite Φ]

/-- The defect adds over disjoint sets of components. -/
theorem defectOn_union {K K' : Set B.Component} (h : Disjoint K K') :
    B.defectOn (K ∪ K') = B.defectOn K + B.defectOn K' := by
  have key : ∀ k, ((B.cellsOn k (K ∪ K')).ncard : ℤ) =
      (B.cellsOn k K).ncard + (B.cellsOn k K').ncard := fun k => by
    rw [cellsOn, preimage_union, image_union, ncard_union_eq, Nat.cast_add]
    · rfl
    refine disjoint_left.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, e⟩
    exact disjoint_left.1 h hφ (show B.componentOf φ ∈ K' from componentOf_eq e ▸ hψ)
  simp only [defectOn, key]
  ring

/-- **The defect of some components is at least minus twice their number.** -/
theorem neg_two_mul_le_defectOn (K : Set B.Component) :
    -2 * (K.ncard : ℤ) ≤ B.defectOn K := by
  have h : B.IsInvariant fun φ => B.componentOf φ ∈ K := fun φ => by
    have hc : ∀ ψ, (ψ = B.sv φ ∨ ψ = B.se φ ∨ ψ = B.sf φ) →
        B.componentOf φ = B.componentOf ψ := fun ψ e => Quotient.sound (.rel φ ψ e)
    have hiff : ∀ ψ, (ψ = B.sv φ ∨ ψ = B.se φ ∨ ψ = B.sf φ) →
        (B.componentOf ψ ∈ K ↔ B.componentOf φ ∈ K) := fun ψ e => by rw [hc ψ e]
    exact ⟨hiff _ (.inl rfl), hiff _ (.inr (.inl rfl)), hiff _ (.inr (.inr rfl))⟩
  have hK : B.componentOf '' {φ | B.componentOf φ ∈ K} = K :=
    image_preimage_eq K Quotient.mk_surjective
  obtain ⟨T, F, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hle⟩ := (B.restrict h).exists_forests
  rw [eulerDefect_restrict h, card_component_restrict h, hK] at hle
  omega

/-- **More components lessen the defect by two each at most.** -/
theorem defectOn_le_of_subset {K K' : Set B.Component} (h : K ⊆ K') :
    B.defectOn K ≤ B.defectOn K' + 2 * (K' \ K).ncard := by
  have := neg_two_mul_le_defectOn (B := B) (K' \ K)
  have hadd := defectOn_union (B := B) (K := K) (K' := K' \ K) disjoint_sdiff_right
  rw [union_sdiff_cancel h] at hadd
  omega

end LowDimensionalTopology.Tower.Bundle.FlagSurface
