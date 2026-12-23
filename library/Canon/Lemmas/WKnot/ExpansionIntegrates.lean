/-
Expansions of long w-knots and weight systems.
-/
import Canon.Lemmas.WKnot.TypeInvariant
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Expansions integrate weight systems

A linear map `Z` from the span of long w-knots to the completed space of arrow diagrams is an
expansion exactly when it integrates every weight system: for a linear functional `W` on the arrow
diagrams of degree `m` the composite `W ∘ Z` is an invariant of type `m`, and `W` is its weight
system (Bar-Natan and Dancso, *Finite type invariants of w-knotted objects I*, after
Definition 2.11).

## Main result

* `WKnot.isExpansion_iff_weightSystem`
-/

namespace WKnot

/-- **Expansions are the maps that integrate every weight system**: `W ∘ Z` is an invariant of type
`m`, and its extension to a diagram with `m` semi-virtual crossings is the value of `W` on the
underlying arrow diagram. -/
theorem isExpansion_iff_weightSystem (Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion) :
    IsExpansion Z ↔ ∀ (m : ℕ) (W : ↥(ArrowSpace.degreePart m) →ₗ[ℚ] ℚ),
      IsOfType (fun L => W (Z (Finsupp.single L 1) m)) m ∧
        ∀ (K : SingularDiagram) (y : ArrowSpace.degreePart m), K.semivirtual.card = m →
          (y : ArrowSpace) = K.symbol →
            IsOfType.extension (fun L => W (Z (Finsupp.single L 1) m)) K = W y := by
  have key (m : ℕ) (W : ↥(ArrowSpace.degreePart m) →ₗ[ℚ] ℚ) (K : SingularDiagram) :
      IsOfType.extension (fun L => W (Z (Finsupp.single L 1) m)) K = W (Z K.resolution m) := by
    have e : Finsupp.linearCombination ℚ (fun L => W (Z (Finsupp.single L 1) m)) =
        W ∘ₗ ArrowSpace.Completion.term m ∘ₗ Z := by
      refine Finsupp.lhom_ext fun L c => ?_
      rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one L c, map_smul]
      rfl
    rw [← K.linearCombination_resolution, e]
    rfl
  refine ⟨fun h m W => ⟨isOfType_of_isExpansion h m W, ?_⟩, fun h K => ⟨fun k hk => ?_, ?_⟩⟩
  · rintro K y rfl hy
    exact (key _ W K).trans (congrArg W (Subtype.ext ((h K).2.trans hy.symm)))
  · refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun W => ?_
    exact (key k W K).symm.trans ((h k W).1 K (Finset.mem_range.1 hk))
  · have hy : K.symbol ∈ ArrowSpace.degreePart K.semivirtual.card :=
      (isExpansion_expansionMap K).2 ▸ (expansionMap K.resolution K.semivirtual.card).2
    refine congrArg Subtype.val (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ
      (Z K.resolution K.semivirtual.card - ⟨K.symbol, hy⟩)).1 fun W => ?_))
    rw [map_sub, sub_eq_zero]
    exact (key _ W K).symm.trans ((h _ W).2 K ⟨_, hy⟩ rfl rfl)

end WKnot
