import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOverColimit
import Canon.Lemmas.InfinityCat.SliceFamily
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Cocones on a simplex are those on its last vertex

For a diagram on a small shape in a quasicategory, restriction of the cocones with a given vertex
from a simplex of the shape to the last vertex of the simplex is a trivial fibration, so a weak
equivalence.

See more: Lurie, *Higher topos theory*, Proposition 4.2.3.10.

## Main results

* `SatakeTheory.AnimatedEquivalence.trivialFibrations_sliceFamily_lastVertex`
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_sliceFamily_lastVertex`
-/

universe v u w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)

namespace SatakeTheory.AnimatedEquivalence

/-- If restriction of slices is a trivial fibration, so is restriction of cocones with vertex in
a family. -/
theorem trivialFibrations_sliceOver_restrict {D B N N' : SSet.{w}} (π : B ⟶ D) (i : N' ⟶ N)
    {q : N ⟶ D} (hi : trivialFibrations (altSlice.restrict i q)) :
    trivialFibrations (sliceOver.restrict π i (rfl : i ≫ q = _)) := by
  refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{w}).rlp)
    (f := pullback.fst _ _) (f' := pullback.fst _ _) (IsPullback.of_bot
      (v₂₁ := sliceOver.proj π (i ≫ q)) (v₂₂ := altSlice.forget (i ≫ q)) (h₃₁ := π) ?_ ?_
        (IsPullback.of_hasPullback _ π)) hi
  · rw [sliceOver.restrict_proj, altSlice.restrict_forget]
    exact IsPullback.of_hasPullback (altSlice.forget q) π
  · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    simp

variable {D : SSet.{max u v}} [Quasicategory D] {K : SSet.{v}}
  (q : SSet.uliftFunctor.{u, v}.obj K ⟶ D) (x : D _⦋0⦌)

/-- Restriction of cocones from a simplex to its last vertex is a trivial fibration. -/
theorem trivialFibrations_sliceFamily_lastVertex {n : ℕ} (s : (Δ[n] : SSet.{v}) ⟶ K) :
    trivialFibrations ((sliceFamily q x).map
      (Over.homMk (stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) :
        Over.mk (stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ s) ⟶
          Over.mk s).op) := by
  let e₀ := Ulift.simplexIso.{u, v} ⦋0⦌
  let pr : (Δ[0] : SSet.{max u v}) ⊗ Δ[n] ⟶ Δ[n] := snd _ _
  have : IsIso pr := ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [pr]),
    by simp [pr]⟩
  let e : (Δ[0] : SSet.{max u v}) ⊗ Δ[n] ⟶ SSet.uliftFunctor.{u, v}.obj (Δ[n] : SSet.{v}) :=
    pr ≫ (Ulift.simplexIso.{u, v} ⦋n⦌).inv
  let i : (Δ[0] : SSet.{max u v}) ⟶ (Δ[0] : SSet.{max u v}) ⊗ Δ[n] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)))
  have hl : SSet.uliftFunctor.{u, v}.map
      (stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) = (e₀.hom ≫ i) ≫ e := by
    ext d z
    rfl
  let π : (Δ[0] : SSet.{max u v}) ⟶ D := SSet.const x
  let q₁ := shapeDiagram q (Over.mk s)
  have := sliceOver.isIso_restrict (π := π) e (q := q₁) rfl
  have := sliceOver.isIso_restrict (π := π) e₀.hom (q := i ≫ e ≫ q₁) rfl
  have key : (MorphismProperty.monomorphisms SSet.{max u v}).rlp
      ((sliceOver.restrict π e (q := q₁) rfl ≫ sliceOver.restrict π i rfl) ≫
        sliceOver.restrict π e₀.hom rfl) :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isIso _ _) (trivialFibrations_sliceOver_restrict π i
        (altSlice.trivialFibrations_restrict_lastVertices (Δ[0] : SSet.{max u v}) n (e ≫ q₁))))
      (MorphismProperty.of_isIso _ _)
  rw [sliceOver.restrict_comp, sliceOver.restrict_comp,
    sliceOver.restrict_congr ((Category.assoc _ _ _).symm.trans hl.symm)] at key
  exact key

/-- **Restriction of cocones from a simplex to its last vertex is a weak equivalence.** -/
theorem isWeakEquivalence_sliceFamily_lastVertex {n : ℕ} (s : (Δ[n] : SSet.{v}) ⟶ K) :
    HigherCat.IsWeakEquivalence ((sliceFamily q x).map
      (Over.homMk (stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) :
        Over.mk (stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ s) ⟶
          Over.mk s).op) :=
  HigherCat.isWeakEquivalence_of_rlp_monomorphisms (trivialFibrations_sliceFamily_lastVertex q x s)

end SatakeTheory.AnimatedEquivalence
