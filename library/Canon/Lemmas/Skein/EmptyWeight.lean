/-
A weight of stated boundary tangles that vanishes on the skein relations when a trivial loop is
worth zero: the indicator of the empty tangle.
-/
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.RelatorFunctional
import Canon.Lemmas.Skein.TangleEnds

/-!
# The weight of the empty tangle

Every tangle of a skein triple has points in the ball where the three differ, and so has the
union of a tangle with a trivial loop.  So the weight with the value `1` on a tangle without
points and `0` on every other one vanishes on the relators of the skein module of tangles as
soon as `A² + A⁻² = 0` in the ring of coefficients.

* `Skein.StatedTangle.Class.emptyWeight`: the weight of an isotopy class.
* `Skein.linearCombination_emptyWeight`: it vanishes on the relators.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {L : Type*}
  {R : Type*} [CommRing R]

/-- The weight of an isotopy class of stated boundary tangles: `1` for the class of a tangle
without points, `0` for every other one. -/
def StatedTangle.Class.emptyWeight : StatedTangle.Class I X L → R :=
  Quot.lift (fun T => open scoped Classical in if T.1.1 = ∅ then 1 else 0) fun T T' h => by
    obtain ⟨n, m, c, a, σ, -, -, e, e'⟩ := h
    have key : T.1.1 = ∅ ↔ T'.1.1 = ∅ := by
      rw [congrArg Prod.fst e, congrArg Prod.fst e', HalfPlaneBand.bandSystemSet_eq_empty_iff,
        HalfPlaneBand.bandSystemSet_eq_empty_iff]
    simp [key]

/-- A tangle through a point has weight `0`. -/
theorem StatedTangle.emptyWeight_of_mem {T : StatedTangle I X L} {p : S × ℝ} (h : p ∈ T.1.1) :
    (StatedTangle.Class.emptyWeight (Quot.mk _ T) : R) = 0 := by
  classical
  exact if_neg (Set.nonempty_iff_ne_empty.1 ⟨p, h⟩)

/-- A tangle without points has weight `1`. -/
theorem StatedTangle.emptyWeight_of_eq_empty {T : StatedTangle I X L} (h : T.1.1 = ∅) :
    (StatedTangle.Class.emptyWeight (Quot.mk _ T) : R) = 1 := by
  classical
  exact if_pos h

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- The weight of the empty tangle vanishes on the skein relators when `A² + A⁻² = 0`. -/
theorem linearCombination_emptyWeight (o : Manifold.Orientation I S) {A : Rˣ}
    (hA : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = 0) :
    ∀ x ∈ tangleSkeinRelators o X L R A,
      Finsupp.linearCombination R (StatedTangle.Class.emptyWeight (R := R)) x = 0 := by
  rintro x (⟨Tp, TA, TB, ⟨φ, -, -, hp, hqA, hqB, -⟩, rfl⟩ | ⟨T, T', ⟨φ, -, -, hu, -⟩, rfl⟩)
  · have hs : smoothAbs 0 = 1 := by
      simp [smoothAbs, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
    have hc : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonCrossing ∩ standardBall := by
      refine ⟨Or.inl ⟨by simp, ?_⟩, fun k => ?_⟩
      · simp [Real.smoothTransition.one_of_one_le]
      · fin_cases k <;> norm_num
    have ha : (!₂[-(1 / 2), 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        ribbonASmoothing ∩ standardBall := by
      refine ⟨⟨by simp, ?_⟩, fun k => ?_⟩
      · norm_num [hs]
      · fin_cases k <;> norm_num [abs_le]
    have hb : (!₂[1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        ribbonBSmoothing ∩ standardBall := by
      refine ⟨⟨by simp, ?_⟩, fun k => ?_⟩
      · norm_num [hs]
      · fin_cases k <;> norm_num [abs_le]
    refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ Tp) (Quot.mk _ TA)
      (Quot.mk _ TB) _ _).trans ?_
    rw [StatedTangle.emptyWeight_of_mem (hp ▸ mem_image_of_mem φ hc).1,
      StatedTangle.emptyWeight_of_mem (hqA ▸ mem_image_of_mem φ ha).1,
      StatedTangle.emptyWeight_of_mem (hqB ▸ mem_image_of_mem φ hb).1]
    ring
  · have ha : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardAnnulus := by
      simp [standardAnnulus]
    have h' : φ !₂[1, 0, 0] ∈ T'.1.1 := hu ▸ Or.inr (mem_image_of_mem φ ha)
    refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    rw [StatedTangle.emptyWeight_of_mem h', hA, zero_mul, add_zero]

end Skein

end
