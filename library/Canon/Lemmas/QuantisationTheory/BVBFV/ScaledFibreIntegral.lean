/-
A fibre integral between one coordinate of each kind with reciprocal entries.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedInterval

/-!
# Restriction to a rescaled coordinate

From one coordinate of each kind to one, with diagonal entries `r` and `r⁻¹`, the restriction is a
fibre integral with the Gaussian factor `|r|⁻¹`.

## Main results

* `QuantisationTheory.BVBFV.isFibreIntegral_scaled`
-/

open scoped Manifold ContDiff
open Module Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.UnionModel

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] {aPart : Set N} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × Unit × ρ' → Bool × Unit × ρ → ℝ}

/-- **Between one coordinate of each kind, with entries `r` and `r⁻¹`, the restriction is a fibre
integral with factor `|r|⁻¹`**, over the zero subspace. -/
theorem _root_.Supplements.isFibreIntegral_scaled [Unique ρ] [Unique ρ'] (hs : deg default = 0)
    (ht : deg' default = 0) {r : ℝ} (hr : r ≠ 0)
    (hM : ∀ inA, M (inA, (), default) (inA, (), default) = bif inA then r else r⁻¹)
    (hoff : ∀ inA, M (inA, (), default) (!inA, (), default) = 0)
    {F : List (compositeSpace 0 N Unit ρ aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) :
    IsFibreIntegral 0 aPart deg deg' M ⊥ F
      (fun l => comap (fibreMap 0 aPart deg deg' (fun i : Fin 0 => i.elim0) (fun i => i.elim0) M) F
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) (HahnSeries.single 0 ((|r|⁻¹ : ℝ) : ℂ)) := by
  have hσ : ∀ x, Even (coordinateDegree deg (unitFrame (ρ := ρ) (ρ' := ρ') x)) ↔
      Even (frameDegree deg' (fun i : Fin 0 => i.elim0) x) := by
    rintro (⟨bb, u, r⟩ | i | i)
    · rw [Subsingleton.elim r default]
      cases bb <;>
        simp [unitFrame, Equiv.ofUnique, frameDegree, coordinateDegree, hs, ht,
          Subsingleton.elim (α := ρ) _ default]
    · exact i.elim0
    · exact i.elim0
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, unitFrame,
    Matrix.of fun i => i.elim0,
    comap (fibreMap 0 aPart deg deg' (fun i : Fin 0 => i.elim0) (fun i => i.elim0) M) F, by simp,
    fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, ?_, hσ,
    by simp [Fintype.card_eq_zero], fun r => r.elim0, by simp [Matrix.det_isEmpty], comap_mem _ hF,
    fun r => r.elim0, ?_, FreeModel.isSeriesExpectation_noLines _ _ _ _, ?_⟩
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨⟨bb, u, x⟩, rfl⟩
    have hc : (bif bb then r else r⁻¹) ≠ 0 := by cases bb <;> simp [hr]
    refine (Submodule.smul_mem_iff _ hc).1
      (Submodule.subset_span (Or.inl (Or.inl ⟨(bb, u, default), funext fun y => ?_⟩)))
    obtain ⟨b', u', x'⟩ := y
    obtain rfl : x = default := Subsingleton.elim _ _
    obtain rfl : x' = default := Subsingleton.elim _ _
    by_cases hb : b' = bb
    · subst hb
      simp [hM]
    · obtain rfl : b' = !bb := by cases bb <;> cases b' <;> simp at hb ⊢
      simp [hoff]
  · rw [IntervalWitness.seriesQuadratic_noLines, IntervalWitness.exp_zero, one_mul']
  · rw [frameBerezinian_unit default default hs ht hM hσ,
      show |r|⁻¹ / |r| = |r|⁻¹ ^ 2 by rw [div_eq_mul_inv, sq], gaussianFactor,
      Real.sqrt_sq (inv_nonneg.2 (abs_nonneg _))]
    simp [gaussianNormalisation, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
      Matrix.charpoly, Matrix.det_isEmpty]

/-- Between one coordinate of each kind, with entries `r` and `r⁻¹`, the restriction is a fibre
integral with factor `|r|⁻¹`. -/
theorem isFibreIntegral_scaled [Unique ρ] [Unique ρ'] (hs : deg default = 0)
    (ht : deg' default = 0) {r : ℝ} (hr : r ≠ 0)
    (hM : ∀ inA, M (inA, (), default) (inA, (), default) = bif inA then r else r⁻¹)
    (hoff : ∀ inA, M (inA, (), default) (!inA, (), default) = 0)
    {F : List (compositeSpace 0 N Unit ρ aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) :
    ∃ L, IsFibreIntegral 0 aPart deg deg' M L F
      (fun l => comap (fibreMap 0 aPart deg deg' (fun i : Fin 0 => i.elim0) (fun i => i.elim0) M) F
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) (HahnSeries.single 0 ((|r|⁻¹ : ℝ) : ℂ)) :=
  ⟨⊥, Supplements.isFibreIntegral_scaled hs ht hr hM hoff hF⟩

end QuantisationTheory.BVBFV

end
