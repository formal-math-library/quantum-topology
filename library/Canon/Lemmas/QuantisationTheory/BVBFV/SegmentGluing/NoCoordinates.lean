/-
Fibre integrals between spaces without residual coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalFibre
import Canon.Lemmas.FieldTheory.BVBFV.Closure

/-!
# Fibre integrals without coordinates

Between spaces of residual fields without coordinates there are no lines: the fibre integral of a
functional is the functional on the same boundary fields, and the factor is one.

## Main results

* `QuantisationTheory.BVBFV.SegmentGluing.isFibreIntegral_noCoordinates`
* `QuantisationTheory.BVBFV.SegmentGluing.fibreIntegral_noCoordinates`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [IsEmpty ρ']

/-- A variable without residual coordinates is a boundary field. -/
def sameField {deg : ρ → ℕ} {deg' : ρ' → ℕ} :
    (compositeSpace n N ι ρ' aPart deg').Point → (compositeSpace n N ι ρ aPart deg).Point
  | ⟨Sum.inl x, _⟩ => isEmptyElim x.2.2
  | ⟨Sum.inr a, v⟩ => ⟨Sum.inr a, v⟩

variable [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
  {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}

omit [Fintype ρ'] in
/-- The substitution of a fibre integral leaves the boundary fields. -/
theorem choices_fibreMap_inl {m : ℕ} (de : Fin m → ℤ) (e : Fin m → Bool × ι × ρ → ℝ)
    (l : List (compositeSpace n N ι ρ' aPart deg').Point) :
    (fibreMap n aPart deg deg' de e M).choices
        (l.map fun x => (⟨Sum.inl x.1, x.2⟩ :
          ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point)) =
      [l.map (sameField (deg := deg) (deg' := deg'))] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨y | a, v⟩ := x
    · exact isEmptyElim y.2.2
    · rw [List.map_cons, GradedMap.choices, ih]
      rfl

omit [Fintype ρ'] in
/-- Without lines the substituted functional is the functional on the same fields. -/
theorem comap_fibreMap_inl {m : ℕ} (de : Fin m → ℤ) (e : Fin m → Bool × ι × ρ → ℝ)
    (l : List (compositeSpace n N ι ρ' aPart deg').Point) :
    comap (fibreMap n aPart deg deg' de e M) F
        (l.map fun x => (⟨Sum.inl x.1, x.2⟩ :
          ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point)) =
      F (l.map sameField) := by
  rw [comap, choices_fibreMap_inl]
  simp

omit [Fintype ι] [Fintype ρ] [Fintype ρ'] in
/-- The functional on the same fields is formal. -/
theorem comp_sameField_mem
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) StateRing) :
    (fun l : List (compositeSpace n N ι ρ' aPart deg').Point => F (l.map sameField)) ∈
      formalFunctionals (compositeSpace n N ι ρ' aPart deg') StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩
  · obtain x | a := i
    · exact isEmptyElim x.2.2
    · simp only [List.map_append, List.map_cons]
      exact hF.1 (pre.map sameField) (post.map sameField) (Sum.inr a) v v'
  · obtain x | a := i
    · exact isEmptyElim x.2.2
    · simp only [List.map_append, List.map_cons]
      exact hF.2.1 (pre.map sameField) (post.map sameField) (Sum.inr a) r v
  · obtain ⟨x' | a, v⟩ := x
    · exact isEmptyElim x'.2.2
    obtain ⟨y' | b, w⟩ := y
    · exact isEmptyElim y'.2.2
    simp only [List.map_append, List.map_cons]
    exact hF.2.2 (pre.map sameField) (post.map sameField) ⟨Sum.inr a, v⟩ ⟨Sum.inr b, w⟩

variable [IsEmpty ρ]

/-- **Without coordinates the functional on the same fields is a fibre integral with factor one.**
-/
theorem isFibreIntegral_noCoordinates
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) StateRing) :
    ∃ L, IsFibreIntegral n aPart deg deg' M L F (fun l => F (l.map sameField)) 1 := by
  have : IsEmpty (Bool × ι × ρ) := ⟨fun x => isEmptyElim x.2.2⟩
  have : IsEmpty (Bool × ι × ρ') := ⟨fun x => isEmptyElim x.2.2⟩
  refine ⟨_, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Equiv.equivOfIsEmpty _ _,
    Matrix.of fun i => i.elim0,
    comap (fibreMap n aPart deg deg' (fun i : Fin 0 => i.elim0) (fun i => i.elim0) M) F, rfl,
    fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, ?_, fun x => ?_,
    by simp [Fintype.card_eq_zero], fun r => r.elim0, by simp [Matrix.det_isEmpty], comap_mem _ hF,
    fun r => r.elim0, ?_, ?_, ?_⟩
  · exact eq_top_iff.2 fun v _ => by rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _
  · rcases x with x | i | i
    · exact isEmptyElim x
    · exact i.elim0
    · exact i.elim0
  · rw [IntervalWitness.seriesQuadratic_noLines, IntervalWitness.exp_zero, one_mul']
  · have h := FreeModel.isSeriesExpectation_noLines (fun i : Fin 0 => i.elim0)
      (Matrix.of fun i => i.elim0) (compositeSpace n N ι ρ' aPart deg')
      (comap (fibreMap n aPart deg deg' (fun i : Fin 0 => i.elim0) (fun i => i.elim0) M) F)
    rwa [show (fun l : List (compositeSpace n N ι ρ' aPart deg').Point =>
        comap (fibreMap n aPart deg deg' (fun i : Fin 0 => i.elim0) (fun i => i.elim0) M) F
          (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) = fun l => F (l.map sameField) from
      funext fun l => comap_fibreMap_inl _ _ l] at h
  · simp [gaussianFactor, frameBerezinian, gaussianNormalisation, Matrix.signature,
      Matrix.posInertia, Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty,
      HahnSeries.single_zero_one]

/-- **Every fibre integral without coordinates is that one.** -/
theorem fibreIntegral_noCoordinates
    {Ψ₀ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {κ₀ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n aPart deg deg' M L F Ψ₀ κ₀) :
    κ₀ = 1 ∧ ∀ l, Ψ₀ l = F (l.map sameField) := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, hg, hexp, rfl⟩ := h
  obtain rfl : m = 0 := by
    rcases m with _ | m
    · rfl
    · exact isEmptyElim (σ (Sum.inr (Sum.inl 0))).2.2
  refine ⟨by simp [gaussianFactor, frameBerezinian, gaussianNormalisation, Matrix.signature,
    Matrix.posInertia, Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty,
    HahnSeries.single_zero_one], fun l => PowerSeries.ext fun K => ?_⟩
  rw [IntervalWitness.seriesQuadratic_noLines, IntervalWitness.exp_zero, one_mul'] at hg
  rw [(hexp l K).2, finsum_eq_single _ 0 fun j hj => ?_]
  · rw [Function.iterate_zero_apply, ← hg, comap_fibreMap_inl]
    simp [hbarMonomial]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [Function.iterate_succ_apply', seriesContraction]

end QuantisationTheory.BVBFV.SegmentGluing

end
