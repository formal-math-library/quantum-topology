/-
Multiples of the generators of changes of data.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SeriesOperator
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Multiples of the generators of changes of data

Changing the speed with which a path of changes of data is run multiplies its generators by the
speed.  A real multiple of a generator is a generator, and its operator is that multiple of the
operator on formal functionals.

## Main results

* `QuantisationTheory.BVBFV.isSimpleGenerator_smul`: multiples of generators generate.
* `QuantisationTheory.BVBFV.seriesOperator_smul`: the operator is homogeneous in its coefficients.
-/

open scoped Manifold ContDiff Classical

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- A real multiple of a generator is a generator. -/
theorem isSimpleGenerator_smul {L : OperatorCoefficients n N ι} (hL : IsSimpleGenerator aPart L)
    (c : ℝ) :
    IsSimpleGenerator aPart (c • L) := by
  intro inA Is
  have hne : ∀ J e b, (c • L) inA J Is e b ≠ 0 → L inA J Is e b ≠ 0 := fun J e b h h0 =>
    h (show c • L inA J Is e b = 0 by rw [h0, smul_zero])
  refine ⟨(hL inA Is).1.subset fun J ⟨e, b, h⟩ => ⟨e, b, hne J e b h⟩, fun J e b =>
    ⟨Submodule.smul_mem _ c ((hL inA Is).2 J e b).1, fun h =>
      ((hL inA Is).2 J e b).2 (hne J e b h)⟩⟩

variable [T2Space N] [CompactSpace N]

/-- The two scalar multiplications of a Laurent series by a real number agree. -/
theorem algebra_smul_eq (c : ℝ) (z : LaurentSeries ℂ) :
    @HSMul.hSMul ℝ (LaurentSeries ℂ) (LaurentSeries ℂ)
      (@instHSMul ℝ (LaurentSeries ℂ) Algebra.toSMul) c z = ((c : ℂ) • z) := by
  refine (Algebra.smul_def c z).trans ?_
  rw [← HahnSeries.C_mul_eq_smul]
  congr 1
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
  exact HahnSeries.ofPowerSeries_C _

/-- The value with a substituted composite field is homogeneous in the coefficient form. -/
theorem substitutedValue_smul (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι)
    {k : ℕ} (c : ℝ) (L : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    substitutedValue oN inA J (c • L) S q F rest =
      (c : ℂ) • substitutedValue oN inA J L S q F rest := by
  let σ : ((y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →
      (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ := fun L y =>
    show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
      formOfValues fun v => wedgeValue (⟨k, L y⟩ :: S.map fun x => variableForm x y) v
  have hσ : σ (c • L) = c • σ L := by
    funext y
    have hw : (fun v => wedgeValue (⟨k, (c • L) y⟩ :: S.map fun x => variableForm x y) v) =
        fun v : Fin q → EuclideanSpace ℝ (Fin n) =>
          c * wedgeValue (⟨k, L y⟩ :: S.map fun x => variableForm x y) v := funext fun v => by
      simpa using wedgeValue_smul [] (S.map fun x => variableForm x y) c (L y) v
    show formOfValues _ = c • formOfValues _
    rw [hw]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul]
      exact formOfValues_eq 0 fun v => by simp
    by_cases h : ∃ α : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
        ∀ v, α v = wedgeValue (⟨k, L y⟩ :: S.map fun x => variableForm x y) v
    · obtain ⟨α, hα⟩ := h
      rw [formOfValues_eq α hα, formOfValues_eq (c • α) fun v => by simp [hα]]
    · rw [formOfValues, formOfValues, dif_neg h, dif_neg, smul_zero]
      rintro ⟨α, hα⟩
      exact h ⟨c⁻¹ • α, fun v => by simp [hα, inv_mul_cancel_left₀ hc]⟩
  unfold substitutedValue
  simp only
  change (if hJ : J ≠ [] then
      if h : σ (c • L) ∈ sideForms n N (bif inA then aPart else aPartᶜ) q then
        F (⟨Sum.inr (inA, ⟨J, hJ⟩, q), ⟨σ (c • L), h⟩⟩ :: rest)
      else 0
    else ((Manifold.integral (𝓡 n) oN (σ (c • L)) : ℝ) : ℂ) • F rest) =
    (c : ℂ) • (if hJ : J ≠ [] then
      if h : σ L ∈ sideForms n N (bif inA then aPart else aPartᶜ) q then
        F (⟨Sum.inr (inA, ⟨J, hJ⟩, q), ⟨σ L, h⟩⟩ :: rest)
      else 0
    else ((Manifold.integral (𝓡 n) oN (σ L) : ℝ) : ℂ) • F rest)
  by_cases hJ : J ≠ []
  · rw [dif_pos hJ, dif_pos hJ]
    by_cases h : σ L ∈ sideForms n N (bif inA then aPart else aPartᶜ) q
    · have h' : σ (c • L) ∈ sideForms n N (bif inA then aPart else aPartᶜ) q :=
        hσ ▸ Submodule.smul_mem _ c h
      rw [dif_pos h, dif_pos h']
      have he : (⟨σ (c • L), h'⟩ : sideForms n N (bif inA then aPart else aPartᶜ) q) =
          c • ⟨σ L, h⟩ := Subtype.ext hσ
      rw [he]
      exact (hF.2.1 [] rest (Sum.inr (inA, ⟨J, hJ⟩, q)) c ⟨σ L, h⟩).trans (algebra_smul_eq _ _)
    · rw [dif_neg h, smul_zero]
      split_ifs with h'
      · rcases eq_or_ne c 0 with rfl | hc
        · have he : (⟨σ ((0 : ℝ) • L), h'⟩ :
              sideForms n N (bif inA then aPart else aPartᶜ) q) = (0 : ℝ) • 0 :=
            Subtype.ext (hσ.trans (by simp))
          rw [he]
          refine (hF.2.1 [] rest (Sum.inr (inA, ⟨J, hJ⟩, q)) 0 _).trans ?_
          rw [algebra_smul_eq, Complex.ofReal_zero]
          ext e
          simp
        · refine absurd ?_ h
          have := Submodule.smul_mem _ c⁻¹ (hσ ▸ h')
          rwa [inv_smul_smul₀ hc] at this
      · rfl
  · rw [dif_neg hJ, dif_neg hJ, hσ]
    by_cases hq : q = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    · rw [Manifold.LocalCohomology.integral_smul_form _ _ _ hq]
      ext e
      simp [mul_assoc]
    · have hq' : q ≠ n := fun h => hq (h.trans finrank_euclideanSpace_fin.symm)
      ext e
      simp [Manifold.integral, hq']

/-- The operator of a family of coefficients is homogeneous in it, on formal functionals. -/
theorem seriesOperator_smul (oN : Manifold.Orientation (𝓡 n) N) (c : ℝ)
    (L : OperatorCoefficients n N ι)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN (c • L) F l e = c • seriesOperator oN L F l e := by
  unfold seriesOperator
  simp only [Finset.smul_sum, smul_finsum]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A _ =>
    finsum_congr fun Je => ?_
  simp only [Pi.smul_apply, substitutedValue_smul oN _ _ c _ _ _ hF, HahnSeries.coeff_smul,
    Complex.real_smul]
  ring

end QuantisationTheory.BVBFV
