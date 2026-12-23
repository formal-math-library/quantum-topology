/-
The two forms of Hitchin's explicit formula are equivalent.
-/
import Canon.Lemmas.Checks.HitchinSingular.Formula
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.Supplements.QuantumRep.FormulaValue
import Canon.Lemmas.FurtherNotions.HitchinOperator.FormulaOperator

/-!
# The two forms of Hitchin's formula

Hitchin's explicit formula is written with the metric, the Ricci potential and squares of vector
fields, or with the curvature form of the line bundle and Hamiltonian fields.  The two formulas give
the same operators.

## Main result

* `Supplements.hasExplicitFormula_iff_isHitchinFormula`
-/

open Bundle FurtherTheory.Faithful FlatConnection HitchinSingular MeasureTheory QuantumRep.SUn
open FurtherNotions.ExplicitFormula FurtherNotions.HitchinFormula
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace Supplements

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {q : ℕ}
  {H : Fin q → irreducibleModuli g n d → ℝ}
  {V Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

variable (Q) in
/-- The metrics in Hitchin's formula exist. -/
theorem exists_hitchinMetrics :
    letI := Q.charted
    letI := Q.isManifold
    ∃ γ : (SurfaceGroupExtension g →* SL(2, ℝ)) → ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
        (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m),
      ∀ h hh m X Y, Q.hitchinForm m X Y = (γ h).inner m X (Q.J h hh m Y) := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ h, ∃ γ : ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
      (EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m),
      ∀ hh m X Y, Q.hitchinForm m X Y = γ.inner m X (Q.J h hh m Y) := fun h => ?_
  · choose γ hγ using h1
    exact ⟨γ, hγ⟩
  by_cases hh : IsTeichmullerPoint h
  · obtain ⟨γ, hγ⟩ := exists_hitchinMetric Q hh
    exact ⟨γ, fun _ => hγ⟩
  · obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
    obtain ⟨γ, -⟩ := exists_hitchinMetric Q (C.isTeichmullerPoint_lift 0)
    exact ⟨γ, fun h' => absurd h' hh⟩

/-- **The two forms of Hitchin's formula** for one family of metrics and functions are equivalent,
when there is a Hamiltonian frame. -/
theorem isFormulaFamily_neg_iff
    (hfr : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)
    {γ : letI := Q.charted
      letI := Q.isManifold
      (SurfaceGroupExtension g →* SL(2, ℝ)) → ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
        (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    (hγ : letI := Q.charted
      letI := Q.isManifold
      ∀ h hh m X Y, Q.hitchinForm m X Y = (γ h).inner m X (Q.J h hh m Y))
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ} :
    IsFormulaOperator Q k γ F (k * ampleMultiple n d) u ↔
      IsFormulaFamily Q k (fun h => -F h) u := by
  let := Q.charted
  let := Q.isManifold
  have hI : 2 * Complex.I ≠ 0 := by simp
  refine forall₃_congr fun c hc t => ⟨?_, ?_⟩
  · rintro ⟨R, X, f, hX, hXJ, ⟨c', hc', hct, hf⟩, hus⟩
    obtain ⟨G, hG⟩ := exists_isHitchinTensor Q hc t
    refine ⟨G, fun m => f m / (2 * Complex.I), c', hc', hG, hct, fun m => (hf m).1, fun m => ?_,
      fun s hs p N a H W hW => ?_⟩
    · obtain ⟨-, a, b, ha, hb, hfm⟩ := hf m
      refine ⟨-a, -b, ha.neg, hb.neg, ?_⟩
      beta_reduce
      rw [hfm, div_eq_iff hI]
      push_cast
      ring
    · refine (hus s hs p).trans (Eq.trans ?_ (hitchinOperatorValue_eq_of_metric hfr hc t
        (hγ _ (hc.1 t)) hX hXJ hG hW hs _ fun m => f m / (2 * Complex.I)))
      simp only [mul_div_cancel₀ _ hI]
  · rintro ⟨G, f, c', hc', hG, hct, hrot, hf, hus⟩
    obtain ⟨R, X, hX, hXJ⟩ := exists_isContractionOfSquares_of_frame hfr hc t
    refine ⟨R, X, fun m => 2 * Complex.I * f m, hX, hXJ, ⟨c', hc', hct, fun m => ⟨hrot m, ?_⟩⟩,
      fun s hs p => ?_⟩
    · obtain ⟨a, b, ha, hb, hfm⟩ := hf m
      refine ⟨-a, -b, by simpa using ha.fun_neg, by simpa using hb.fun_neg, ?_⟩
      beta_reduce
      rw [hfm]
      push_cast
      ring
    · have hW := isHamiltonianDecomposition_squareCoeff hfr hX hXJ hG p
      exact (hus s hs p _ _ _ _ hW).trans (hitchinOperatorValue_eq_of_metric hfr hc t
        (hγ _ (hc.1 t)) hX hXJ hG hW hs (F (c t)) f).symm

/-- **The two forms of Hitchin's formula** are equivalent. -/
theorem hasExplicitFormula_iff_isHitchinFormula (hn : 2 ≤ n) :
    Q.HasExplicitFormula k u ↔ Q.IsHitchinFormula k u := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  obtain ⟨r, H, hH, h0, -⟩ := exists_functions_twistModuli Q
  obtain ⟨V, Y, W, hfr⟩ := exists_isHamiltonianFrame Q hH h0
  constructor
  · rintro ⟨γ, F, κ, hκ, hF, hu⟩
    have hγ := fun h hh m X Y => ((hF h hh).2.2.2 m X Y).1
    refine ((isFormulaFamily_neg_iff hfr hγ).1 fun c hc t => ?_).isHitchinFormula fun h hh =>
      (isKahlerPotential_iff_hasRicciPotential Q hh (hγ h hh)).1 (hF h hh)
    obtain ⟨R, X, f, hX, hXJ, hf, hus⟩ := hu c hc t
    refine ⟨R, X, f, hX, hXJ, hf, fun s hs p => ?_⟩
    rw [hus s hs p, (hasLevel_iff Q hn (Q.projIrr p)).1 hκ]
  · intro hu
    obtain ⟨F, hF, hu⟩ := FurtherNotions.HitchinOperator.exists_isFormulaFamily hu
    obtain ⟨γ, hγ⟩ := exists_hitchinMetrics Q
    refine ⟨γ, fun h => -F h, k * ampleMultiple n d, fun m => (hasLevel_iff Q hn m).2 rfl m,
      fun h hh => (isKahlerPotential_iff_hasRicciPotential Q hh (hγ h hh)).2 ?_, ?_⟩
    · rw [neg_neg]
      exact hF h hh
    · exact (isFormulaFamily_neg_iff hfr hγ).2 (by simpa only [neg_neg] using hu)

end Supplements

end
