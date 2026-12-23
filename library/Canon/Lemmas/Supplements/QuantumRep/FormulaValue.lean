/-
Hitchin's formula with the divergence of a metric, in a Hamiltonian frame.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Divergence
import Canon.Lemmas.FurtherNotions.ExplicitFormula.ModuliPotential
import Canon.Lemmas.FurtherNotions.ExplicitFormula.OperatorValue

/-!
# The value of Hitchin's formula

On a moduli space with a Hamiltonian frame Hitchin's formula has the same value with squares of
vector fields and the divergence of the metric as with Hamiltonian fields.

## Main result

* `Supplements.hitchinOperatorValue_eq_of_metric`
-/

open Bundle FurtherTheory.Faithful FlatConnection MeasureTheory QuantumRep.SUn
open FurtherNotions.ExplicitFormula FurtherNotions.HitchinFormula
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace Supplements

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {q : ℕ}
  {H : Fin q → irreducibleModuli g n d → ℝ}
  {V Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)
  {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)

include hF

/-- **Hitchin's operator** for squares of vector fields and for Hamiltonian fields. -/
theorem hitchinOperatorValue_eq_of_metric
    {γ : letI := Q.charted
      letI := Q.isManifold
      ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞ (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    (hγ : letI := Q.charted
      letI := Q.isManifold
      ∀ m X Y, Q.hitchinForm m X Y = γ.inner m X (Q.J (c t) (hc.1 t) m Y))
    {R : ℕ} {X : Fin R → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : letI := Q.charted
      letI := Q.isManifold
      ∀ r, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, X r m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))
    (hXJ : ∀ m, IsContractionOfSquares (Q.hitchinForm m) (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) fun r => X r m)
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (hG : Q.IsHitchinTensor c hc t G) {p : IrrTotal Q} {N : ℕ}
    {a : Fin N → Fin N → irreducibleModuli g n d → ℂ} {H' : Fin N → irreducibleModuli g n d → ℝ}
    {W' : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hW : IsHamiltonianDecomposition Q G p a H' W') {k : ℕ+} {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (F : irreducibleModuli g n d → ℝ)
    (f : irreducibleModuli g n d → ℂ) :
    letI := Q.charted
    letI := Q.isManifold
    hitchinOperatorValue (Q.complexStructure (c t) (hc.1 t)) (divergence γ) Q.projIrr (Q.covAlong k)
      (k * ampleMultiple n d) n X (Q.dFunction F) (fun m => 2 * Complex.I * f m) s p =
    hitchinFormulaValue (Q.cov k) k (ricciConstant n d) (fun i j q => a i j (Q.projIrr q)) W'
      (fun j => (Q.dFunction (-F) (Q.projIrr p) (Q.dproj p (W' j p)) : ℂ)) (f (Q.projIrr p)) s
        p := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨K, hK, _, _, D, _⟩ := FurtherNotions.HitchinOperator.exists_isRicciForm_moduli Q rfl (hc.1 t)
  refine hitchinOperatorValue_eq_of_frame hF hX hXJ hG (fun b hb m => ?_) hs hW
    (fun m => (neg_neg (F m)).symm) fun m => rfl
  refine (divergence_sum_smul (γ := γ) (fun i => (hb i).mdifferentiableAt (by simp))
    (fun i => (hF.contMDiff_hamiltonian i).mdifferentiableAt (by simp))
    (.of_forall fun _ => rfl)).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (congrArg (_ + b i m * ·) (divergence_eq_zero D (hitchinMetric_apply Q (hc.1 t) hγ K hK)
    (hF.contMDiff_function i) (hF.contMDiff_hamiltonian i)
      (.of_forall fun y v => hF.form_hamiltonian i y v))).trans ?_
  rw [mul_zero, add_zero]
  rfl

end Supplements

end
