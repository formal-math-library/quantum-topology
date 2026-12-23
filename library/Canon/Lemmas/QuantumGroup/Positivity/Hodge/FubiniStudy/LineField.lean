/-
Holomorphic families of lines as line fields.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Global
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineField
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Holomorphic families of lines as line fields

A family of lines given by holomorphic vectors of `ℂ^m` is a line field in the Euclidean space,
with the same curvature and with the Hermitian product as inner product.

* `HodgeRiemann.ChartAtlas.LineFamily.toLineField`: the line field.
* `HodgeRiemann.ChartAtlas.LineFamily.curvature_toLineField`: the curvature is the same.
-/

open Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann.ChartAtlas.LineFamily

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m]
  (L : X.LineFamily m)

/-- The line field of a family of lines. -/
def toLineField : X.LineField (EuclideanSpace ℂ m) where
  vec σ z := WithLp.toLp 2 (L.vec σ z)
  contDiff_vec σ := (PiLp.contDiff_toLp).comp ((L.contDiff_vec σ).restrict_scalars ℝ)
  ne_zero σ z h := L.ne_zero σ z (congrArg WithLp.ofLp h)
  exists_factor σ τ z hz := by
    obtain ⟨g, hg, -, he⟩ := L.exists_factor hz
    exact ⟨g, hg, he.mono fun y hy => congrArg (WithLp.toLp 2) hy⟩

theorem inner_toLineField (M : X.LineFamily m) (σ : ι) (z : Fin d → ℂ) :
    ⟪L.toLineField.vec σ z, M.toLineField.vec σ z⟫_ℂ =
      hermitianPair (L.vec σ z) (M.vec σ z) := by
  simp [toLineField, hermitianPair, PiLp.inner_apply, mul_comm]

theorem curvature_toLineField : L.toLineField.curvature = L.curvature := by
  funext σ
  rw [LineField.curvature, curvature, fsForm]
  congr 1
  funext z
  rw [LineField.logNormSq, EuclideanSpace.norm_sq_eq]
  simp [toLineField, sumNormSq, Complex.normSq_eq_norm_sq]

end HodgeRiemann.ChartAtlas.LineFamily
