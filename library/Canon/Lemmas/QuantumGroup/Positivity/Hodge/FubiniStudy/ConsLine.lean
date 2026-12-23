/-
The line of the minors of a family and a line orthogonal to it.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.MinorWedge
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.LineField

/-!
# Adding an orthogonal line to a line of minors

The minors of a family followed by a vector orthogonal to it have as square norm `k + 1` times the
product of the square norms, so they span a line with the sum of the curvatures.

* `HodgeRiemann.ChartAtlas.LineFamily.consLine`: the line, its curvature is the sum.
-/

open Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann

namespace ChartAtlas.LineFamily

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {Y : Type} [Fintype Y]
  [DecidableEq Y] {k : ℕ} (B : X.LineFamily (Fin k → Y)) (L : X.LineField (EuclideanSpace ℂ Y))

/-- The vectors of the line field are orthogonal to families with the minors of `B`. -/
def IsOrthogonalLine : Prop :=
  ∀ σ z, ∃ A : Fin k → Y → ℂ, B.vec σ z = tupleMinor A ∧
    ∀ i, hermitianPair (A i) (L.vec σ z).ofLp = 0

variable {B L}

theorem sumNormSq_minorWedge_vec (hBL : B.IsOrthogonalLine L) (σ : ι) (z : Fin d → ℂ) :
    sumNormSq (minorWedge (B.vec σ z) (L.vec σ z).ofLp) =
      (k + 1) * sumNormSq (B.vec σ z) * ‖L.vec σ z‖ ^ 2 := by
  obtain ⟨A, hA, hAv⟩ := hBL σ z
  have h := hermitianPair_minorWedge A (v := (L.vec σ z).ofLp) hAv
  rw [hermitianPair_self, hermitianPair_self, ← hA] at h
  apply Complex.ofReal_injective
  rw [h, EuclideanSpace.norm_sq_eq, sumNormSq, sumNormSq]
  simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]

/-- The line of the minors of a family and a line orthogonal to it. -/
def consLine (hBL : B.IsOrthogonalLine L) :
    X.LineField (EuclideanSpace ℂ (Fin (k + 1) → Y)) where
  vec σ z := WithLp.toLp 2 (minorWedge (B.vec σ z) (L.vec σ z).ofLp)
  contDiff_vec σ := PiLp.contDiff_toLp.comp <| contDiff_pi.2 fun f => by
    simp only [minorWedge_apply]
    exact ContDiff.sum fun j _ => (contDiff_const.mul
      ((contDiff_piLp 2).1 (L.contDiff_vec σ) (f j))).mul
        (contDiff_pi.1 ((B.contDiff_vec σ).restrict_scalars ℝ) _)
  ne_zero σ z h := by
    have h1 := sumNormSq_minorWedge_vec hBL σ z
    rw [show minorWedge (B.vec σ z) (L.vec σ z).ofLp = 0 from congrArg WithLp.ofLp h] at h1
    refine mul_ne_zero (mul_ne_zero ?_ (sumNormSq_pos (B.ne_zero σ z)).ne')
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ z))) (h1.symm.trans (by simp [sumNormSq]))
    positivity
  exists_factor σ τ z hz := by
    obtain ⟨a, ha, -, hea⟩ := B.exists_factor hz
    obtain ⟨b, hb, heb⟩ := L.exists_factor σ τ z hz
    refine ⟨fun y => a y * b y, ha.mul hb, ?_⟩
    filter_upwards [hea, heb] with y hy hy'
    simp only [Function.comp_apply] at hy hy' ⊢
    rw [hy, hy', map_smul, WithLp.ofLp_smul, LinearMap.smul_apply, map_smul, smul_smul,
      ← WithLp.toLp_smul]

theorem curvature_consLine (hBL : B.IsOrthogonalLine L) :
    (consLine hBL).curvature = B.curvature + L.curvature := by
  funext σ z
  have hpot : ContDiffAt ℝ 2 (fun y => Real.log (sumNormSq (B.vec σ y))) z :=
    contDiffAt_potential ((B.contDiffAt_two σ z).restrict_scalars ℝ) (B.ne_zero σ z)
  have hL := L.contDiffAt_logNormSq_two σ z
  have h : (consLine hBL).logNormSq σ = fun y =>
      (Real.log (sumNormSq (B.vec σ y)) + L.logNormSq σ y) +
        (Complex.ofReal (Real.log (k + 1))).re := by
    funext y
    have h1 : ‖(consLine hBL).vec σ y‖ ^ 2 =
        (k + 1) * sumNormSq (B.vec σ y) * ‖L.vec σ y‖ ^ 2 := by
      rw [← sumNormSq_minorWedge_vec hBL, EuclideanSpace.norm_sq_eq, sumNormSq]
      simp [consLine, Complex.normSq_eq_norm_sq]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hB := (sumNormSq_pos (B.ne_zero σ y)).ne'
    rw [LineField.logNormSq, h1, Real.log_mul (mul_ne_zero hk hB)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ y))), Real.log_mul hk hB,
      Complex.ofReal_re, LineField.logNormSq]
    ring
  rw [LineField.curvature, h, ddForm_add (hpot.add hL) contDiffAt_const, ddForm_add hpot hL,
    ddForm_re_comp (g := fun _ => Complex.ofReal (Real.log (k + 1))) contDiffAt_const, add_zero]
  rfl

end ChartAtlas.LineFamily

end HodgeRiemann
