import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The volume of a cusp

A rectangle times the half-line of heights above `h` has measure its area divided by `2 h²`.
-/

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace Canon.UpperHalfSpace3

/-- The points over the rectangle `[a, b] × [c, d]` at height at least `h`. -/
def cuspBox (a b c d h : ℝ) : Set UpperHalfSpace3 :=
  {p | p.base.re ∈ Icc a b ∧ p.base.im ∈ Icc c d ∧ h ≤ p.height}

theorem isClosed_cuspBox (a b c d h : ℝ) : IsClosed (cuspBox a b c d h) :=
  (isClosed_Icc.preimage ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
    continuous_toEuclidean)).inter ((isClosed_Icc.preimage ((EuclideanSpace.proj
      (1 : Fin 3)).continuous.comp continuous_toEuclidean)).inter
    (isClosed_le continuous_const continuous_height))

theorem setLIntegral_Ici_inv_cube {h : ℝ} (hh : 0 < h) :
    ∫⁻ t in Ici h, ENNReal.ofReal (t ^ 3)⁻¹ = ENNReal.ofReal (2 * h ^ 2)⁻¹ := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hcongr : ∀ t ∈ Ioi h, ENNReal.ofReal (t ^ 3)⁻¹ = ENNReal.ofReal (t ^ (-3 : ℝ)) :=
    fun t ht => by
      rw [rpow_neg (hh.trans ht).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hh)
      ((ae_restrict_iff' measurableSet_Ioi).2
        (.of_forall fun t ht => rpow_nonneg (hh.trans ht).le _)),
    integral_Ioi_rpow_of_lt (by norm_num) hh]
  congr 1
  norm_num [rpow_neg hh.le, rpow_two]
  field_simp

theorem hyperbolicMeasure_cuspBox {a b c d h : ℝ} (hh : 0 < h) :
    hyperbolicMeasure (cuspBox a b c d h) =
      ENNReal.ofReal (2 * h ^ 2)⁻¹ * (ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c)) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have himage : toEuclidean '' cuspBox a b c d h =
      (fun v => e (WithLp.ofLp v)) ⁻¹' (Ici h ×ˢ Icc ![a, c] ![b, d]) := by
    ext v
    constructor
    · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, toEuclidean, Pi.le_def,
        Fin.forall_fin_two, Fin.removeNth, Fin.succAbove, h0.1, h0.2, h1.1, h1.2, h2]
    · intro hv
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Pi.le_def,
        Fin.forall_fin_two, Fin.removeNth, Fin.succAbove] at hv
      refine ⟨⟨⟨v 0, v 1⟩, v 2, hh.trans_le hv.1⟩,
        ⟨⟨hv.2.1.1, hv.2.2.1⟩, ⟨hv.2.1.2, hv.2.2.2⟩, hv.1⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
  have hmp : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 3) => e (WithLp.ofLp v))
      volume (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (PiLp.volume_preserving_ofLp _)
  rw [hyperbolicMeasure_apply (isClosed_cuspBox a b c d h).measurableSet, himage]
  refine (hmp.setLIntegral_comp_preimage (measurableSet_Ici.prod measurableSet_Icc)
    (f := fun x : ℝ × (Fin 2 → ℝ) => ENNReal.ofReal (x.1 ^ 3)⁻¹) (by fun_prop)).trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    show (fun x : ℝ × (Fin 2 → ℝ) => ENNReal.ofReal (x.1 ^ 3)⁻¹) =
      fun x => ENNReal.ofReal (x.1 ^ 3)⁻¹ * 1 from funext fun _ => (mul_one _).symm,
    lintegral_prod_mul (f := fun t : ℝ => ENNReal.ofReal (t ^ 3)⁻¹)
      (g := fun _ : Fin 2 → ℝ => (1 : ℝ≥0∞)) (by fun_prop) aemeasurable_const,
    setLIntegral_Ici_inv_cube hh,
    setLIntegral_one, Real.volume_Icc_pi, Fin.prod_univ_two]
  rfl

end Canon.UpperHalfSpace3
