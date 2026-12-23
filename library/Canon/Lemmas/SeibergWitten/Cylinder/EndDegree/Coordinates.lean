/-
Integrals over unit cubes of coordinates.
-/
import Canon.Lemmas.Manifold.CoordinateMapIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Integrals over cubes of coordinates

Over the unit cube the derivative along one side of a function which grows by a constant from
face to face, times a function of another coordinate, integrates to the constant times the integral
of that function.

## Main results

* `SeibergWitten.Cylinder.setIntegral_cube_fderiv_mul`: the integral over the cube.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Module Set

noncomputable section

namespace SeibergWitten.Cylinder

/-- The half-open unit cube. -/
def cube (n : ℕ) : Set (Fin n → ℝ) :=
  univ.pi fun _ => Ico 0 1

theorem measurableSet_cube (n : ℕ) : MeasurableSet (cube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cube (n : ℕ) : volume (cube n) = 1 := by
  simp [cube, volume_pi, Measure.pi_pi]

/-- The integral over a cube, first along one side. -/
theorem setIntegral_cube_succ {n : ℕ} (i : Fin (n + 1)) {h : (Fin (n + 1) → ℝ) → ℝ}
    (hh : Continuous h) :
    ∫ x in cube (n + 1), h x = ∫ z in cube n, ∫ s in (0)..1, h (i.insertNth s z) := by
  set p := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm p
  have hpre : p.symm ⁻¹' cube (n + 1) = Ico (0 : ℝ) 1 ×ˢ cube n := by
    ext q
    simp only [mem_preimage, cube, mem_univ_pi, mem_prod]
    rw [i.forall_iff_succAbove]
    simp [p, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hsymm : ∀ q : ℝ × (Fin n → ℝ), p.symm q = i.insertNth q.1 q.2 := fun q => rfl
  have hcont : Continuous fun q : ℝ × (Fin n → ℝ) => h (i.insertNth q.1 q.2) :=
    hh.comp (Continuous.finInsertNth (A := fun _ => ℝ) i continuous_fst continuous_snd)
  rw [← hp.setIntegral_preimage_emb p.symm.measurableEmbedding h, hpre]
  simp only [hsymm]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show ∫ s in Ico (0 : ℝ) 1, _ = _
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)) :
        IntegrableOn _ (Icc (0 : ℝ) 1 ×ˢ univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) volume).mono_set ?_
    exact prod_mono Ico_subset_Icc_self (pi_mono fun _ _ => Ico_subset_Icc_self)

/-- **The integral over the cube** of a derivative along a side times a function of the last
coordinate. -/
theorem setIntegral_cube_fderiv_mul {F : (Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) {v : ℝ → ℝ}
    (hv : Continuous v) {i : Fin 3} (hi : i ≠ 2) {m : ℝ}
    (hm : ∀ x, F (x + Pi.single i 1) = F x + m) :
    ∫ x in cube 3, fderiv ℝ F x (Pi.single i 1) * v (x 2) = m * ∫ t in (0)..1, v t := by
  have hd : Continuous fun x => fderiv ℝ F x (Pi.single i 1) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [setIntegral_cube_succ i (h := fun x => fderiv ℝ F x (Pi.single i 1) * v (x 2))
    (hd.mul (hv.comp (continuous_apply 2)))]
  have hlast : ∀ (s : ℝ) (z : Fin 2 → ℝ), (i.insertNth s z : Fin 3 → ℝ) 2 = z 1 := fun s z => by
    have h2 : i.succAbove 1 = 2 := by fin_cases i <;> simp at hi ⊢
    rw [← h2, Fin.insertNth_apply_succAbove]
  have hline : ∀ (s : ℝ) (z : Fin 2 → ℝ),
      (i.insertNth s z : Fin 3 → ℝ) = i.insertNth 0 z + s • Pi.single i 1 := fun s z => by
    funext l
    rcases i.eq_self_or_eq_succAbove l with rfl | ⟨l, rfl⟩
    · simp
    · simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  have hinner : ∀ z : Fin 2 → ℝ,
      ∫ s in (0)..1, fderiv ℝ F (i.insertNth s z) (Pi.single i 1) *
        v ((i.insertNth s z : Fin 3 → ℝ) 2) = m * v (z 1) := fun z => by
    simp only [hlast]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    set x₀ : Fin 3 → ℝ := i.insertNth 0 z
    have hder : ∀ s : ℝ, HasDerivAt (fun r => F (x₀ + r • Pi.single i 1))
        (fderiv ℝ F (i.insertNth s z) (Pi.single i 1)) s := fun s => by
      rw [hline s z]
      have hl : HasDerivAt (fun r : ℝ => x₀ + r • (Pi.single i 1 : Fin 3 → ℝ))
          (Pi.single i 1) s := by
        have h1 := ((hasDerivAt_id' s).smul_const (Pi.single i 1 : Fin 3 → ℝ)).const_add x₀
        rwa [one_smul] at h1
      exact ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (((hd.comp (Continuous.finInsertNth (A := fun _ => ℝ) i continuous_id continuous_const)).intervalIntegrable) _ _),
      one_smul, zero_smul, add_zero, hm]
    ring
  simp only [hinner]
  rw [setIntegral_cube_succ 1 (h := fun z : Fin 2 → ℝ => m * v (z 1))
    (continuous_const.mul (hv.comp (continuous_apply 1)))]
  simp [Fin.insertNth_apply_same, intervalIntegral.integral_const_mul, volume_cube,
    Measure.real]

end SeibergWitten.Cylinder
