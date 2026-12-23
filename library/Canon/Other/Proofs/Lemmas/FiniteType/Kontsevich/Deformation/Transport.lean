import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentODE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Fin.Tuple

/-!
# Iterated integrals and integrals over the simplex of decreasing levels
-/

noncomputable section

open Set MeasureTheory

namespace Canon.Kontsevich

/-- The iterated integral of a tuple of functions from `t₀` to `t`, the first function outermost. -/
def iterIntegral (t₀ : ℝ) : ∀ {k : ℕ}, (Fin k → ℝ → ℂ) → ℝ → ℂ
  | 0, _, _ => 1
  | _ + 1, g, t => ∫ x in t₀..t, g 0 x * iterIntegral t₀ (Fin.tail g) x

/-- The strictly decreasing tuples below a level. -/
def belowSimplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) := {x | StrictAnti x ∧ ∀ j, x j < t}

/-- The tuples below a level form a measurable set. -/
theorem measurableSet_belowSimplex (k : ℕ) (t : ℝ) : MeasurableSet (belowSimplex k t) := by
  have h : belowSimplex k t = (⋂ (i : Fin k) (j : Fin k) (_ : i < j), {x | x j < x i}) ∩
      ⋂ j : Fin k, {x | x j < t} := by
    ext x
    simp [belowSimplex, StrictAnti]
  rw [h]
  exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).inter
      (.iInter fun j => measurableSet_lt (measurable_pi_apply j) measurable_const)

/-- A tuple is below `t` iff its first entry is, and the others are below the first. -/
theorem cons_mem_belowSimplex {k : ℕ} {t y : ℝ} {z : Fin k → ℝ} :
    (Fin.cons y z : Fin (k + 1) → ℝ) ∈ belowSimplex (k + 1) t ↔
      y < t ∧ z ∈ belowSimplex k y := by
  simp only [belowSimplex, mem_ofPred_eq, StrictAnti]
  refine ⟨fun h => ⟨h.2 0, fun i j hij => h.1 (Fin.succ_lt_succ_iff.2 hij),
    fun j => h.1 (Fin.succ_pos j)⟩, fun ⟨hy, hz, hzy⟩ => ⟨fun i j hij => ?_, fun j => ?_⟩⟩
  · induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      induction i using Fin.cases with
      | zero => simpa using hzy j
      | succ i => simpa using hz (Fin.succ_lt_succ_iff.1 hij)
  · induction j using Fin.cases with
    | zero => simpa using hy
    | succ j => simpa using (hzy j).trans hy

/-- The integral of a product of functions of the separate levels, each vanishing up to `t₀`,
over the decreasing tuples below `t` is the iterated integral. -/
theorem setIntegral_belowSimplex {t₀ : ℝ} : ∀ {k : ℕ} (g : Fin k → ℝ → ℂ),
    (∀ j, Integrable (g j)) → (∀ j, ∀ x ≤ t₀, g j x = 0) → ∀ t,
      ∫ x in belowSimplex k t, ∏ j, g j (x j) = iterIntegral t₀ g t
  | 0, g, _, _, t => by
    have h : belowSimplex 0 t = univ := eq_univ_of_forall fun x =>
      ⟨fun i => i.elim0, fun i => i.elim0⟩
    simp [h, iterIntegral, measureReal_def, volume_pi]
  | k + 1, g, hg, h0, t => by
    have hprod : Integrable fun x : Fin (k + 1) → ℝ => ∏ j, g j (x j) :=
      Integrable.fintype_prod hg
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    rw [← integral_indicator (measurableSet_belowSimplex _ t), ← hmp.integral_comp'
      (g := (belowSimplex (k + 1) t).indicator fun x => ∏ j, g j (x j))]
    have hcongr : ∀ p : ℝ × (Fin k → ℝ),
        (belowSimplex (k + 1) t).indicator (fun x => ∏ j, g j (x j))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm p) =
        (Iio t).indicator (fun y => g 0 y) p.1 *
          (belowSimplex k p.1).indicator (fun z => ∏ j, Fin.tail g j (z j)) p.2 := by
      rintro ⟨y, z⟩
      have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (y, z) =
          Fin.cons y z := by
        ext j
        induction j using Fin.cases <;> simp [MeasurableEquiv.piFinSuccAbove]
      rw [e]
      by_cases h : y < t ∧ z ∈ belowSimplex k y
      · rw [indicator_of_mem (cons_mem_belowSimplex.2 h), indicator_of_mem (mem_Iio.2 h.1),
          indicator_of_mem h.2, Fin.prod_univ_succ]
        simp [Fin.tail]
      · rw [indicator_of_notMem (mt cons_mem_belowSimplex.1 h)]
        rcases not_and_or.1 h with h | h <;> simp [h]
    simp only [hcongr]
    have hint : Integrable (fun p : ℝ × (Fin k → ℝ) => (Iio t).indicator (fun y => g 0 y) p.1 *
          (belowSimplex k p.1).indicator (fun z => ∏ j, Fin.tail g j (z j)) p.2)
        (volume.prod volume) := by
      have := hmp.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurableEmbedding
        (g := (belowSimplex (k + 1) t).indicator fun x => ∏ j, g j (x j)) |>.2
          (hprod.indicator (measurableSet_belowSimplex _ t))
      exact this.congr (.of_forall hcongr)
    rw [Measure.volume_eq_prod, integral_prod _ hint, iterIntegral]
    calc ∫ y, ∫ z, (Iio t).indicator (fun y => g 0 y) y *
          (belowSimplex k y).indicator (fun z => ∏ j, Fin.tail g j (z j)) z
        = ∫ y in Iio t, g 0 y * iterIntegral t₀ (Fin.tail g) y := by
          rw [← integral_indicator measurableSet_Iio]
          refine integral_congr_ae (.of_forall fun y => ?_)
          simp only [integral_const_mul, integral_indicator (measurableSet_belowSimplex k y),
            setIntegral_belowSimplex (Fin.tail g) (fun j => hg _) (fun j => h0 _) y]
          by_cases hy : y < t <;> simp [hy]
      _ = _ := by
          rw [← integral_Iic_eq_integral_Iio]
          rcases le_total t₀ t with ht | ht
          · rw [intervalIntegral.integral_of_le ht]
            refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
              Ioc_subset_Iic_self fun y hy => ?_)
            have : y ≤ t₀ := not_lt.1 fun h => hy.2 ⟨h, hy.1⟩
            simp [h0 0 y this]
          · rw [intervalIntegral.integral_of_ge ht, setIntegral_eq_zero_of_forall_eq_zero,
              setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
            · exact fun y hy => by simp [h0 0 y hy.2]
            · exact fun y hy => by simp [h0 0 y (hy.trans ht)]

/-- An iterated integral of integrable functions is continuous in its upper limit. -/
theorem continuous_iterIntegral (t₀ : ℝ) : ∀ {k : ℕ} (g : Fin k → ℝ → ℂ), (∀ j, Integrable (g j)) →
    Continuous (iterIntegral t₀ g)
  | 0, _, _ => continuous_const
  | _ + 1, g, hg => intervalIntegral.continuous_primitive (fun _ _ =>
      (hg 0).intervalIntegrable.mul_continuousOn
        (continuous_iterIntegral t₀ (Fin.tail g) fun _ => hg _).continuousOn) t₀

/-- The terms of the Picard series of `∑ l, f l • a l` are the sums over words of iterated
integrals times products. -/
theorem picard_eq_sum_words {L 𝔸 : Type*} [Fintype L] [DecidableEq L] [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {f : L → ℝ → ℂ} (hf : ∀ l, Integrable (f l))
    (a : L → 𝔸) (t₀ : ℝ) : ∀ (k : ℕ) (t : ℝ),
      NilpotentODE.picard (fun u => ∑ l, f l u • a l) t₀ k t =
        ∑ c : Fin k → L, iterIntegral t₀ (fun j => f (c j)) t •
          (List.ofFn fun j => a (c j)).prod
  | 0, t => by simp [NilpotentODE.picard, iterIntegral]
  | k + 1, t => by
    have hint : ∀ (l : L) (c : Fin k → L), IntervalIntegrable
        (fun u => f l u * iterIntegral t₀ (fun j => f (c j)) u) volume t₀ t := fun l c =>
      (hf l).intervalIntegrable.mul_continuousOn
        (continuous_iterIntegral t₀ _ fun j => hf _).continuousOn
    have hpt : ∀ u, (∑ l, f l u • a l) * NilpotentODE.picard (fun u => ∑ l, f l u • a l) t₀ k u =
        ∑ p : L × (Fin k → L), (f p.1 u * iterIntegral t₀ (fun j => f (p.2 j)) u) •
          (a p.1 * (List.ofFn fun j => a (p.2 j)).prod) := fun u => by
      rw [picard_eq_sum_words hf a t₀ k u, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
      rw [smul_mul_smul_comm]
    simp only [NilpotentODE.picard, hpt]
    have hterm : ∀ p : L × (Fin k → L), IntervalIntegrable (fun u =>
        (f p.1 u * iterIntegral t₀ (fun j => f (p.2 j)) u) •
          (a p.1 * (List.ofFn fun j => a (p.2 j)).prod)) volume t₀ t :=
      fun p => ⟨(hint p.1 p.2).1.smul_const _, (hint p.1 p.2).2.smul_const _⟩
    rw [intervalIntegral.integral_finsetSum fun p _ => hterm p,
      ← (Fin.consEquiv fun _ : Fin (k + 1) => L).sum_comp
        fun c => iterIntegral t₀ (fun j => f (c j)) t • (List.ofFn fun j => a (c j)).prod]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_smul_const]
    simp [iterIntegral, List.ofFn_succ, Fin.consEquiv, Fin.tail_def]

end Canon.Kontsevich
