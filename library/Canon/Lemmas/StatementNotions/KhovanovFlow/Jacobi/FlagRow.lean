/-
An orthonormal basis for every point of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Interior
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.UnitCoordinate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# An orthonormal basis for every point of a permutohedron

The rows that are made of the normalised coordinates of `StatementNotions.KhovanovFlow.unitCoord`
depend smoothly on the point of the permutohedron, boundary included. In the interior they are the
orthonormal polynomials of a measure, so by continuity they are orthonormal everywhere and the
matrix of `lam` in this basis is tridiagonal.

## Main definitions

* `StatementNotions.KhovanovFlow.smoothDomain lam S`: an open set on which the rows are smooth.

## Main results

* `StatementNotions.KhovanovFlow.contDiffOn_row`: the rows are smooth.
* `StatementNotions.KhovanovFlow.sum_row_unitCoord`: the rows are orthonormal.
* `StatementNotions.KhovanovFlow.jacobi_unitCoord_eq_zero`: the matrix is tridiagonal.
* `StatementNotions.KhovanovFlow.jacobi_unitCoord_succ`: its entries next to the diagonal.
-/

open Finset
open scoped ContDiff Topology

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] {lam p q : ι → ℝ} {B S T U : Finset ι} {c : ι} {i j : ℕ}

section Smooth

variable [Fintype ι]

omit [LinearOrder ι] in
theorem contDiff_slack (T : Finset ι) : ContDiff ℝ ∞ fun p : ι → ℝ => slack p T := by
  unfold slack
  fun_prop

omit [LinearOrder ι] in
theorem contDiff_weight (lam : ι → ℝ) (S : Finset ι) (c : ι) :
    ContDiff ℝ ∞ fun p : ι → ℝ => weight lam S p c := by
  have h (t : ι) : ContDiff ℝ ∞ fun p : ι → ℝ => step (p c - p t) :=
    contDiff_step.comp (by fun_prop)
  unfold weight
  fun_prop

theorem contDiff_flagCoord (lam : ι → ℝ) (S U : Finset ι) :
    ContDiff ℝ ∞ fun p : ι → ℝ => flagCoord lam S p U := by
  have h (T : Finset ι) : ContDiff ℝ ∞ fun p : ι → ℝ => ramp (slack p T) :=
    contDiff_ramp.comp (contDiff_slack T)
  have h' := contDiff_weight lam S
  unfold flagCoord plucker
  refine ContDiff.mul (ContDiff.mul ?_ contDiff_const) ?_
  · exact contDiff_prod fun c _ => h' c
  · exact contDiff_prod fun T _ => (h T).pow _

/-- The rows are smooth on this open set, which contains the permutohedron on `S`. -/
def smoothDomain (lam : ι → ℝ) (S : Finset ι) : Set (ι → ℝ) :=
  {p | ∀ i ≤ S.card, 0 < degreeNorm (flagCoord lam S p) S i}

theorem isOpen_smoothDomain (lam : ι → ℝ) (S : Finset ι) : IsOpen (smoothDomain lam S) := by
  have h (i : ℕ) : Continuous fun p => degreeNorm (flagCoord lam S p) S i :=
    (continuous_finsetSum _ fun U _ => (contDiff_flagCoord lam S U).continuous.pow 2).sqrt
  have h' : smoothDomain lam S =
      ⋂ i ∈ Set.Iic S.card, {p | 0 < degreeNorm (flagCoord lam S p) S i} := by
    ext p
    simp [smoothDomain]
  rw [h']
  exact (Set.finite_Iic _).isOpen_biInter fun i _ => isOpen_lt continuous_const (h i)

theorem IsPermutohedral.smoothDomain_mem_nhds (hp : IsPermutohedral p S)
    (hlam : StrictMonoOn lam S) : smoothDomain lam S ∈ 𝓝 p :=
  (isOpen_smoothDomain lam S).mem_nhds fun _ hi => degreeNorm_flagCoord_pos hlam hp hi

/-- A function that is smooth on the open set is smooth near every point of the permutohedron. -/
theorem IsPermutohedral.eventually_contDiffAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : (ι → ℝ) → G} (hp : IsPermutohedral p S) (hlam : StrictMonoOn lam S)
    (hf : ContDiffOn ℝ ∞ f (smoothDomain lam S)) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q :=
  (eventually_mem_nhds_iff.mpr (hp.smoothDomain_mem_nhds hlam)).mono fun _ hq => hf.contDiffAt hq

theorem contDiffOn_degreeNorm (hi : i ≤ S.card) :
    ContDiffOn ℝ ∞ (fun p => degreeNorm (flagCoord lam S p) S i) (smoothDomain lam S) := by
  refine ContDiffOn.sqrt (ContDiffOn.sum fun U _ => (contDiff_flagCoord lam S U).contDiffOn.pow 2)
    fun p hp => (Real.sqrt_pos.mp (hp i hi)).ne'

theorem contDiffOn_unitCoord (hU : U ⊆ S) :
    ContDiffOn ℝ ∞ (fun p => unitCoord lam S p U) (smoothDomain lam S) :=
  (contDiff_flagCoord lam S U).contDiffOn.div (contDiffOn_degreeNorm (card_le_card hU))
    fun _ hp => (hp _ (card_le_card hU)).ne'

theorem contDiffOn_row (hc : c ∈ S) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun p => row (unitCoord lam S p) S i c) (smoothDomain lam S) := by
  refine ContDiffOn.sum fun U hU => contDiffOn_const.mul ?_
  have h := (mem_powersetCard.mp hU).1.trans (erase_subset c S)
  exact (contDiffOn_unitCoord h).mul (contDiffOn_unitCoord (insert_subset hc h))

theorem contDiffAt_degreeNorm (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hi : i ≤ S.card) : ContDiffAt ℝ ∞ (fun p => degreeNorm (flagCoord lam S p) S i) p :=
  (contDiffOn_degreeNorm hi).contDiffAt (hp.smoothDomain_mem_nhds hlam)

theorem contDiffAt_row (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S) (hc : c ∈ S) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun p => row (unitCoord lam S p) S i c) p :=
  (contDiffOn_row hc i).contDiffAt (hp.smoothDomain_mem_nhds hlam)

theorem contDiffAt_jacobi (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S) (i j : ℕ) :
    ContDiffAt ℝ ∞ (fun p => jacobi lam (unitCoord lam S p) S i j) p :=
  ContDiffAt.sum fun _ hc => contDiffAt_const.mul
    ((contDiffAt_row hlam hp hc i).mul (contDiffAt_row hlam hp hc j))

end Smooth

section Interior

/-- The weights of a flag with the same normalised coordinates, for a point in the interior. -/
noncomputable def interiorWeight (lam : ι → ℝ) (S : Finset ι) (p : ι → ℝ) (c : ι) : ℝ :=
  (∏ T ∈ S.powerset with T.Nonempty, if c ∈ T then 1 else ramp (slack p T)) * weight lam S p c

/-- The factor by which the two kinds of coordinates differ in degree `i`. -/
noncomputable def slackFactor (S : Finset ι) (p : ι → ℝ) (i : ℕ) : ℝ :=
  ∏ T ∈ S.powerset with T.Nonempty, ramp (slack p T) ^ (i - T.card)

theorem plucker_interiorWeight (U : Finset ι) : plucker lam (interiorWeight lam S p) U =
    slackFactor S p U.card * flagCoord lam S p U := by
  unfold interiorWeight
  rw [plucker_mul, prod_comm, flagCoord, slackFactor, ← prod_filter_mul_prod_filter_not S.powerset
    Finset.Nonempty fun T => ramp (slack p T) ^ min (U \ T).card (T \ U).card]
  have h₁ : ∏ T ∈ S.powerset with ¬ T.Nonempty, ramp (slack p T) ^ min (U \ T).card (T \ U).card = 1
      :=
    prod_eq_one fun T hT => by simp [not_nonempty_iff_eq_empty.mp (mem_filter.mp hT).2]
  have h₂ : ∏ T ∈ S.powerset with T.Nonempty, ∏ c ∈ U, (if c ∈ T then 1 else ramp (slack p T)) =
      (∏ T ∈ S.powerset with T.Nonempty, ramp (slack p T) ^ (U.card - T.card)) *
        ∏ T ∈ S.powerset with T.Nonempty, ramp (slack p T) ^ min (U \ T).card (T \ U).card := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun T _ => ?_
    rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_add, filter_notMem_eq_sdiff]
    congr 1
    have := card_sdiff_add_card_inter U T
    have := card_sdiff_add_card_inter T U
    rw [inter_comm T U] at this
    omega
  rw [h₁, h₂]
  ring

theorem interiorWeight_pos (hp : ∀ T ⊂ S, T.Nonempty → 0 < slack p T) (hc : c ∈ S) :
    0 < interiorWeight lam S p c := by
  refine mul_pos (prod_pos fun T hT => ?_) weight_pos
  split_ifs with h
  · exact one_pos
  · exact ramp_pos (hp T (ssubset_of_subset_of_ne (mem_powerset.mp (mem_filter.mp hT).1)
      fun h' => h (h' ▸ hc)) (mem_filter.mp hT).2)

theorem degreeNorm_interiorWeight (hp : IsInterior p S) :
    degreeNorm (plucker lam (interiorWeight lam S p)) S i =
      slackFactor S p i * degreeNorm (flagCoord lam S p) S i := by
  have h : 0 ≤ slackFactor S p i := prod_nonneg fun T hT => pow_nonneg (ramp_nonneg
    (hp.slack_nonneg T (mem_powerset.mp (mem_filter.mp hT).1))) _
  rw [degreeNorm, degreeNorm, ← Real.sqrt_sq h, ← Real.sqrt_mul (sq_nonneg _), mul_sum]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [plucker_interiorWeight, (mem_powersetCard.mp hU).2, mul_pow]

omit [LinearOrder ι] in
theorem slackFactor_pos (hp : IsInterior p S) (hi : i ≤ S.card) : 0 < slackFactor S p i := by
  refine prod_pos fun T hT => ?_
  rw [mem_filter, mem_powerset] at hT
  rcases eq_or_ne T S with rfl | h
  · rw [Nat.sub_eq_zero_of_le hi, pow_zero]
    exact one_pos
  · exact pow_pos (ramp_pos (hp.slack_pos T (ssubset_of_subset_of_ne hT.1 h) hT.2)) _

theorem unitCoord_eq_normalized (hp : IsInterior p S) (hU : U ⊆ S) : unitCoord lam S p U =
    normalized (plucker lam (interiorWeight lam S p)) S U := by
  rw [unitCoord, normalized, normalized, degreeNorm_interiorWeight hp, plucker_interiorWeight,
    mul_div_mul_left _ _ (slackFactor_pos hp (card_le_card hU)).ne']

theorem row_unitCoord_eq (hp : IsInterior p S) (hc : c ∈ S) : row (unitCoord lam S p) S i c =
    row (normalized (plucker lam (interiorWeight lam S p)) S) S i c := by
  refine sum_congr rfl fun U hU => ?_
  have h := (mem_powersetCard.mp hU).1.trans (erase_subset c S)
  rw [unitCoord_eq_normalized hp h, unitCoord_eq_normalized hp (insert_subset hc h)]

omit [LinearOrder ι] in
theorem slackFactor_mul_slackFactor :
    slackFactor S p i * slackFactor S p (i + 2) =
      (∏ T ∈ S.powersetCard (i + 1), ramp (slack p T)) * slackFactor S p (i + 1) ^ 2 := by
  have h : ∏ T ∈ S.powersetCard (i + 1), ramp (slack p T) =
      ∏ T ∈ S.powerset with T.Nonempty, if T.card = i + 1 then ramp (slack p T) else 1 := by
    rw [← prod_filter, filter_filter]
    refine prod_congr ?_ fun _ _ => rfl
    ext T
    rw [mem_powersetCard, mem_filter, mem_powerset, ← card_pos]
    exact and_congr_right fun _ => ⟨fun h => ⟨by omega, h⟩, And.right⟩
  rw [h, slackFactor, slackFactor, slackFactor, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun T _ => ?_
  split_ifs with h
  · rw [← pow_add, ← pow_mul, ← pow_succ']
    congr 1
    omega
  · rw [one_mul, ← pow_add, ← pow_mul]
    congr 1
    omega

end Interior

section Closure

variable [Fintype ι] (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
include hlam hp

/-- The rows are orthonormal. -/
theorem sum_row_unitCoord (hi : i < S.card) (hj : j < S.card) :
    ∑ c ∈ S, row (unitCoord lam S p) S i c * row (unitCoord lam S p) S j c =
      if i = j then 1 else 0 := by
  refine hp.eq_of_isInterior (f := fun p => ∑ c ∈ S, row (unitCoord lam S p) S i c *
    row (unitCoord lam S p) S j c) (g := fun _ => if i = j then 1 else 0) ?_ continuousAt_const
    fun q hq => ?_
  · exact (ContDiffAt.sum fun c hc =>
      (contDiffAt_row hlam hp hc i).mul (contDiffAt_row hlam hp hc j)).continuousAt
  · rw [← sum_row_mul_row hlam (fun c hc => interiorWeight_pos hq.slack_pos hc) hi hj]
    exact sum_congr rfl fun c hc => by rw [row_unitCoord_eq hq hc, row_unitCoord_eq hq hc]

/-- The matrix is tridiagonal. -/
theorem jacobi_unitCoord_eq_zero (hij : i + 2 ≤ j) (hj : j < S.card) :
    jacobi lam (unitCoord lam S p) S i j = 0 := by
  refine hp.eq_of_isInterior (f := fun p => jacobi lam (unitCoord lam S p) S i j)
    (g := fun _ => 0) (contDiffAt_jacobi hlam hp i j).continuousAt continuousAt_const fun q hq => ?_
  rw [← jacobi_eq_zero hlam (fun c hc => interiorWeight_pos hq.slack_pos hc) hj hij]
  exact sum_congr rfl fun c hc => by rw [row_unitCoord_eq hq hc, row_unitCoord_eq hq hc]

/-- The entries next to the diagonal. -/
theorem jacobi_unitCoord_succ (hi : i + 1 < S.card) : jacobi lam (unitCoord lam S p) S i (i + 1) =
    (∏ T ∈ S.powersetCard (i + 1), ramp (slack p T)) * (degreeNorm (flagCoord lam S p) S i *
      degreeNorm (flagCoord lam S p) S (i + 2) / degreeNorm (flagCoord lam S p) S (i + 1) ^ 2) := by
  refine hp.eq_of_isInterior (f := fun p => jacobi lam (unitCoord lam S p) S i (i + 1))
    (g := fun p => (∏ T ∈ S.powersetCard (i + 1), ramp (slack p T)) *
      (degreeNorm (flagCoord lam S p) S i * degreeNorm (flagCoord lam S p) S (i + 2) /
        degreeNorm (flagCoord lam S p) S (i + 1) ^ 2))
    (contDiffAt_jacobi hlam hp i (i + 1)).continuousAt ?_ fun q hq => ?_
  · have h {i : ℕ} (hi : i ≤ S.card) := contDiffAt_degreeNorm hlam hp hi
    have h' (T : Finset ι) : ContDiff ℝ ∞ fun p : ι → ℝ => ramp (slack p T) :=
      contDiff_ramp.comp (contDiff_slack T)
    refine (ContDiffAt.mul (contDiffAt_prod fun T _ => (h' T).contDiffAt) (((h (by omega)).mul
      (h (by omega))).div ((h (by omega)).pow 2) ?_)).continuousAt
    exact pow_ne_zero 2 (degreeNorm_flagCoord_pos hlam hp (by omega)).ne'
  · have h : jacobi lam (unitCoord lam S q) S i (i + 1) =
        jacobi lam (normalized (plucker lam (interiorWeight lam S q)) S) S i (i + 1) :=
      sum_congr rfl fun c hc => by rw [row_unitCoord_eq hq hc, row_unitCoord_eq hq hc]
    have h₁ := (slackFactor_pos hq (i := i + 1) (by omega)).ne'
    have h₂ := slackFactor_mul_slackFactor (p := q) (S := S) (i := i)
    rw [h, jacobi_succ hlam (fun c hc => interiorWeight_pos hq.slack_pos hc) hi,
      degreeNorm_interiorWeight hq, degreeNorm_interiorWeight hq, degreeNorm_interiorWeight hq,
      mul_mul_mul_comm, h₂, mul_pow, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2
          h₁)]

end Closure

end StatementNotions.KhovanovFlow
