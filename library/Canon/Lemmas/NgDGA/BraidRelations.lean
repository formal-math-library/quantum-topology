import Canon.Lemmas.NgDGA.Swap
import Mathlib.Tactic.NoncommRing

/-!
# The twists of crossings satisfy the braid relations

The twist of a crossing is inverse to the twist with the two strands exchanged; twists of
disjoint crossings commute and twists of overlapping crossings satisfy the braid relation.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The value of a crossing on the crossed pair. -/
theorem swapVal_pq {p q : ι} (hpq : p ≠ q) (h : p ≠ q) :
    swapVal R hpq ⟨(p, q), h⟩ = -FreeAlgebra.ι R (⟨(q, p), h.symm⟩ : OffDiag ι) := by
  simp [swapVal]

/-- The value of a crossing on the crossed pair in reverse order. -/
theorem swapVal_qp {p q : ι} (hpq : p ≠ q) (h : q ≠ p) :
    swapVal R hpq ⟨(q, p), h⟩ = -FreeAlgebra.ι R (⟨(p, q), h.symm⟩ : OffDiag ι) := by
  simp [swapVal]

/-- The value of a crossing on a cord that leaves `p`. -/
theorem swapVal_left_p {p q j : ι} (hpq : p ≠ q) (h : p ≠ j) (hj : q ≠ j) :
    swapVal R hpq ⟨(p, j), h⟩ = FreeAlgebra.ι R (⟨(q, j), hj⟩ : OffDiag ι) -
      FreeAlgebra.ι R (⟨(q, p), hpq.symm⟩ : OffDiag ι) *
        FreeAlgebra.ι R (⟨(p, j), h⟩ : OffDiag ι) := by
  simp [swapVal, hj.symm, hpq, Equiv.swap_apply_of_ne_of_ne h.symm hj.symm]

/-- The value of a crossing on a cord that leaves `q`. -/
theorem swapVal_left_q {p q j : ι} (hpq : p ≠ q) (h : q ≠ j) (hj : p ≠ j) :
    swapVal R hpq ⟨(q, j), h⟩ = FreeAlgebra.ι R (⟨(p, j), hj⟩ : OffDiag ι) := by
  simp [swapVal, hj.symm, hpq.symm, Equiv.swap_apply_of_ne_of_ne hj.symm h.symm]

/-- The value of a crossing on a cord that ends at `p`. -/
theorem swapVal_right_p {p q i : ι} (hpq : p ≠ q) (h : i ≠ p) (hi : i ≠ q) :
    swapVal R hpq ⟨(i, p), h⟩ = FreeAlgebra.ι R (⟨(i, q), hi⟩ : OffDiag ι) -
      FreeAlgebra.ι R (⟨(i, p), h⟩ : OffDiag ι) *
        FreeAlgebra.ι R (⟨(p, q), hpq⟩ : OffDiag ι) := by
  simp [swapVal, h, hi, Equiv.swap_apply_of_ne_of_ne h hi]

/-- The value of a crossing on a cord that ends at `q`. -/
theorem swapVal_right_q {p q i : ι} (hpq : p ≠ q) (h : i ≠ q) (hi : i ≠ p) :
    swapVal R hpq ⟨(i, q), h⟩ = FreeAlgebra.ι R (⟨(i, p), hi⟩ : OffDiag ι) := by
  simp [swapVal, h, hi, hpq.symm, Equiv.swap_apply_of_ne_of_ne hi h]

/-- The value of a crossing on a cord away from it. -/
theorem swapVal_away {p q i j : ι} (hpq : p ≠ q) (h : i ≠ j) (hip : i ≠ p) (hiq : i ≠ q)
    (hjp : j ≠ p) (hjq : j ≠ q) :
    swapVal R hpq ⟨(i, j), h⟩ = FreeAlgebra.ι R (⟨(i, j), h⟩ : OffDiag ι) := by
  simp [swapVal, hip, hiq, hjp, Equiv.swap_apply_of_ne_of_ne hip hiq,
    Equiv.swap_apply_of_ne_of_ne hjp hjq]

variable [Fintype ι]

/-- A swap matrix is inverse to the swap matrix with the negated entry at the other corner. -/
theorem swapMat_neg_mul_swapMat {S : Type*} [Ring S] {p q : ι} (hpq : p ≠ q) (x : S) :
    swapMat q p (-x) * swapMat p q x = 1 := by
  ext i j
  rw [swapMat_mul_apply]
  by_cases hip : i = p
  · subst hip
    simp [swapMat, hpq, hpq.symm, Matrix.one_apply, eq_comm]
  · by_cases hiq : i = q
    · subst hiq
      by_cases hjp : j = p
      · subst hjp
        simp [swapMat, hpq, hpq.symm, Equiv.swap_apply_left]
      · simp [swapMat, hpq.symm, hjp, Matrix.one_apply, eq_comm]
    · simp [swapMat, hip, hiq, Matrix.one_apply, eq_comm, Equiv.swap_apply_of_ne_of_ne hip hiq,
        Equiv.swap_apply_of_ne_of_ne hiq hip]

/-- The mirror of `swapMat_neg_mul_swapMat`. -/
theorem swapMat_mul_swapMat_neg {S : Type*} [Ring S] {p q : ι} (hpq : p ≠ q) (x : S) :
    swapMat p q x * swapMat q p (-x) = 1 := by
  simpa using swapMat_neg_mul_swapMat hpq.symm (-x)

/-- The twist of a crossing composed with the twist of the reversed crossing is trivial. -/
theorem swapTwist_mul_symm {p q : ι} (hpq : p ≠ q) :
    swapTwist R hpq * swapTwist R hpq.symm = 1 := by
  refine Twist.ext ?_ ?_ ?_
  · ext ⟨⟨i, j⟩, hij⟩
    simp only [Twist.mul_φ, Twist.one_φ, AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
      swapTwist, FreeAlgebra.lift_ι_apply]
    by_cases hip : i = p
    · subst hip
      by_cases hjq : j = q
      · subst hjq; simp [swapVal_qp]
      · simp [swapVal_left_q hpq.symm hij (Ne.symm hjq),
          swapVal_left_q hpq (Ne.symm hjq) hij]
    · by_cases hiq : i = q
      · subst hiq
        by_cases hjp : j = p
        · subst hjp; simp [swapVal_pq]
        · simp [swapVal_left_p hpq.symm hij (Ne.symm hjp), swapVal_left_p hpq (Ne.symm hjp) hij,
            swapVal_pq hpq hpq, swapVal_left_q hpq hij (Ne.symm hjp)]
      · by_cases hjp : j = p
        · subst hjp
          simp [swapVal_right_q hpq.symm hij hiq, swapVal_right_q hpq hiq hij]
        · by_cases hjq : j = q
          · subst hjq
            simp [swapVal_right_p hpq.symm hij hip, swapVal_right_p hpq hip hij,
              swapVal_qp hpq hpq.symm, swapVal_right_q hpq hij hip]
          · simp [swapVal_away hpq.symm hij hiq hip hjq hjp,
              swapVal_away hpq hij hip hiq hjp hjq]
  · simp only [Twist.mul_L, Twist.one_L, swapTwist, swapMat_map, FreeAlgebra.lift_ι_apply,
      swapVal_pq hpq hpq]
    exact swapMat_neg_mul_swapMat hpq _
  · simp only [Twist.mul_R', Twist.one_R', swapTwist, swapMat_map, FreeAlgebra.lift_ι_apply,
      swapVal_qp hpq hpq.symm]
    exact swapMat_mul_swapMat_neg hpq _

/-- The twist of a crossing as a unit. -/
noncomputable def swapUnit (R : Type*) [CommRing R] {p q : ι} (hpq : p ≠ q) : (Twist R ι)ˣ where
  val := swapTwist R hpq
  inv := swapTwist R hpq.symm
  val_inv := swapTwist_mul_symm hpq
  inv_val := swapTwist_mul_symm hpq.symm

/-- Swap matrices of disjoint crossings commute. -/
theorem swapMat_comm {S : Type*} [Ring S] {p q r s : ι} (hpq : p ≠ q) (hrs : r ≠ s)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (a b : S) :
    swapMat p q a * swapMat r s b = swapMat r s b * swapMat p q a := by
  ext i j
  simp only [swapMat_mul_apply]
  by_cases hip : i = p
  · subst hip
    simp [swapMat, hpr, hqr,
      Equiv.swap_apply_of_ne_of_ne hpr hps, Equiv.swap_apply_of_ne_of_ne hqr hqs]
  · by_cases hir : i = r
    · subst hir
      simp [swapMat, hip, hps.symm,
        Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm,
        Equiv.swap_apply_of_ne_of_ne hps.symm hqs.symm]
    · by_cases hiq : i = q
      · subst hiq
        simp [swapMat, hip, hir, hpr, Equiv.swap_apply_of_ne_of_ne hqr hqs,
          Equiv.swap_apply_of_ne_of_ne hpr hps]
      · by_cases his : i = s
        · subst his
          simp [swapMat, hip, hir, hpr.symm,
            Equiv.swap_apply_of_ne_of_ne hip hiq, Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm]
        · simp [swapMat, hip, hir, Equiv.swap_apply_of_ne_of_ne hip hiq,
            Equiv.swap_apply_of_ne_of_ne hir his]

/-- The braid relation between two swap matrices. -/
theorem swapMat_braid {S : Type*} [Ring S] {p q r : ι} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (a b c : S) : swapMat p q a * swapMat q r b * swapMat p q c =
      swapMat q r c * swapMat p q (b - a * c) * swapMat q r a := by
  ext i j
  simp only [Matrix.mul_assoc, swapMat_mul_apply]
  by_cases hip : i = p
  · subst hip
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hpq hpr,
      hpq, hpq.symm, if_true, if_false, sub_zero]
    simp only [swapMat, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hpq hpr, Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm,
      hpq, hpq.symm, hpr.symm, true_and, false_and, if_false, sub_zero]
    by_cases hjp : j = i <;> by_cases hjq : j = q <;> by_cases hjr : j = r <;>
      simp_all
    noncomm_ring
  · by_cases hiq : i = q
    · subst hiq
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hpq hpr, Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm,
        hpq, hpq.symm, hpr.symm, if_true, if_false, sub_zero]
      simp only [swapMat, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hpq hpr,
        hpq, hqr.symm, true_and, false_and, if_false, sub_zero]
      by_cases hjp : j = p <;> by_cases hjq : j = i <;> by_cases hjr : j = r <;>
        simp_all
    · by_cases hir : i = r
      · subst hir
        simp [swapMat, Equiv.swap_apply_of_ne_of_ne hip hiq,
          Equiv.swap_apply_of_ne_of_ne hpq hpr, hpr.symm, hpq, hpq.symm, hqr.symm]
      · simp [swapMat, Equiv.swap_apply_of_ne_of_ne hip hiq,
          Equiv.swap_apply_of_ne_of_ne hiq hir, hip, hiq]

/-- The weight with all off-diagonal entries one, which every crossing respects. -/
def Weight.unit (R : Type*) [CommRing R] (ι : Type*) : Weight R ι :=
  ⟨fun _ _ => 1, fun _ _ => 1, 2, 2⟩

/-- Every crossing is valid for the weight with all entries one. -/
theorem swapTwist_isValid_unit {p q : ι} (hpq : p ≠ q) :
    (swapTwist R hpq).IsValid (Weight.unit R ι) :=
  swapTwist_isValid hpq ⟨one_add_one_eq_two, fun _ _ _ _ _ => rfl⟩
    ⟨one_add_one_eq_two, fun _ _ _ _ _ => rfl⟩

/-- A twist that is valid for the weight with all entries one is determined by its matrices. -/
theorem Twist.ext_of_isValid_unit {g h : Twist R ι} (hg : g.IsValid (Weight.unit R ι))
    (hh : h.IsValid (Weight.unit R ι)) (hL : g.L = h.L) (hR : g.R' = h.R') : g = h := by
  refine Twist.ext ?_ hL hR
  ext ⟨⟨i, j⟩, hij⟩
  have := congrFun (congrFun (hg.mapA.trans (by rw [hL, hR, ← hh.mapA] :
    g.L * (Weight.unit R ι).mA * g.R' = (Weight.unit R ι).mA.map h.φ)) i) j
  simpa [Weight.mA, Weight.unit, weighted_ne _ _ _ hij] using this

/-- The twists of two overlapping crossings satisfy the braid relation. -/
theorem swapTwist_braid {p q r : ι} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    swapTwist R hpq * swapTwist R hqr * swapTwist R hpq =
      swapTwist R hqr * swapTwist R hpq * swapTwist R hqr := by
  have h1 := swapTwist_isValid_unit (R := R) hpq
  have h2 := swapTwist_isValid_unit (R := R) hqr
  refine Twist.ext_of_isValid_unit ((h1.mul h2).mul h1) ((h2.mul h1).mul h2) ?_ ?_
  · simp only [Twist.mul_L, Twist.mul_φ, swapTwist, swapMat_map, AlgHom.comp_apply,
      FreeAlgebra.lift_ι_apply, ← Matrix.mul_assoc, swapVal_qp hpq hpq.symm,
      swapVal_right_q hpq hqr.symm hpr.symm, swapVal_left_p hqr hpq.symm hpr.symm,
      swapVal_right_p hpq hpr.symm hqr.symm, swapVal_left_q hqr hpr.symm hpq.symm, map_sub,
      map_mul]
    convert swapMat_braid hpq hqr hpr _ _ _ using 4 <;> noncomm_ring
  · simp only [Twist.mul_R', Twist.mul_φ, swapTwist, swapMat_map, AlgHom.comp_apply,
      FreeAlgebra.lift_ι_apply, swapVal_left_q hpq hqr hpr,
      swapVal_right_p hqr hpq hpr, swapVal_left_p hpq hpr hqr, swapVal_pq hpq hpq, map_sub,
      map_mul, swapVal_right_q hqr hpr hpq]
    convert swapMat_braid hpq hqr hpr _ _ _ using 4 <;> noncomm_ring

/-- The twists of two disjoint crossings commute. -/
theorem swapTwist_comm {p q r s : ι} (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) :
    swapTwist R hpq * swapTwist R hrs = swapTwist R hrs * swapTwist R hpq := by
  have h1 := swapTwist_isValid_unit (R := R) hpq
  have h2 := swapTwist_isValid_unit (R := R) hrs
  refine Twist.ext_of_isValid_unit (h1.mul h2) (h2.mul h1) ?_ ?_
  · simp only [Twist.mul_L, swapTwist, swapMat_map, FreeAlgebra.lift_ι_apply,
      swapVal_away hpq hrs.symm hps.symm hqs.symm hpr.symm hqr.symm,
      swapVal_away hrs hpq.symm hqr hqs hpr hps]
    exact swapMat_comm hrs hpq hpr.symm hqr.symm hps.symm hqs.symm _ _
  · simp only [Twist.mul_R', swapTwist, swapMat_map, FreeAlgebra.lift_ι_apply,
      swapVal_away hpq hrs hpr.symm hqr.symm hps.symm hqs.symm,
      swapVal_away hrs hpq hpr hps hqr hqs]
    exact swapMat_comm hpq hrs hpr hps hqr hqs _ _

end NgDGA
