/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.AlcoveOrigin
import Canon.Lemmas.RootSystem.Comark
import Canon.Lemmas.RootSystem.Walls.AlcoveWeights
import Canon.Lemmas.RootSystem.Walls.Basic
import Canon.Lemmas.RootSystem.Walls.ClosedAlcove
import Canon.Lemmas.RootSystem.Walls.Reflection
import Canon.Lemmas.RootSystem.Walls.Unique
import Mathlib.Logic.Relation

/-!
# The walls of the alcove at a level

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` an integer, the level.  The walls of
the alcove are indexed by `Option I`: the wall of a simple root, `none` for the wall of the
highest root at `ℓ`.  For a set `P` of walls this file studies the orbit of a weight under the
reflections in the walls of `P`.

* `Verlinde.AlcoveComplex.distance_wallMap`: the change of the distance from a point under a
  reflection.
* `Verlinde.AlcoveComplex.rank_lt_rank_wallMap`: a reflection away from the alcove increases the
  rank, the squared distance from a point of the open alcove.
* `Verlinde.AlcoveComplex.finite_orbit`: for a proper set of walls the orbits are finite.
* `Verlinde.AlcoveComplex.eq_or_rank_lt`: the point of an orbit that is not on the alcove's side
  of any wall of `P` is the only point of largest rank.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The root of a wall of the alcove, pointing into the alcove. -/
def wallRoot : Option I → I → ℤ
  | some i => Pi.single i 1
  | none => -C.highestRoot

/-- The affine function of a wall of the alcove at level `ℓ`, positive on the open alcove. -/
def wallValue (ℓ : ℤ) : Option I → (I → ℤ) → ℤ
  | some i, y => y i
  | none, y => ℓ - C.corootPairing C.highestRoot y

/-- The reflection in a wall of the alcove at level `ℓ`. -/
def wallMap (ℓ : ℤ) (i : Option I) (y : I → ℤ) : I → ℤ :=
  y - wallValue C ℓ i y • C.toWeight (wallRoot C i)

/-- The orbit of a weight under the reflections in a set of walls. -/
def orbit (ℓ : ℤ) (P : Finset (Option I)) (y : I → ℤ) : Set (I → ℤ) :=
  {z | Relation.ReflTransGen (fun a b => ∃ i ∈ P, b = wallMap C ℓ i a) y z}

/-- The squared distance of `L • y` from `ℓ • q`, both points of level `L * ℓ`. -/
def distance (ℓ L : ℤ) (q y : I → ℤ) : ℤ :=
  C.scaledWeightForm (L • y - ℓ • q) (L • y - ℓ • q)

/-- The rank of a weight: its squared distance from the point of the open alcove on the line
of `ρ`. -/
def rank (ℓ : ℤ) (y : I → ℤ) : ℕ :=
  (distance C ℓ C.dualCoxeterNumber C.rho y).toNat

variable {C} (hC : C.IsSimple)

include hC

omit [DecidableEq I] in
/-- The highest root of a simple datum is a root. -/
theorem highestRoot_mem : C.highestRoot ∈ C.roots :=
  (hC.1.isGreatest_highestRoot hC.2.1).1

/-- The root of a wall is a root. -/
theorem wallRoot_mem (i : Option I) : wallRoot C i ∈ C.roots := by
  cases i with
  | some i => exact C.single_mem_roots i
  | none => exact neg_mem_roots (highestRoot_mem hC)

/-- The function of a wall is affine in the weight, with the coroot of its root as linear
part. -/
theorem two_mul_form_wallRoot (L ℓ : ℤ) (a b : ℤ) (h : a * ℓ = b * L) (i : Option I)
    (y q : I → ℤ) :
    2 * C.form (wallRoot C i) (a • y - b • q) =
      (a * wallValue C ℓ i y - b * wallValue C L i q) * C.rootNorm (wallRoot C i) := by
  rw [form_sub_right, form_smul_right, form_smul_right]
  cases i with
  | some i =>
    simp only [wallRoot, wallValue, form_single_left, rootNorm_single]
    ring
  | none =>
    have hy := C.corootPairing_mul_rootNorm (highestRoot_mem hC) y
    have hq := C.corootPairing_mul_rootNorm (highestRoot_mem hC) q
    simp only [wallRoot, wallValue, form_neg_left, rootNorm_neg]
    linear_combination a * hy - b * hq - C.rootNorm C.highestRoot * h

/-- The reflection in a wall changes the sign of its function. -/
theorem wallValue_wallMap (ℓ : ℤ) (i : Option I) (y : I → ℤ) :
    wallValue C ℓ i (wallMap C ℓ i y) = -wallValue C ℓ i y := by
  have h := two_mul_form_wallRoot hC ℓ ℓ 1 1 rfl i (wallMap C ℓ i y) y
  simp only [one_smul, one_mul] at h
  rw [wallMap, sub_right_comm, sub_self, zero_sub, form_neg_right, form_smul_right] at h
  have hpos := C.rootNorm_pos_of_mem_roots (wallRoot_mem hC i)
  change 2 * -(_ * C.rootNorm (wallRoot C i)) = _ at h
  refine mul_right_cancel₀ hpos.ne' ?_
  rw [← wallMap] at h
  linarith

/-- The reflection in a wall is an involution. -/
theorem wallMap_wallMap (ℓ : ℤ) (i : Option I) (y : I → ℤ) :
    wallMap C ℓ i (wallMap C ℓ i y) = y := by
  rw [wallMap, wallValue_wallMap hC, wallMap, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- The change of the distance from `q` under the reflection in a wall. -/
theorem distance_wallMap (ℓ L : ℤ) (q : I → ℤ) (i : Option I) (y : I → ℤ) :
    distance C ℓ L q (wallMap C ℓ i y) = distance C ℓ L q y +
      C.index * C.rootNorm (wallRoot C i) * (ℓ * L * (wallValue C L i q * wallValue C ℓ i y)) := by
  have h : L • wallMap C ℓ i y - ℓ • q =
      (L • y - ℓ • q) - (L * wallValue C ℓ i y) • C.toWeight (wallRoot C i) := by
    rw [wallMap, smul_sub, smul_smul]
    abel
  have hlin := two_mul_form_wallRoot hC L ℓ L ℓ (mul_comm L ℓ) i y q
  rw [distance, distance, h, scaledWeightForm_sub_smul_toWeight]
  linear_combination (-(C.index * (L * wallValue C ℓ i y))) * hlin

/-- A reflection in a wall through `q` keeps the distance from `q`. -/
theorem distance_eq_of_mem_orbit (ℓ L : ℤ) (q : I → ℤ) {P : Finset (Option I)}
    (hq : ∀ i ∈ P, wallValue C L i q = 0) {y z : I → ℤ} (hz : z ∈ orbit C ℓ P y) :
    distance C ℓ L q z = distance C ℓ L q y := by
  induction hz with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨i, hi, rfl⟩ := h
    rw [distance_wallMap hC, hq i hi, ih]
    ring

omit [DecidableEq I] hC in
/-- The function of a wall at `ρ` and the dual Coxeter number is one. -/
theorem wallValue_rho (i : Option I) : wallValue C C.dualCoxeterNumber i C.rho = 1 := by
  cases i with
  | some i => rfl
  | none =>
    have h := C.corootPairing_highestRoot_nonneg (x := C.rho) fun _ => zero_le_one
    simp only [wallValue, dualCoxeterNumber, Nat.cast_add, Nat.cast_one,
      Int.toNat_of_nonneg h]
    ring

/-- A reflection away from the alcove increases the rank. -/
theorem rank_lt_rank_wallMap {ℓ : ℤ} (hℓ : 0 < ℓ) (i : Option I) {y : I → ℤ}
    (hy : 0 < wallValue C ℓ i y) : rank C ℓ y < rank C ℓ (wallMap C ℓ i y) := by
  have h0 : 0 ≤ distance C ℓ C.dualCoxeterNumber C.rho y := scaledWeightForm_self_nonneg hC.1 _
  have hh : (0 : ℤ) < C.dualCoxeterNumber := by
    rw [dualCoxeterNumber]
    positivity
  have hpos : 0 < C.index * C.rootNorm (wallRoot C i) *
      (ℓ * (C.dualCoxeterNumber : ℤ) * (1 * wallValue C ℓ i y)) :=
    mul_pos (mul_pos (C.index_pos hC.1) (C.rootNorm_pos_of_mem_roots (wallRoot_mem hC i)))
      (mul_pos (mul_pos hℓ hh) (mul_pos one_pos hy))
  rw [rank, rank, distance_wallMap hC, wallValue_rho]
  omega

/-- The weights at bounded distance from a point are finite in number. -/
theorem finite_setOf_distance_le (ℓ : ℤ) {L : ℤ} (hL : L ≠ 0) (q : I → ℤ) (N : ℤ) :
    {y | distance C ℓ L q y ≤ N}.Finite := by
  let f : (I → ℤ) → I → ℤ := fun y => C.cartan.adjugate.mulVec (L • y - ℓ • q)
  have hw : ∀ y, C.toWeight (f y) = C.index • (L • y - ℓ • q) := by
    intro y
    rw [toWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, index, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hidx := C.index_pos hC.1
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : C.index • (L • a - ℓ • q) = C.index • (L • b - ℓ • q) := by
      rw [← hw, ← hw, hab]
    exact smul_right_injective _ hL (sub_left_injective (smul_right_injective _ hidx.ne' h1))
  refine ((hC.1.finite_setOf_rootNorm_le_const (C.index * N)).preimage hf.injOn).subset
    fun y hy => ?_
  have h1 := C.scaledWeightForm_toWeight_left (f y) (L • y - ℓ • q)
  rw [hw, scaledWeightForm_smul_left] at h1
  have h2 : C.form (f y) (L • y - ℓ • q) = distance C ℓ L q y :=
    mul_left_cancel₀ hidx.ne' h1.symm
  show C.rootNorm (f y) ≤ C.index * N
  rw [rootNorm, hw, form_smul_right, h2]
  exact mul_le_mul_of_nonneg_left hy hidx.le

omit [DecidableEq I] in
/-- The comarks of a simple datum are positive. -/
theorem comark_pos' [DecidableEq I] (i : I) : (0 : ℤ) < C.comark i := by
  exact_mod_cast C.comark_pos (hC.1.exists_isGreatest_roots hC.2.1) i

/-- A proper set of walls has a point of positive level on exactly its walls. -/
theorem exists_point_on_walls {P : Finset (Option I)} (hP : P ≠ Finset.univ) :
    ∃ (L : ℤ) (q : I → ℤ), 0 < L ∧
      ∀ i, wallValue C L i q = if i ∈ P then 0 else 1 := by
  let q : I → ℤ := fun i => if some i ∈ P then 0 else 1
  refine ⟨C.corootPairing C.highestRoot q + if none ∈ P then 0 else 1, q, ?_, fun i => ?_⟩
  · have hq0 : ∀ i, 0 ≤ q i := fun i => by
      simp only [q]
      split_ifs <;> decide
    have h0 := C.corootPairing_highestRoot_nonneg (x := q) hq0
    by_cases hnone : none ∈ P
    · obtain ⟨m, hm⟩ : ∃ m, m ∉ P := by
        by_contra h
        exact hP (Finset.eq_univ_iff_forall.mpr fun i => by_contra fun hi => h ⟨i, hi⟩)
      rw [if_pos hnone, add_zero]
      cases m with
      | none => exact absurd hnone hm
      | some m =>
        rw [corootPairing_highestRoot_eq_sum_comark]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum
          (fun i _ => mul_nonneg (Int.natCast_nonneg (C.comark i)) (hq0 i)) (Finset.mem_univ m))
        simp only [q, if_neg hm, mul_one]
        exact comark_pos' hC m
    · rw [if_neg hnone]
      omega
  · cases i with
    | some i => rfl
    | none => simp only [wallValue, add_sub_cancel_left]

omit hC in
/-- No weight is on the outer side of all walls of the alcove at a positive level. -/
theorem exists_wallValue_pos {ℓ : ℤ} (hℓ : 0 < ℓ) (y : I → ℤ) :
    ∃ i, 0 < wallValue C ℓ i y := by
  by_contra! h
  have h1 := h none
  simp only [wallValue, corootPairing_highestRoot_eq_sum_comark] at h1
  have h2 : ∑ i, (C.comark i : ℤ) * y i ≤ 0 := Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h (some i))
  omega

/-- For a proper set of walls the orbits are finite. -/
theorem finite_orbit (ℓ : ℤ) {P : Finset (Option I)} (hP : P ≠ Finset.univ) (y : I → ℤ) :
    (orbit C ℓ P y).Finite := by
  obtain ⟨L, q, hL, hq⟩ := exists_point_on_walls hC hP
  exact (finite_setOf_distance_le hC ℓ hL.ne' q (distance C ℓ L q y)).subset fun z hz =>
    (distance_eq_of_mem_orbit hC ℓ L q (fun i hi => by rw [hq, if_pos hi]) hz).le

/-- The reflection in a wall of the alcove at level `ℓ` is a map of the linkage at `ℓ` times the
lacing number. -/
theorem wallMap_mem_linkageMaps (ℓ : ℕ) (i : Option I) :
    wallMap C (ℓ : ℤ) i ∈ C.linkageMaps (C.lacingNumber * ℓ) := by
  cases i with
  | some i =>
    have h : wallMap C (ℓ : ℤ) (some i) = C.wallReflection (Pi.single i 1) 0 := by
      funext y
      rw [wallReflection, sub_zero, corootPairing_single_left]
      rfl
    rw [h]
    exact wallReflection_mem_linkageMaps (C.single_mem_roots i) (by simp)
  | none =>
    have h : wallMap C (ℓ : ℤ) none = C.wallReflection C.highestRoot ℓ := by
      funext y
      rw [wallReflection, wallMap, wallRoot, toWeight_neg]
      simp only [wallValue, smul_neg, ← neg_smul, neg_sub]
    rw [h]
    refine wallReflection_mem_linkageMaps (highestRoot_mem hC) ⟨1, ?_⟩
    rw [hC.rootNorm_highestRoot, Nat.cast_mul]
    ring

/-- Two points of an orbit, reflected in a point of the walls of the orbit, are linked. -/
theorem exists_linkageMaps_of_mem_orbit (ℓ L : ℤ) (q : I → ℤ) (A : ℤ) (m : ℕ)
    (hm : (m : ℤ) = A * L - ℓ) {P : Finset (Option I)} (hq : ∀ i ∈ P, wallValue C L i q = 0)
    {y z : I → ℤ} (hz : z ∈ orbit C ℓ P y) :
    ∃ g ∈ C.linkageMaps (C.lacingNumber * m), g (A • q - y) = A • q - z := by
  induction hz with
  | refl => exact ⟨_, id_mem_linkageMaps, rfl⟩
  | @tail a b _ h ih =>
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨g, hg, hgy⟩ := ih
    refine ⟨fun v => wallMap C (m : ℤ) i (g v),
      comp_mem_linkageMaps (wallMap_mem_linkageMaps hC m i) hg, ?_⟩
    have hv : wallValue C (m : ℤ) i (A • q - a) = -wallValue C ℓ i a := by
      have hlin : wallValue C (m : ℤ) i (A • q - a) =
          A * wallValue C L i q - wallValue C ℓ i a := by
        cases i with
        | some i => simp [wallValue]
        | none =>
          have hadd := C.corootPairing_highestRoot_eq_sum_comark
          simp only [wallValue, hadd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
            Finset.sum_sub_distrib, hm, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun i _ => mul_left_comm (C.comark i : ℤ) A (q i)]
          ring
      rw [hlin, hq i hi, mul_zero, zero_sub]
    simp only [hgy]
    rw [wallMap, hv, neg_smul, wallMap]
    abel

/-- An orbit has at most one point that is not on the alcove's side of any of its walls. -/
theorem eq_of_wallValue_nonpos {ℓ : ℤ} {P : Finset (Option I)} (hP : P ≠ Finset.univ)
    {y z : I → ℤ} (hy : ∀ i ∈ P, wallValue C ℓ i y ≤ 0) (hz : ∀ i ∈ P, wallValue C ℓ i z ≤ 0)
    (hyz : z ∈ orbit C ℓ P y) : z = y := by
  obtain ⟨L, q, hL, hq⟩ := exists_point_on_walls hC hP
  obtain ⟨A, hA0, hAy, hAz, hAm⟩ : ∃ A : ℤ, 0 ≤ A ∧ (∀ i, wallValue C ℓ i y ≤ A) ∧
      (∀ i, wallValue C ℓ i z ≤ A) ∧ (C.dualCoxeterNumber : ℤ) ≤ A * L - ℓ := by
    refine ⟨(C.dualCoxeterNumber : ℤ) + |ℓ| + ∑ i, |wallValue C ℓ i y| +
      ∑ i, |wallValue C ℓ i z|, by positivity, fun i => ?_, fun i => ?_, ?_⟩
    · have h1 := Finset.single_le_sum (f := fun i => |wallValue C ℓ i y|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := le_abs_self (wallValue C ℓ i y)
      have h3 : 0 ≤ ∑ i, |wallValue C ℓ i z| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h4 := abs_nonneg ℓ
      linarith
    · have h1 := Finset.single_le_sum (f := fun i => |wallValue C ℓ i z|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := le_abs_self (wallValue C ℓ i z)
      have h3 : 0 ≤ ∑ i, |wallValue C ℓ i y| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h4 := abs_nonneg ℓ
      linarith
    · have h3 : 0 ≤ ∑ i, |wallValue C ℓ i y| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h5 : 0 ≤ ∑ i, |wallValue C ℓ i z| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h4 := le_abs_self ℓ
      have h6 := abs_nonneg ℓ
      nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = A * L - ℓ :=
    ⟨(A * L - ℓ).toNat, Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) hAm)⟩
  have hind := hC.2.1.lacingNumber_pos
  have hhm : C.dualCoxeterNumber ≤ m := by exact_mod_cast hm ▸ hAm
  have h0 : (0 : I → ℤ) ∈ C.alcove (C.lacingNumber * m) :=
    hC.zero_mem_alcove (fun h => absurd (dvd_mul_right _ _) h)
      (fun _ => by rwa [Nat.mul_div_cancel_left _ hind])
  have hclosed : ∀ v : I → ℤ, (∀ i, wallValue C ℓ i v ≤ A) →
      (∀ i ∈ P, wallValue C ℓ i v ≤ 0) →
      C.NotSeparatedAt (C.lacingNumber * m) 0 (A • q - v - C.rho) := by
    intro v hvA hvP
    have hb : ∀ i, 0 ≤ A * wallValue C L i q - wallValue C ℓ i v := by
      intro i
      rw [hq]
      split_ifs with hi
      · linarith [hvP i hi]
      · linarith [hvA i]
    refine hC.notSeparatedAt_of_mem_alcove h0 (fun i => ?_) ?_
    · have := hb (some i)
      simp only [wallValue] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rho]
      linarith
    · rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hind, sub_add_cancel, hm]
      have := hb none
      simp only [wallValue] at this
      have hsub : C.corootPairing C.highestRoot (A • q - v) =
          A * C.corootPairing C.highestRoot q - C.corootPairing C.highestRoot v := by
        simp only [C.corootPairing_highestRoot_eq_sum_comark, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [hsub]
      linarith
  obtain ⟨g, hg, hgy⟩ :=
    exists_linkageMaps_of_mem_orbit hC ℓ L q A m hm (fun i hi => by rw [hq, if_pos hi]) hyz
  have hlink : C.IsLinkedAt (C.lacingNumber * m) (A • q - y - C.rho) (A • q - z - C.rho) :=
    isLinkedAt_iff_exists_mem_linkageMaps.mpr
      ⟨g, hg, by rw [dotAction, sub_add_cancel, hgy]⟩
  have h := hC.eq_of_notSeparatedAt_of_isLinkedAt C h0 (hC.isRegularAt_of_mem_alcove C h0)
    (hclosed y hAy hy) (hclosed z hAz hz) hlink
  exact sub_right_injective (sub_left_injective h)

/-- In a finite orbit the point that is not on the alcove's side of any of its walls has the
largest rank, and is the only such point. -/
theorem eq_or_rank_lt {ℓ : ℤ} (hℓ : 0 < ℓ) {P : Finset (Option I)} {y : I → ℤ}
    (hy : ∀ i ∈ P, wallValue C ℓ i y ≤ 0) {z : I → ℤ} (hz : z ∈ orbit C ℓ P y) :
    z = y ∨ rank C ℓ z < rank C ℓ y := by
  have hP : P ≠ Finset.univ := by
    rintro rfl
    obtain ⟨i, hi⟩ := exists_wallValue_pos hℓ y
    exact absurd (hy i (Finset.mem_univ i)) (not_le.mpr hi)
  have hfin := finite_orbit hC ℓ hP y
  have hmax : ∀ w ∈ orbit C ℓ P y, (∀ v ∈ orbit C ℓ P y, rank C ℓ v ≤ rank C ℓ w) → w = y := by
    intro w hw hle
    refine eq_of_wallValue_nonpos hC hP hy (fun i hi => ?_) hw
    by_contra! hpos
    exact absurd (hle _ (Relation.ReflTransGen.tail hw ⟨i, hi, rfl⟩))
      (not_le.mpr (rank_lt_rank_wallMap hC hℓ i hpos))
  obtain ⟨w, hw, hle⟩ := Set.exists_max_image _ (rank C ℓ) hfin ⟨y, Relation.ReflTransGen.refl⟩
  obtain rfl := hmax w hw hle
  rcases lt_or_ge (rank C ℓ z) (rank C ℓ w) with h | h
  · exact Or.inr h
  · exact Or.inl (hmax z hz fun v hv => (hle v hv).trans h)

/-- The orbit is preserved by the reflections in its walls. -/
theorem wallMap_mem_orbit_iff (ℓ : ℤ) {P : Finset (Option I)} {i : Option I} (hi : i ∈ P)
    {y z : I → ℤ} : wallMap C ℓ i z ∈ orbit C ℓ P y ↔ z ∈ orbit C ℓ P y :=
  ⟨fun h => Relation.ReflTransGen.tail h ⟨i, hi, (wallMap_wallMap hC ℓ i z).symm⟩,
    fun h => Relation.ReflTransGen.tail h ⟨i, hi, rfl⟩⟩

end Verlinde.AlcoveComplex
