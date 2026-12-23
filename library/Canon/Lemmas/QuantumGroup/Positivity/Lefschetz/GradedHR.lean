/-
Hard Lefschetz and Hodge–Riemann for the graded space of a weight filtration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Limit
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The graded space at a boundary class

For a nef class `c` and a class `l` of the open cone the operator `N = c T ^ 2 + l` of the graded
space of the weight filtration of `c` satisfies hard Lefschetz and Hodge–Riemann.  The proofs here
are the inductive step: they use the same statements for `C c` and `C l`.

* `HodgeRiemann.gradedOperator`: the operator `N`.
* `HodgeRiemann.HasGradedHL`, `HodgeRiemann.HasGradedHR`: the two properties.
* `HodgeRiemann.IsWeightDatum.hasGradedHL`, `HodgeRiemann.IsWeightDatum.hasGradedHR`: the steps.
-/

namespace HodgeRiemann

open AddMonoidAlgebra (single)
open Filter Topology

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The operator `c T ^ 2 + l` on the graded space. -/
noncomputable def gradedOperator (c l : A) : AddMonoidAlgebra A ℤ := single 2 c + single 0 l

/-- Hard Lefschetz on the graded space of the weight filtration of `c` relative to `C`. -/
def HasGradedHL (L : LefschetzAlgebra A) (K : Set A) (C c : A) (e : ℕ) : Prop :=
  ∀ l ∈ K, ∀ n q, 2 * n + q = e → ∀ v ∈ gradedClasses L C c n,
    gradedOperator c l ^ q * v ∈ negligibleClasses L C c (q + n) →
      v ∈ negligibleClasses L C c n

/-- Hodge–Riemann on the graded space of the weight filtration of `c` relative to `C`. -/
def HasGradedHR (L : LefschetzAlgebra A) (K : Set A) (C c : A) (e : ℕ) : Prop :=
  ∀ l ∈ K, ∀ n q, 2 * n + q = e → ∀ v ∈ gradedClasses L C c n,
    gradedOperator c l ^ (q + 1) * v ∈ negligibleClasses L C c (q + 1 + n) →
      0 ≤ (-1) ^ n * gradedDeg L C (gradedOperator c l ^ q * v * v) ∧
        (gradedDeg L C (gradedOperator c l ^ q * v * v) = 0 → v ∈ negligibleClasses L C c n)

variable {L : LefschetzAlgebra A} {C c l x : A} {K : Set A} {e k n : ℕ} {y : ℤ}
  {P u v w : AddMonoidAlgebra A ℤ}

/-- A quadratic function without constant term that is never negative has no linear term. -/
theorem eq_zero_of_quadratic_nonneg {a b : ℝ} (h : ∀ s : ℝ, 0 ≤ s * a + s * s * b) : a = 0 := by
  have hd := discrim_le_zero (a := b) (b := a) (c := 0) fun s => by linarith [h s]
  simp only [discrim, mul_zero, sub_zero] at hd
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hd (sq_nonneg a))

theorem mem_weightPiece_of_pow_mul_eq_zero (hx : x ∈ L.gr n) (h : C * c ^ k * x = 0)
    (hy : y ≤ 1 - k) : x ∈ weightPiece L C c y n := by
  refine ⟨hx, mem_weightFiltration_of_pow_apply_eq_zero (k := k) ?_ hy⟩
  rw [mulRangeEnd_pow_toMulRange]
  exact Subtype.ext (by simpa [mul_assoc] using h)

theorem IsWeightDatum.mul_class (hd : IsWeightDatum L C c (e + 1)) (hl : l ∈ L.gr 1) :
    IsWeightDatum L (C * l) c e := by
  refine ⟨by have := hd.le_dim; omega, ?_, hd.class_mem⟩
  rw [show L.dim - e = L.dim - (e + 1) + 1 by have := hd.le_dim; omega]
  exact L.mul_mem hd.base_mem hl

theorem gradedOperator_isGradedMultiplier (hd : IsWeightDatum L C c e) (hl : l ∈ L.gr 1) :
    IsGradedMultiplier L C c 1 (gradedOperator c l) :=
  hd.single_two_isGradedMultiplier.add (single_zero_isGradedMultiplier hl)

theorem evalInv_gradedOperator {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 • evalInv t (gradedOperator c l) = c + t ^ 2 • l := by
  rw [gradedOperator, map_add, evalInv_single, evalInv_single, smul_add, smul_smul,
    ← zpow_natCast t 2, ← zpow_add₀ ht]
  simp

/-- The classes move to the graded space of `C c` by multiplication with `T`. -/
theorem single_one_mul_mem (hv : v ∈ gradedClasses L C c n) :
    single 1 1 * v ∈ gradedClasses L (C * c) c n := fun y => by
  rw [coeff_single_mul', one_mul]
  simpa using mem_weightPiece_mul_class (hv (y - 1))

theorem single_one_mul_negligible (hv : v ∈ negligibleClasses L C c n) :
    single 1 1 * v ∈ negligibleClasses L (C * c) c n := fun y => by
  rw [coeff_single_mul', one_mul]
  simpa using mem_weightPiece_mul_class (hv (y - 1))

theorem mem_gradedClasses_mul (hv : v ∈ gradedClasses L C c n) :
    v ∈ gradedClasses L (C * l) c n :=
  fun y => mem_weightPiece_mul (hv y)

theorem mem_negligibleClasses_mul (hv : v ∈ negligibleClasses L C c n) :
    v ∈ negligibleClasses L (C * l) c n :=
  fun y => mem_weightPiece_mul (hv y)

/-- The form of `N u` and `w` is the sum of the forms of `C c` and of `C l`. -/
theorem gradedDeg_gradedOperator_mul (u w : AddMonoidAlgebra A ℤ) :
    gradedDeg L C (gradedOperator c l * u * w) =
      gradedDeg L (C * c) (single 1 1 * u * (single 1 1 * w)) + gradedDeg L (C * l) (u * w) := by
  rw [show single 1 1 * u * (single 1 1 * w) = single 1 1 * single 1 1 * (u * w) by ring,
    AddMonoidAlgebra.single_mul_single, gradedOperator, add_mul, add_mul, map_add, mul_assoc,
    mul_assoc]
  simp only [gradedDeg_apply, coeff_single_mul', one_mul, mul_assoc]
  norm_num

namespace IsWeightDatum

/-- The step for hard Lefschetz on the graded space. -/
theorem hasGradedHL (hK : IsOpenCone L K) (hd : IsWeightDatum L C c e) (h : IsMixedHR L K C e)
    (hdesc : ∀ e', e' + 1 = e → HasGradedHR L K (C * c) c e' ∧
      ∀ l ∈ K, HasGradedHR L K (C * l) c e') :
    HasGradedHL L K C c e := by
  intro l hl n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q hnq v hv hNv
  rcases q with _ | q
  · simpa using hNv
  set N := gradedOperator c l with hN
  have hl1 := hK.subset hl
  have hNm := gradedOperator_isGradedMultiplier hd hl1
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨2 * n + q, by omega⟩
  obtain ⟨hc', hl'⟩ := hdesc e' rfl
  have h1 := hc' l hl n q (by omega) _ (single_one_mul_mem hv)
    (by rw [mul_left_comm]; exact single_one_mul_negligible hNv)
  have h2 := hl' l hl l hl n q (by omega) v (mem_gradedClasses_mul hv)
    (mem_negligibleClasses_mul hNv)
  have h0 : gradedDeg L (C * c) (N ^ q * (single 1 1 * v) * (single 1 1 * v)) +
      gradedDeg L (C * l) (N ^ q * v * v) = 0 := by
    rw [mul_left_comm (N ^ q), ← gradedDeg_gradedOperator_mul, ← hN, ← mul_assoc N, ← pow_succ']
    exact gradedDeg_mul_eq_zero hNv hv
  have ha := h1.1
  have hb := h2.1
  have hzero : (-1 : ℝ) ^ n * gradedDeg L (C * c) (N ^ q * (single 1 1 * v) * (single 1 1 * v)) +
      (-1) ^ n * gradedDeg L (C * l) (N ^ q * v * v) = 0 := by
    rw [← mul_add, h0, mul_zero]
  have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hv' := h1.2 ((_root_.mul_eq_zero.1 (le_antisymm (by linarith) ha)).resolve_left hpow)
  have hv'' := h2.2 ((_root_.mul_eq_zero.1 (le_antisymm (by linarith) hb)).resolve_left hpow)
  intro y
  have hx := hv y
  set x := v.coeff y with hxdef
  have hxc : x ∈ weightPiece L (C * c) c (y + 2) n := by
    have := hv' (y + 1)
    rw [coeff_single_mul', one_mul, add_sub_cancel_right] at this
    rwa [show y + 1 + 1 = y + 2 by ring] at this
  have hxl : x ∈ weightPiece L (C * l) c (y + 1) n := hv'' y
  have hcx : c * x ∈ weightPiece L C c (y + 3) (1 + n) := by
    rw [show y + 3 = y + 2 + 1 by ring]
    refine hd.mem_succ_of_deg (k := e' - n) (by omega) (L.mul_mem hd.class_mem hx.1) fun w hw => ?_
    rw [← mul_assoc C]
    exact deg_mul_weightPiece_eq_zero hxc (mem_weightPiece_mul_class hw) (by omega)
  have hlx : l * x ∈ weightPiece L C c (y + 1) (1 + n) := by
    refine hd.mem_succ_of_deg (k := e' - n) (by omega) (L.mul_mem hl1 hx.1) fun w hw => ?_
    rw [← mul_assoc C]
    exact deg_mul_weightPiece_eq_zero hxl (mem_weightPiece_mul hw) (by omega)
  rcases lt_trichotomy y 0 with hy | hy | hy
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, y = -((m + 1 : ℕ) : ℤ) := ⟨(-y - 1).toNat, by omega⟩
    have hcm : c ^ (m + 1) * x ∈ weightPiece L C c ((m + 1 : ℕ) + 1) (m + (1 + n)) := by
      rw [pow_succ, mul_assoc]
      exact weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hcx)
    simpa [sub_eq_neg_add] using mem_weightPiece_of_pow_mul_mem hx.1 hcm
  · subst hy
    obtain ⟨t, ht, hct⟩ := hd.exists_class_mul_eq_zero hx le_rfl (by simpa using hcx)
    suffices hx' : x - t ∈ weightPiece L C c 1 n by
      simpa using add_mem hx' (show t ∈ weightPiece L C c 1 n by simpa using ht)
    have hxl' : x - t ∈ weightPiece L (C * l) c 1 n :=
      sub_mem (by simpa using hxl) (mem_weightPiece_mul (by simpa using ht))
    have hdl := hd.mul_class hl1
    have hHL : ∀ z ∈ L.gr n, C * l * z = 0 → C * z = 0 := fun z hz hz0 => by
      refine (h n (q + 1) hnq (fun _ => l) (fun _ => hl) z hz).1 ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ, ← mul_assoc,
        show C * l ^ q * l * z = l ^ q * (C * l * z) by ring, hz0, mul_zero]
    rcases n with _ | i
    · exact mem_weightPiece_of_mul_eq_zero hxl'.1
        (hHL _ hxl'.1 (hdl.mul_eq_zero_of_lt (y := 1) (by simpa using hxl') one_pos))
    · rw [Nat.add_comm i 1] at hxl' hHL ⊢
      obtain ⟨u, hu, hcu⟩ := hdl.exists_class_mul_eq hxl' one_pos
      have hCx : C * (x - t - c * u) = 0 :=
        hHL _ (sub_mem hxl'.1 (L.mul_mem hd.class_mem hu))
          (by rw [mul_sub, ← hcu]; ring)
      rw [mul_sub, sub_eq_zero] at hCx
      refine weightPiece_congr (k := 1 + i) hxl'.1 hCx ?_
      have huW : u ∈ weightPiece L C c (-1) i := by
        refine mem_weightPiece_of_pow_mul_eq_zero (k := 2) hu ?_ (by norm_num)
        rw [show C * c ^ 2 * u = c * (C * (c * u)) by ring, ← hCx, ← mul_assoc, mul_comm c C]
        simpa using hct
      simpa using hd.class_mul_mem huW
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, y = m := ⟨y.toNat, by omega⟩
    rcases Nat.lt_or_ge n m with hnm | hnm
    · exact mem_weightPiece_of_mul_eq_zero hx.1 (hd.mul_eq_zero_of_lt hx hnm)
    obtain ⟨i, rfl⟩ : ∃ i, n = m + i := ⟨n - m, by omega⟩
    obtain ⟨u, hu, hcu⟩ := hd.exists_pow_mul_eq hx
    have hlu : l * u ∈ weightPiece L C c (1 - (m : ℤ)) (1 + i) := by
      refine mem_weightPiece_of_pow_mul_mem (k := m + (1 + i)) (L.mul_mem hl1 hu.1) ?_
      refine weightPiece_congr (L.mul_mem hd.pow_mem (L.mul_mem hl1 hu.1)) ?_ hlx
      rw [mul_left_comm C l, ← hcu]
      ring
    have hcu' : c ^ (m + 1) * u ∈ weightPiece L C c ((m : ℤ) + 3) (m + 1 + i) := by
      refine weightPiece_congr (L.mul_mem hd.pow_mem hu.1) ?_ hcx
      rw [mul_left_comm C c, ← hcu]
      ring
    have hN' : ∀ p : ℕ, N ^ p * single (-(m : ℤ)) u - single (2 * (p : ℤ) - m) (c ^ p * u) ∈
        negligibleClasses L C c (p + i) := fun p => by
      induction p with
      | zero => simp
      | succ p ihp =>
        have hzero : single (2 * (p : ℤ) - m) (l * (c ^ p * u)) ∈
            negligibleClasses L C c (p + 1 + i) := by
          refine single_mem_negligibleClasses ?_
          rw [show l * (c ^ p * u) = c ^ p * (l * u) by ring, Nat.add_assoc]
          exact weightPiece_le (by omega) (hd.pow_mul_mem hlu)
        have hmem : N * (N ^ p * single (-(m : ℤ)) u - single (2 * (p : ℤ) - m) (c ^ p * u)) ∈
            negligibleClasses L C c (p + 1 + i) := by
          rw [Nat.add_comm p 1, Nat.add_assoc]
          exact hNm.mul_negligible ihp
        convert add_mem hmem hzero using 1
        rw [hN, gradedOperator, mul_sub, pow_succ', mul_assoc, add_mul _ _
          (single (2 * (p : ℤ) - m) _), AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, ← mul_assoc c, ← pow_succ', zero_add]
        push_cast
        ring_nf
    have hcp : single (2 * ((q + 1 + 2 * m : ℕ) : ℤ) - m) (c ^ (q + 1 + 2 * m) * u) ∈
        negligibleClasses L C c (q + 1 + 2 * m + i) := by
      refine single_mem_negligibleClasses ?_
      rw [show q + 1 + 2 * m = (q + m) + (m + 1) by omega, pow_add, mul_assoc, Nat.add_assoc _ _ i]
      exact weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hcu')
    have hu0 := ih i (by omega) (q + 1 + 2 * m) (by omega) _ (single_mem_gradedClasses hu)
      (by simpa using add_mem (hN' (q + 1 + 2 * m)) hcp) (-(m : ℤ))
    refine weightPiece_congr (k := m + i) hx.1 (w := c ^ m * u) (by rw [← hcu, mul_assoc]) ?_
    have hu1 : u ∈ weightPiece L C c (-(m : ℤ) + 1) i := by simpa using hu0
    exact weightPiece_le (by omega) (hd.pow_mul_mem hu1)

/-- The step for Hodge–Riemann on the graded space. -/
theorem hasGradedHR (hK : IsOpenCone L K) (hd : IsWeightDatum L C c e) (h : IsMixedHR L K C e)
    (hc : IsNef L K c) (hHL : HasGradedHL L K C c e) : HasGradedHR L K C c e := by
  intro l hl n q hnq
  set N := gradedOperator c l
  have hl1 := hK.subset hl
  have hNm := gradedOperator_isGradedMultiplier hd hl1
  have hsemi : ∀ v ∈ gradedClasses L C c n,
      N ^ (q + 1) * v ∈ negligibleClasses L C c (q + 1 + n) →
        0 ≤ (-1) ^ n * gradedDeg L C (N ^ q * v * v) := fun v hv hprim => by
    refine hd.semidefinite_of_limit h hNm ?_ hnq
      (fun k hk => hHL l hl k (q + 2) (by omega)) hv hprim
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [evalInv_gradedOperator (ne_of_gt ht)]
    simpa using hc.2 1 zero_le_one _ (hK.smul_mem _ (pow_pos ht 2) l hl)
  refine fun v hv hprim => ⟨hsemi v hv hprim, fun h0 => hHL l hl n q hnq v hv ?_⟩
  -- `v` is orthogonal to the primitive classes, and to the image of `N`
  have hprim0 : ∀ p ∈ gradedClasses L C c n,
      N ^ (q + 1) * p ∈ negligibleClasses L C c (q + 1 + n) →
        gradedDeg L C (N ^ q * v * p) = 0 := by
    intro p hp hpp
    have hineq : ∀ s : ℝ, 0 ≤ s * ((-1) ^ n * (2 * gradedDeg L C (N ^ q * v * p))) +
        s * s * ((-1) ^ n * gradedDeg L C (N ^ q * p * p)) := fun s => by
      have := hsemi (v + s • p) (add_mem hv (Submodule.smul_mem _ s hp))
        (by rw [mul_add, mul_smul_comm]; exact add_mem hprim (Submodule.smul_mem _ s hpp))
      rw [show N ^ q * (v + s • p) * (v + s • p) = N ^ q * v * v + s • (N ^ q * v * p) +
        s • (N ^ q * v * p) + (s * s) • (N ^ q * p * p) by
          simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
          rw [mul_right_comm _ p v]
          abel] at this
      simp only [map_add, map_smul, h0, smul_eq_mul] at this
      linarith
    have hb := eq_zero_of_quadratic_nonneg hineq
    simpa using hb
  refine hd.mem_negligible (k := n) (by omega) ((hNm.pow q).mul_mem hv) fun w hw => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hprim0 w hw (hd.mem_negligible_of_lt (by omega) ((hNm.pow _).mul_mem hw))
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, hz, hzw⟩ := hd.exists_mul_sub_mem (n := i) (q := q + 2) (by omega) (hNm.pow _)
    (hHL l hl i (q + 2) (by omega)) (P := N ^ (q + 1) * w)
    (by simpa [show q + 1 + (i + 1) = q + 2 + i by omega] using (hNm.pow (q + 1)).mul_mem hw)
  have hNz : N * z ∈ gradedClasses L C c (i + 1) := by
    simpa [Nat.add_comm i] using hNm.mul_mem hz
  have hp := hprim0 (w - N * z) (sub_mem hw hNz) (by
    rw [show N ^ (q + 1) * (w - N * z) = -(N ^ (q + 2) * z - N ^ (q + 1) * w) by ring,
      show q + 1 + (i + 1) = q + 2 + i by omega]
    exact neg_mem hzw)
  rw [mul_sub, map_sub, show N ^ q * v * (N * z) = N ^ (q + 1) * v * z by ring,
    gradedDeg_mul_eq_zero hprim hz, sub_zero] at hp
  exact hp

end IsWeightDatum

end HodgeRiemann
