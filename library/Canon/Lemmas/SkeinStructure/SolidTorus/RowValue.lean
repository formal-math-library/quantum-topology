/-
The closed symmetrisers through the closed cycles.
-/
import Canon.Lemmas.Hecke.Seminormal.SkewSymmetric
import Canon.Lemmas.Hecke.SymmetrizerTrace
import Canon.Lemmas.Homfly.SchurClosure

/-!
# The recursion of the closed symmetrisers

For linear maps `τ n` on the skein algebras of braids with the trace property, which multiply by
`a j` when a cycle of `j + 1` strands is put beside a braid, the values `q n` at the idempotents of
the rows of `n` cells satisfy `[n]_t q n = ∑_i s^i a_i q (n - 1 - i)`, where `t = s²` and
`[n]_t = 1 + t + ⋯ + t^(n - 1)`.  The symmetriser splits off its last strand, which with the
strands beyond it forms a cycle.

## Main results

* `SkeinStructure.rowIdempotent`: the idempotent of a row.
* `SkeinStructure.geom_smul_apply_rowIdempotent`: the recursion.
-/

noncomputable section

namespace SkeinStructure

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Homfly Finset

section Idempotent

variable {K : Type*} [Field K] [CharZero K] {t : Kˣ}

/-- The idempotent of the row of `n` cells. -/
def rowIdempotent (ht : Admissible t) (n : ℕ) : HeckeAlgebraB K ((t : K) - 1) t n :=
  matUnit ht (Std.row n) (Std.row n)

omit [CharZero K] in
/-- The root `t` of the quadratic relation. -/
theorem root_eq : (t : K) * t = ((t : K) - 1) * t + t := by ring

variable (ht : Admissible t)

omit [CharZero K] in
/-- The generators act on the idempotent of a row by `t`. -/
theorem T_mul_rowIdempotent {n : ℕ} (i : Fin (n - 1)) :
    T ((t : K) - 1) (t : K) i * rowIdempotent ht n = (t : K) • rowIdempotent ht n :=
  T_mul_matUnit_row ht i

/-- The character of `t` takes the value `1` at the idempotent of a row. -/
theorem character_rowIdempotent (n : ℕ) :
    character _ _ (t : K) root_eq n (rowIdempotent ht n) = 1 := by
  have he := mul_eq_character_smul (t : K) root_eq
    (fun i => T_mul_rowIdempotent ht i) (rowIdempotent ht n)
  rw [rowIdempotent, (isIdempotentElem_matUnit_self ht (Std.row n)).eq] at he
  by_contra h
  have h0 :
      (1 - character _ _ (t : K) root_eq n (rowIdempotent ht n)) • rowIdempotent ht n = 0 := by
    rw [sub_smul, one_smul, rowIdempotent, ← he, sub_self]
  have hne : rowIdempotent ht n ≠ 0 := fun e => by
    have h1 := congrArg (fun y => seminormalRep ht n y (Std.row n) (Std.row n)) e
    simp [rowIdempotent, seminormalRep_matUnit ht (U := Std.row n) rfl] at h1
  exact h (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hne)).symm

omit [CharZero K] in
/-- The character of `t` is fixed by the reversal of words. -/
theorem character_rev {n : ℕ} (x : HeckeAlgebraB K ((t : K) - 1) t n) :
    character _ _ (t : K) root_eq n (rev _ _ x) = character _ _ (t : K) root_eq n x := by
  induction x using induction_on with
  | scalar c => rw [rev_algebraMap]
  | gen i => rw [rev_T]
  | mul x y hx hy => rw [rev_mul, map_mul, map_mul, hx, hy, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

omit [CharZero K] in
/-- The idempotent of a row absorbs from the left. -/
theorem mul_rowIdempotent {n : ℕ} (x : HeckeAlgebraB K ((t : K) - 1) t n) :
    x * rowIdempotent ht n = character _ _ (t : K) root_eq n x • rowIdempotent ht n :=
  mul_eq_character_smul (t : K) root_eq (fun i => T_mul_rowIdempotent ht i) x

/-- The idempotent of a row is fixed by the reversal of words. -/
theorem rev_rowIdempotent (n : ℕ) :
    rev _ _ (rowIdempotent ht n) = rowIdempotent ht n := by
  have h := congrArg (rev ((t : K) - 1) (t : K))
    (mul_rowIdempotent ht (rev _ _ (rowIdempotent ht n)))
  rw [map_smul, rev_mul, rev_rev, character_rev, character_rowIdempotent, one_smul] at h
  have h' := mul_rowIdempotent ht (rev _ _ (rowIdempotent ht n))
  rw [character_rev, character_rowIdempotent, one_smul] at h'
  exact h.symm.trans h'

/-- The idempotent of a row absorbs from the right. -/
theorem rowIdempotent_mul {n : ℕ} (x : HeckeAlgebraB K ((t : K) - 1) t n) :
    rowIdempotent ht n * x = character _ _ (t : K) root_eq n x • rowIdempotent ht n := by
  have h := congrArg (rev ((t : K) - 1) (t : K)) (mul_rowIdempotent ht (rev _ _ x))
  rwa [map_smul, rev_mul, rev_rev, character_rev, rev_rowIdempotent] at h

/-- The idempotents of no strands and of one strand are the units. -/
theorem rowIdempotent_one : rowIdempotent ht 0 = 1 ∧ rowIdempotent ht 1 = 1 := by
  constructor
  · rw [← sum_matUnit_self ht 0, Fintype.sum_eq_single (Std.row 0) fun V hV =>
      absurd (Std.ext fun j => j.elim0) hV]
    rfl
  · obtain ⟨c, hc⟩ := Induced.eq_algebraMap_of_one_strand (rowIdempotent ht 1)
    have h := character_rowIdempotent ht 1
    rw [hc, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [hc, h, map_one]

/-- The idempotent of a row splits off its last strand. -/
theorem geom_smul_rowIdempotent (m : ℕ) :
    (∑ k ∈ range (m + 2), (t : K) ^ k) • rowIdempotent ht (m + 1 + 1) =
      ∑ p ∈ range (m + 2),
        Induced.up m (rowIdempotent ht (m + 1)) * rev _ _ (Induced.cw (m + 1) p) := by
  set y := ∑ p ∈ range (m + 2), Induced.cw (m + 1) p * Induced.up m (rowIdempotent ht (m + 1))
  have hy : ∀ i, T ((t : K) - 1) (t : K) i * y = (t : K) • y := fun i => by
    have hi : (i : ℕ) < m + 1 := i.2
    have h := Induced.gen_mul_sum_cw_mul_up (e := rowIdempotent ht (m + 1))
      (fun j hj => by rw [Induced.gen_of_lt hj]; exact T_mul_rowIdempotent ht _)
      (j := i) (by omega)
    rwa [Induced.gen_of_lt hi] at h
  have hχ : character _ _ (t : K) root_eq (m + 1 + 1) y = ∑ k ∈ range (m + 2), (t : K) ^ k := by
    rw [Induced.character_sum_cw_mul_up, character_rowIdempotent, mul_one]
  have h1 := rowIdempotent_mul ht y
  rw [hχ, mul_eq_character_smul (t : K) root_eq hy, character_rowIdempotent, one_smul] at h1
  rw [← rev_rowIdempotent ht (m + 1 + 1), ← map_smul, ← h1, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [rev_mul, Induced.up, rev_incl, rev_rowIdempotent]

end Idempotent

variable {K : Type*} [Field K] [CharZero K] {x : Kˣ} (s : Kˣ) {z : K}
  (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) {C : Type*} [AddCommGroup C] [Module K C]
  {μC : C →ₗ[K] C →ₗ[K] C} {e : C} {a : ℕ → C} (hone : ∀ p, μC e p = p)
  (τ : ∀ n, SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n →ₗ[K] C) (hτ0 : τ 0 1 = e)
  (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) = μC (τ p (SkeinAlgebra.ofBraid _ _ β)) (a (m - p)))
  (ht : Admissible (s * s))

include hone hτ0 hblock htr in
/-- The value at the idempotent of a row with a cycle hanging from its last strand. -/
theorem geom_smul_apply_rowIdempotent_cycle (m j M : ℕ) (hM : M = m + j) :
    (∑ k ∈ range (m + 1), ((s * s : Kˣ) : K) ^ k) •
        τ (M + 1) (heckeToSkein x s hz (M + 1)
          (incl _ _ (show m + 1 ≤ M + 1 by omega) (rowIdempotent ht (m + 1)) * Induced.cw M m)) =
      ∑ i ∈ range (m + 1), μC (τ (m - i) (heckeToSkein x s hz (m - i) (rowIdempotent ht (m - i))))
        (((x⁻¹ * s : Kˣ) : K) ^ (j + i) • a (j + i)) := by
  induction m generalizing j with
  | zero =>
    subst hM
    rw [sum_range_one, sum_range_one, pow_zero, one_smul, (rowIdempotent_one ht).2, map_one,
      Nat.sub_zero, (rowIdempotent_one ht).1, add_zero]
    have h := apply_heckeToSkein_cw s hz τ hblock 0 (0 + j) (Nat.zero_le _) 1
    rw [map_one (incl _ _ _), Nat.sub_zero, Nat.zero_add, map_one, hτ0, hone] at h
    rw [Nat.zero_add, map_one (heckeToSkein x s hz 0), hτ0, hone]
    exact h
  | succ m ih =>
    obtain ⟨rfl⟩ : M = m + 1 + j ∧ True := ⟨hM, trivial⟩
    set M := m + 1 + j
    set χ := character (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) ((s * s : Kˣ) : K)
      (root_eq (t := s * s))
    let φ : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) (M + 1) →ₗ[K] C :=
      (τ (M + 1)).comp (heckeToSkein x s hz (M + 1)).toLinearMap
    have hφc : ∀ u w, φ (u * w) = φ (w * u) := fun u w => by
      simp only [φ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
      exact apply_mul_comm τ htr _ _ _
    set E : ∀ q, q ≤ M + 1 → HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) (M + 1) :=
      fun q hq => incl _ _ hq (rowIdempotent ht q)
    have hcomm : ∀ w : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) (m + 1),
        Commute (incl _ _ (show m + 1 ≤ M + 1 by omega) w) (Induced.cw M (m + 1)) := fun w => by
      induction w using induction_on with
      | scalar c => rw [AlgHom.commutes]; exact Algebra.commutes c _
      | gen i =>
        have hi : (i : ℕ) < m := i.2
        rw [incl_T, Induced.cw]
        refine Commute.list_prod_right _ _ fun g hg => ?_
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
        rw [List.mem_range'] at hl
        obtain ⟨i', hi', rfl⟩ := hl
        have h := Induced.gen_comm (R := K) (a := ((s * s : Kˣ) : K) - 1) (b := ((s * s : Kˣ) : K))
          (m := M) (i := (i : ℕ)) (j := m + 1 + 1 * i') (by omega) (by omega)
        rw [Induced.gen_of_lt (show (i : ℕ) < M by omega)] at h
        exact h
      | mul u w hu hw => rw [map_mul]; exact hu.mul_left hw
      | add u w hu hw => rw [map_add]; exact hu.add_left hw
    have hup : ∀ w,
        incl (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) (show m + 1 + 1 ≤ M + 1 by omega)
        (Induced.up m w) = incl _ _ (show m + 1 ≤ M + 1 by omega) w := fun w =>
      incl_incl _ _ _ _ w
    have hterm : ∀ p ∈ range (m + 1),
        φ (incl _ _ (show m + 1 + 1 ≤ M + 1 by omega)
            (Induced.up m (rowIdempotent ht (m + 1)) * rev _ _ (Induced.cw (m + 1) p)) *
              Induced.cw M (m + 1)) =
          ((s * s : Kˣ) : K) ^ (m - p) •
            φ (E (m + 1) (by omega) * Induced.cw M m) := fun p hp => by
      rw [mem_range] at hp
      rw [Induced.cw_succ_eq (by omega), rev_mul, Induced.up, rev_incl, ← Induced.up,
        Induced.gen_of_lt (Nat.lt_succ_self m), rev_T, map_mul (incl _ _ _), map_mul (incl _ _ _),
        hup, hup, incl_T, mul_assoc, mul_assoc, (hcomm _).eq, ← mul_assoc, ← mul_assoc, hφc, ←
            mul_assoc,
        ← mul_assoc, ← map_mul (incl _ _ _), mul_rowIdempotent, character_rev,
        Induced.character_cw, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul, mul_assoc,
        Induced.cw_of_lt (show m < M by omega), Induced.gen_of_lt (show m < M by omega)]
      rfl
    have hlast : φ (E (m + 1) (by omega) * Induced.cw M (m + 1)) =
        μC (τ (m + 1) (heckeToSkein x s hz (m + 1) (rowIdempotent ht (m + 1))))
          (((x⁻¹ * s : Kˣ) : K) ^ j • a j) := by
      have h := apply_heckeToSkein_cw s hz τ hblock (m + 1) M (by omega) (rowIdempotent ht (m + 1))
      rwa [show M - (m + 1) = j by omega] at h
    have key : (∑ k ∈ range (m + 1 + 1), ((s * s : Kˣ) : K) ^ k) •
          φ (E (m + 1 + 1) (by omega) * Induced.cw M (m + 1)) =
        μC (τ (m + 1) (heckeToSkein x s hz (m + 1) (rowIdempotent ht (m + 1))))
            (((x⁻¹ * s : Kˣ) : K) ^ j • a j) +
          (∑ k ∈ range (m + 1), ((s * s : Kˣ) : K) ^ k) •
            φ (E (m + 1) (by omega) * Induced.cw M m) := by
      rw [← map_smul φ, ← smul_mul_assoc, ← map_smul (incl _ _ _), geom_smul_rowIdempotent,
        map_sum, sum_mul, map_sum, sum_range_succ _ (m + 1), sum_congr rfl hterm,
        Induced.cw_of_le le_rfl, rev_one, mul_one, hup, hlast, add_comm, sum_smul,
        ← sum_range_reflect (fun k => ((s * s : Kˣ) : K) ^ k •
          φ (E (m + 1) _ * Induced.cw M m)) (m + 1)]
      simp only [Nat.add_sub_cancel]
    refine key.trans ?_
    rw [sum_range_succ' _ (m + 1), Nat.sub_zero, add_zero, add_comm]
    refine congrArg (· + _) ((ih (j + 1) (by omega)).trans (sum_congr rfl fun i _ => ?_))
    rw [Nat.add_sub_add_right, show j + 1 + i = j + (i + 1) by omega]

include hone hτ0 hblock htr in
/-- **The recursion of the closed symmetrisers.** -/
theorem geom_smul_apply_rowIdempotent (m : ℕ) :
    (∑ k ∈ range (m + 1), ((s * s : Kˣ) : K) ^ k) •
        τ (m + 1) (heckeToSkein x s hz (m + 1) (rowIdempotent ht (m + 1))) =
      ∑ i ∈ range (m + 1), μC (τ (m - i) (heckeToSkein x s hz (m - i) (rowIdempotent ht (m - i))))
        (((x⁻¹ * s : Kˣ) : K) ^ i • a i) := by
  have h := geom_smul_apply_rowIdempotent_cycle s hz hone τ hτ0 htr hblock ht m 0 m rfl
  simp only [Nat.zero_add, Induced.cw_of_le le_rfl, mul_one, incl_refl_apply] at h
  exact h

end SkeinStructure

end
