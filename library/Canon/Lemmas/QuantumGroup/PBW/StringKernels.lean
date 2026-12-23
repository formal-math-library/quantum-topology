/-
The strings of the generators of a quantum group lie in the kernels of the skew derivations.
-/
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.Lemmas.QuantumGroup.PBW.Lowering

/-!
# Strings and the kernels of the skew derivations

Let `U` be the quantum group of the root lattice datum of a Cartan datum, at `q` not a root of
unity, and let `i ≠ j`.  The string `x_m = Uq.stringE k q C i j m` of `E_j` under `E_i`
(`x_0 = E_j`, `x_(m+1) = E_i x_m - q_i ^ (a_ij + 2m) x_m E_i`) lies in the kernel of the skew
derivation `derR i` of the positive part, and the string `Y_s = Uq.stringY k q C i j s` with the
inverse twists (`Y_(s+1) = E_i Y_s - q_i ^ (-a_ij - 2s) Y_s E_i`) lies in the kernel of
`derL i`.  Both strings vanish after `-a_ij` steps, by the quantum Serre relation.

## Main results

* `Uq.stringY`: the string with the inverse twists.
* `Uq.stringE_mem_kerR`, `Uq.stringY_mem_kerL`: the strings lie in the kernels.
* `Uq.stringE_eq_zero_of_lt`, `Uq.stringY_eq_zero_of_lt`: the strings stop.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

open Finsupp

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

variable (k q C) in
/-- The `s`-th element of the string of `E_j` under `E_i` with the inverse twists: the iterated
twisted commutator of `E_i` on `E_j` with twists `q_i^(-a_ij - 2t)`, `t < s`. -/
def stringY (i j : I) (s : ℕ) : Uq k q (RootDatum.rootLattice C) :=
  qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
    (E k q (RootDatum.rootLattice C) i) (E k q (RootDatum.rootLattice C) j) s

/-- The recursion of the string of `E_j` under `E_i`. -/
theorem stringE_succ (i j : I) (m : ℕ) :
    stringE k q C i j (m + 1) =
      E k q (RootDatum.rootLattice C) i * stringE k q C i j m -
        ((((q ^ C.d i) ^ C.cartan i j : kˣ) : k) * (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) ^ m) •
          (stringE k q C i j m * E k q (RootDatum.rootLattice C) i) :=
  rfl

/-- The recursion of the string with the inverse twists. -/
theorem stringY_succ (i j : I) (s : ℕ) :
    stringY k q C i j (s + 1) =
      E k q (RootDatum.rootLattice C) i * stringY k q C i j s -
        ((((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) *
            (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) ^ s) •
          (stringY k q C i j s * E k q (RootDatum.rootLattice C) i) :=
  rfl

/-- The strings of `E_j` under `E_i`, whatever the twists, lie in the positive part. -/
theorem qString_E_mem_posSub (ρ p : k) (i j : I) (m : ℕ) :
    qString ρ p (E k q (RootDatum.rootLattice C) i) (E k q (RootDatum.rootLattice C) j) m ∈
      posSub q (RootDatum.rootLattice C) := by
  induction m with
  | zero => exact E_mem_posSub j
  | succ m ih =>
    rw [qString_succ]
    exact Submodule.sub_mem _ (E_mul_mem_posSub i ih)
      (Submodule.smul_mem _ _ (mul_mem_posSub ih (E_mem_posSub i)))

/-- The twists of the strings: `v ^ (a + 2 m) = v ^ a (v ^ 2) ^ m`. -/
theorem val_zpow_add_two_mul (v : kˣ) (a : ℤ) (m : ℕ) :
    ((v ^ (a + 2 * (m : ℤ)) : kˣ) : k) = ((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ m := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast (v ^ (2 : ℤ)) m, ← zpow_mul,
    ← zpow_add]

/-- The inverse twists of the strings: `v ^ (-a) (v ^ (-2)) ^ m v ^ (a + 2 m) = 1`. -/
theorem val_zpow_neg_mul_val_zpow (v : kˣ) (a : ℤ) (m : ℕ) :
    ((v ^ (-a) : kˣ) : k) * ((v ^ (-2 : ℤ) : kˣ) : k) ^ m * ((v ^ (a + 2 * (m : ℤ)) : kˣ) : k) =
      1 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul,
    ← zpow_natCast (v ^ (-2 : ℤ)) m, ← zpow_mul, ← zpow_add, ← zpow_add]
  have h : -a + -2 * (m : ℤ) + (a + 2 * (m : ℤ)) = 0 := by ring
  rw [h, zpow_zero, Units.val_one]

/-- Conjugation by `K_i` multiplies the `m`-th element of a string of `E_j` under `E_i`,
whatever the twists, by `q_i ^ (a_ij + 2 m)`. -/
theorem conjK_root_qString (ρ p : k) (i j : I) (m : ℕ) :
    conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
        (qString ρ p (E k q (RootDatum.rootLattice C) i)
          (E k q (RootDatum.rootLattice C) j) m) =
      (((q ^ C.d i) ^ (C.cartan i j + 2 * (m : ℤ)) : kˣ) : k) •
        qString ρ p (E k q (RootDatum.rootLattice C) i)
          (E k q (RootDatum.rootLattice C) j) m := by
  have hx : K k q (RootDatum.rootLattice C) (single i 1) * E k q (RootDatum.rootLattice C) i =
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) •
        (E k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single i 1)) := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) i i 1
    rwa [C.cartan_diag, one_mul] at h
  have hz : K k q (RootDatum.rootLattice C) (single i 1) * E k q (RootDatum.rootLattice C) j =
      (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) •
        (E k q (RootDatum.rootLattice C) j * K k q (RootDatum.rootLattice C) (single i 1)) := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) i j 1
    rwa [one_mul] at h
  have h := twAd_semiconj hx hz (serreTwists ρ p m)
  rw [length_serreTwists] at h
  show K k q (RootDatum.rootLattice C) (single i 1) * qString ρ p _ _ m *
    K k q (RootDatum.rootLattice C) (-single i 1) = _
  rw [qString, h, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one,
    val_zpow_add_two_mul]

/-- The string of `E_j` under `E_i` vanishes beyond `-a_ij` steps. -/
theorem stringE_eq_zero_of_lt {i j : I} (hij : i ≠ j) {m : ℕ}
    (h : (-C.cartan i j).toNat < m) : stringE k q C i j m = 0 := by
  have h' : (-C.cartan i j).toNat + 1 ≤ m := h
  clear h
  induction m, h' using Nat.le_induction with
  | base => exact stringE_succ_eq_zero hij
  | succ m _ ih => rw [stringE_succ, ih, mul_zero, zero_mul, smul_zero, sub_zero]

/-- The string of `E_j` under `E_i` with the inverse twists vanishes beyond `-a_ij` steps: at
`-a_ij + 1` steps its twists are those of `stringE`, in the opposite order. -/
theorem stringY_eq_zero_of_lt {i j : I} (hij : i ≠ j) {s : ℕ}
    (h : (-C.cartan i j).toNat < s) : stringY k q C i j s = 0 := by
  have h' : (-C.cartan i j).toNat + 1 ≤ s := h
  clear h
  induction s, h' using Nat.le_induction with
  | base =>
    have ha := C.cartan_nonpos i j hij
    have hr : ((-C.cartan i j).toNat : ℤ) = -C.cartan i j := Int.toNat_of_nonneg (by omega)
    have hc : (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) =
        (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) *
          (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) ^ (-C.cartan i j).toNat := by
      generalize q ^ C.d i = v
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast (v ^ (2 : ℤ)), ← zpow_mul,
        ← zpow_add, hr]
      congr 2
      ring
    have hp : (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) * (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) = 1 := by
      rw [← Units.val_mul, ← zpow_add]
      simp
    have hperm := serreTwists_perm (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) _ _ hp
      (-C.cartan i j).toNat
    rw [← hc] at hperm
    rw [stringY, qString, twAd_perm _ _ hperm]
    exact stringE_succ_eq_zero hij
  | succ s _ ih => rw [stringY_succ, ih, mul_zero, zero_mul, smul_zero, sub_zero]

variable [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
include hq hrad

/-- The string of `E_j` under `E_i` lies in the kernel of the skew derivation `derR i`. -/
theorem stringE_mem_kerR {i j : I} (hij : i ≠ j) (m : ℕ) :
    stringE k q C i j m ∈ kerR q (RootDatum.rootLattice C) i := by
  have hker := eval_E_eq_zero_iff hq hrad
  refine ⟨qString_E_mem_posSub _ _ i j m, LinearMap.mem_ker.mpr ?_⟩
  induction m with
  | zero =>
    have h := derRU_mul_E hq hker i j (one_mem_posSub (q := q) (R := RootDatum.rootLattice C))
    rw [one_mul, if_neg (Ne.symm hij), derRU_one hq hrad i, zero_mul, smul_zero, add_zero] at h
    exact h
  | succ m ih =>
    have hx : stringE k q C i j m ∈ posSub q (RootDatum.rootLattice C) :=
      qString_E_mem_posSub _ _ i j m
    rw [stringE_succ, map_sub, map_smul, derRU_E_mul hq hker i i hx, if_pos rfl, ih, mul_zero,
      add_zero, derRU_mul_E hq hker i i hx, if_pos rfl, ih, zero_mul, smul_zero, add_zero]
    have hconj : conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
        (stringE k q C i j m) = _ := conjK_root_qString _ _ i j m
    rw [hconj, val_zpow_add_two_mul]
    exact sub_self _

/-- The string of `E_j` under `E_i` with the inverse twists lies in the kernel of the skew
derivation `derL i`. -/
theorem stringY_mem_kerL {i j : I} (hij : i ≠ j) (s : ℕ) :
    stringY k q C i j s ∈ kerL q (RootDatum.rootLattice C) i := by
  have hker := eval_E_eq_zero_iff hq hrad
  have h1 : derLU q (RootDatum.rootLattice C) i (1 : Uq k q (RootDatum.rootLattice C)) = 0 := by
    have h := derLU_eval hq hker i (Finsupp.single [] (1 : k))
    rw [Words.eval_single, List.map_nil, List.prod_nil, one_smul] at h
    rw [h, Words.derL_single, Words.derLWord, smul_zero, map_zero]
  refine ⟨qString_E_mem_posSub _ _ i j s, LinearMap.mem_ker.mpr ?_⟩
  induction s with
  | zero =>
    have h := derLU_E_mul hq hker i j (one_mem_posSub (q := q) (R := RootDatum.rootLattice C))
    rw [mul_one, if_neg (Ne.symm hij), h1, mul_zero, smul_zero, add_zero] at h
    exact h
  | succ s ih =>
    have hx : stringY k q C i j s ∈ posSub q (RootDatum.rootLattice C) :=
      qString_E_mem_posSub _ _ i j s
    have hconj : conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
        (stringY k q C i j s) = _ := conjK_root_qString _ _ i j s
    rw [stringY_succ, map_sub, map_smul, derLU_E_mul hq hker i i hx, if_pos rfl, ih, mul_zero,
      smul_zero, add_zero, derLU_mul_E hq hker i i hx, if_pos rfl, ih, zero_mul, add_zero,
      hconj, smul_smul, val_zpow_neg_mul_val_zpow, one_smul]
    exact sub_self _

end Uq

end QuantumGroup
