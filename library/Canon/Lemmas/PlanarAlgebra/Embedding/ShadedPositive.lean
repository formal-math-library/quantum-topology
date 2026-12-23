/-
Positivity of the trace on the shaded side.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.FiniteDimension
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsDictionary

/-!
# A string on the left

In a subfactor planar algebra a box on the shaded side with one more string on its left is a box
on the unshaded side, and closing `star x * x` gains one loop.  So the trace of `star x * x` is
positive on the shaded side as well.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SliceCalculus

variable (K : SliceCalculus W)

/-- Closing two boxes with a string on their left adds a loop. -/
theorem contract_ins_one {N : ℕ} {x y : W true} (hx : x ∈ K.gr true N) (hy : y ∈ K.gr true N)
    {c : ℂ} (hc : K.contract 0 N (K.ins 0 x y) = c • K.unit true) :
    K.contract 0 (N + 2)
        (K.ins 0 (K.ins 1 x (K.cup 0 (K.unit false))) (K.ins 1 y (K.cup 0 (K.unit false)))) =
      ((K.δ : ℂ) * c) • K.unit false := by
  set w := K.cup 0 (K.unit false)
  have hu := K.unit_mem false
  have hw : w ∈ K.gr false 2 := K.cup_mem hu le_rfl
  have ht : true = shade false 1 := rfl
  have hy' : K.ins 1 y w ∈ K.gr false (2 + N) := K.ins_mem ht hy hw (by omega)
  have hww : K.cup 0 w ∈ K.gr false (2 + 2) := K.cup_mem hw (by omega)
  have h1 : K.ins 0 (K.ins 1 x w) (K.ins 1 y w) = K.ins 1 x (K.cup 0 (K.ins 1 y w)) :=
    (K.ins_ins (p := 0) (q := 1) (shade_zero false).symm ht hw hx hy' (Nat.zero_le _)
      (by omega)).trans (congrArg (K.ins 1 x)
        ((K.ins_cup (shade_zero false).symm hu hy' (Nat.zero_le _) le_rfl).trans
          (congrArg (K.cup 0) (K.unit_ins (shade_zero false).symm hy' (Nat.zero_le _)))))
  have h2 : K.cup 0 (K.ins 1 y w) = K.ins 3 y (K.cup 0 w) := by
    rw [K.cup_eq_ins hy' (Nat.zero_le _), K.cup_eq_ins hw (Nat.zero_le _)]
    exact K.ins_comm (p := 0) (q := 1) (j := 2) (shade_zero false).symm ht rfl hw hy hw
      (by omega) (by omega)
  have h3 : K.ins 1 x (K.ins 3 y (K.cup 0 w)) ∈ K.gr false (4 + N + N) :=
    K.ins_mem ht hx (K.ins_mem (t := true) rfl hy hww (by omega)) (by omega)
  have h4 : K.cap (N + 1) (K.ins 1 x (K.ins 3 y (K.cup 0 w))) =
      K.ins 1 (K.ins 0 x y) w := by
    rw [show N + 1 = 1 + N by omega,
      K.cap_ins_right (p := 1) (q := 1) (m := 2 + N) ht hx
        (by
          have h5 : K.ins 3 y (K.cup 0 w) ∈ K.gr false (2 + 2 + N) :=
            K.ins_mem (t := true) rfl hy hww (by omega)
          convert h5 using 2
          omega) le_rfl (by omega)]
    have h5 : K.cap 1 (K.ins 3 y (K.cup 0 w)) = K.ins 1 y w :=
      (K.cap_ins_left (p := 1) (q := 1) (m := 2) ht hy hww le_rfl (by omega)).trans
        (congrArg (K.ins 1 y) (K.cap_succ_cup (p := 0) hw (by omega)))
    rw [h5]
    exact (K.ins_ins (p := 1) (q := 0) ht (shade_zero true).symm hy hx hw (by omega)
      (Nat.zero_le _)).symm
  rw [h1, h2, show N + 2 = N + 1 + 1 from rfl, contract_succ, K.contract_add N 1 1,
    show 1 + N = N + 1 by omega, contract_succ, contract_zero, h4]
  have hxy : K.ins 0 x y ∈ K.gr true (0 + (N + N)) := by
    convert K.ins_mem (shade_zero true).symm hx hy (Nat.zero_le _) using 2
    omega
  have h6 := K.ins_contract (p := 1) (c := 0) (b := N) ht hxy hw le_rfl (by omega)
  rw [hc, map_smul, LinearMap.smul_apply, show K.ins 1 (K.unit true) w = w from
    K.unit_ins (p := 1) rfl hw (by omega)] at h6
  rw [← h6, map_smul, K.cap_cup_self hu le_rfl, smul_smul, mul_comm]

end SliceCalculus

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {s : Bool} {n : ℕ}

/-- The trace of a product is the full closure of the two boxes. -/
theorem rightTrace_mul_eq (a b : P (s, n)) :
    O.rightTrace (O.mul a b) = (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 (n + n)
      ((subfactorCalculus h).ins 0 (towerSingle (c := (s, n)) a)
        (towerSingle (c := (s, n)) b))) := by
  rw [trace_eq h, SliceCalculus.contract_add, Nat.zero_add]
  congr 2
  have ha := towerSingle_mem (P := P) (c := (s, n)) a
  have hb := towerSingle_mem (P := P) (c := (s, n)) b
  rw [(subfactorCalculus h).ins_zero_comm ha hb ⟨n, two_mul n⟩]
  unfold Operations.mul
  rw [single_act_eq_towerWord h.toIsPlanarAlgebra]
  simp only [Picture.mul, towerWord, List.foldl_cons, foldl_maxes, towerStep, cond_false,
    cond_true]
  rw [towerIns_unit]
  rfl

include h in
/-- The trace of `star x * x` is positive on the shaded side. -/
theorem rightTrace_star_mul_pos_shaded (x : P (true, n)) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ O.rightTrace (O.mul (O.star x) x) = (r : ℂ) := by
  let K := subfactorCalculus h
  set X := towerSingle (c := (true, n)) x
  have hX : X ∈ K.gr true (2 * n) := towerSingle_mem (P := P) (c := (true, n)) x
  have hw : K.cup 0 (K.unit false) ∈ K.gr false 2 := K.cup_mem (K.unit_mem false) le_rfl
  have hX' : K.ins 1 X (K.cup 0 (K.unit false)) ∈ K.gr false (2 + 2 * n) :=
    K.ins_mem rfl hX hw (by omega)
  set c := O.rightTrace (O.mul (O.star x) x)
  have hclosed : K.contract 0 (2 * n) (K.ins 0 (K.adj X) X) = c • K.unit true := by
    have hm : K.contract 0 (2 * n) (K.ins 0 (K.adj X) X) ∈ K.gr true 0 :=
      K.contract_mem (by
        convert K.ins_mem (shade_zero true).symm (K.adj_mem hX) hX (Nat.zero_le _) using 2
        omega) le_rfl
    refine (K.eq_coeff_smul hm).trans (congrArg (· • K.unit true) ?_)
    rw [two_mul, ← towerSingle_star h x]
    exact (rightTrace_mul_eq h _ _).symm
  have key := K.contract_ins_one (K.adj_mem hX) hX hclosed
  have hadj : K.adj (K.ins 1 X (K.cup 0 (K.unit false))) =
      K.ins 1 (K.adj X) (K.cup 0 (K.unit false)) := by
    have hcup : K.adj (K.cup 0 (K.unit false)) = K.cup 0 (K.unit false) := by
      rw [K.adj_cup (K.unit_mem false) le_rfl, K.adj_unit]
    exact (K.adj_ins (p := 1) (t := true) rfl hX hw (by omega)).trans
      (congrArg (K.ins 1 (K.adj X)) hcup)
  have hinj : K.ins 1 X (K.cup 0 (K.unit false)) = 0 → x = 0 := fun h0 =>
    towerSingle_injective ((K.eq_zero_of_ins_one h.pos_delta.ne' hX h0).trans (map_zero _).symm)
  rcases tower_cases hX' with h0 | ⟨k, a, hk, ha⟩
  · exact absurd (hinj h0) hx
  · obtain rfl : k = n + 1 := by omega
    obtain ⟨r, hr, he⟩ := h.positive (n + 1) a fun h0 =>
      hx (hinj (by rw [ha, h0, map_zero]))
    refine ⟨r / δ, div_pos hr h.pos_delta, ?_⟩
    rw [rightTrace_mul_eq h, towerSingle_star h, show n + 1 + (n + 1) = 2 * n + 2 by omega] at he
    change K.coeff (K.contract 0 (2 * n + 2)
      (K.ins 0 (K.adj (towerSingle (c := (false, n + 1)) a)) (towerSingle (c := (false, n + 1)) a)))
      = _ at he
    rw [← ha, hadj, key, map_smul, K.coeff_unit, smul_eq_mul, mul_one] at he
    rw [Complex.ofReal_div, ← he]
    exact (mul_div_cancel_left₀ c (show (δ : ℂ) ≠ 0 by exact_mod_cast h.pos_delta.ne')).symm

end PlanarEmbedding

end
