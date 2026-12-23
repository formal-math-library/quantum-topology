/-
A covering graph of the Dynkin diagram of a Cartan datum of finite type.
-/
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.SemisimpleCoprime

/-!
# The covering graph of a Cartan datum of finite type

The node `i` is covered by the `2 dᵢ` residues modulo `2 dᵢ`.  Residues `m` and `n` over joined
nodes `i` and `k` are joined when `n - m` is `max dᵢ dₖ` modulo `2 min dᵢ dₖ`, so a residue over
`i` has at most `-aᵢₖ` neighbours over `k`.  A positive vector with positive image under the
symmetrised Cartan matrix lifts to the graph, so the form `2 - adjacency` is coercive there.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.edge`
* `QuantumGroup.CartanDatum.IsFiniteType.exists_sum_sq_le_tForm`
-/

open Matrix

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- The two kinds of edges in finite type. -/
theorem IsFiniteType.edge (hC : C.IsFiniteType) {i k : I} (hik : i ≠ k) (h : C.cartan i k ≠ 0) :
    (C.d k ∣ C.d i ∧ C.d k ≤ C.d i ∧ C.cartan i k = -1) ∨
      ∃ m : ℕ, 1 < m ∧ C.d k = m * C.d i ∧ C.cartan i k = -(m : ℤ) := by
  have h4 := hC.cartan_mul_cartan_lt_four hik
  have hsym := C.symm i k
  have hi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hk : (0 : ℤ) < C.d k := by exact_mod_cast C.d_pos k
  have ha : C.cartan i k ≤ -1 := by have := C.cartan_nonpos i k hik; omega
  have ha' : C.cartan k i ≤ -1 := by nlinarith [C.cartan_nonpos k i hik.symm]
  rcases eq_or_lt_of_le ha with e | e
  · have hd : (C.d i : ℤ) = C.d k * (-C.cartan k i) := by rw [e] at hsym; linarith
    refine .inl ⟨Int.natCast_dvd_natCast.1 ⟨_, hd⟩, ?_, e⟩
    have : (C.d k : ℤ) ≤ C.d i := by nlinarith
    exact_mod_cast this
  · have e' : C.cartan k i = -1 := by nlinarith
    refine .inr ⟨(-C.cartan i k).toNat, by omega, ?_, by omega⟩
    have hd : (C.d k : ℤ) = (-C.cartan i k).toNat * C.d i := by
      rw [Int.toNat_of_nonneg (by omega)]
      rw [e'] at hsym
      linarith
    exact_mod_cast hd

omit [DecidableEq I] in
/-- In finite type the symmetrizers of joined nodes divide one another. -/
theorem IsFiniteType.min_dvd_max (hC : C.IsFiniteType) {i k : I} (hik : i ≠ k)
    (h : C.cartan i k ≠ 0) : min (C.d i) (C.d k) ∣ max (C.d i) (C.d k) := by
  rcases hC.edge hik h with ⟨hd, hle, -⟩ | ⟨m, hm, hd, -⟩
  · rwa [min_eq_right hle, max_eq_left hle]
  · have hle : C.d i ≤ C.d k := hd ▸ Nat.le_mul_of_pos_left _ (by omega)
    rw [min_eq_left hle, max_eq_right hle, hd]
    exact dvd_mul_left _ _

/-- A positive vector with positive image under the symmetrised Cartan matrix. -/
theorem IsFiniteType.exists_pos_pairing (hC : C.IsFiniteType) :
    ∃ x : I → ℤ, (∀ i, 0 < x i) ∧ ∀ i, 0 < ∑ k, C.pairing i k * x k := by
  set M : Matrix I I ℤ := Matrix.of C.pairing
  set x : I → ℤ := M.det • (M.adjugate *ᵥ fun _ => 1)
  have hx : ∀ i, (M *ᵥ x) i = M.det ^ 2 := fun i => by
    simp only [x, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_one]
    ring
  have hD : 0 < M.det ^ 2 := pow_two_pos_of_ne_zero hC.det_pairing_ne_zero
  set n : I → ℤ := fun i => max (-x i) 0
  have hle : ∀ i, n i * (M *ᵥ n) i ≤ 0 := fun i => by
    rcases le_or_gt 0 (x i) with h | h
    · simp [n, h]
    · have hn : 0 < n i := lt_max_of_lt_left (neg_pos.2 h)
      have hp : (M *ᵥ (x + n)) i ≤ 0 := by
        refine Finset.sum_nonpos fun k _ => ?_
        rcases eq_or_ne i k with rfl | hik
        · simp [n, max_eq_left (neg_nonneg.2 h.le)]
        · refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
          · exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i k hik)
          · show 0 ≤ x k + max (-x k) 0
            omega
      rw [Matrix.mulVec_add, Pi.add_apply, hx] at hp
      exact mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith)
  have hn : n = 0 := by
    by_contra hne
    have := hC n hne
    rw [rootNorm_eq_dotProduct] at this
    exact absurd (this.trans_le (Finset.sum_nonpos fun i _ => hle i)) (lt_irrefl _)
  have h0 : ∀ i, 0 ≤ x i := fun i => by
    have := congrFun hn i
    simp only [n, Pi.zero_apply] at this
    omega
  refine ⟨x, fun i => lt_of_le_of_ne (h0 i) fun hi => ?_, fun i => lt_of_lt_of_eq hD (hx i).symm⟩
  have : (M *ᵥ x) i ≤ 0 := by
    refine Finset.sum_nonpos fun k _ => ?_
    rcases eq_or_ne i k with rfl | hik
    · simp [← hi]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i k hik)) (h0 k)
  rw [hx] at this
  omega

/-- The vertices of the covering graph. -/
abbrev TVertex (C : CartanDatum I) : Type _ := Σ i, Fin (2 * C.d i)

/-- The adjacency of the covering graph. -/
def tAdjacent (C : CartanDatum I) (u w : C.TVertex) : Prop :=
  u.1 ≠ w.1 ∧ C.cartan u.1 w.1 ≠ 0 ∧
    ((2 * min (C.d u.1) (C.d w.1) : ℕ) : ℤ) ∣
      ((w.2 : ℕ) : ℤ) - (u.2 : ℕ) - (max (C.d u.1) (C.d w.1) : ℕ)

/-- The action of `2 - adjacency`. -/
noncomputable def tAction (C : CartanDatum I) (X : C.TVertex → ℤ) (u : C.TVertex) : ℤ :=
  open scoped Classical in 2 * X u - ∑ w, if C.tAdjacent u w then X w else 0

omit [DecidableEq I] in
theorem IsFiniteType.tAdjacent_symm (hC : C.IsFiniteType) {u w : C.TVertex}
    (h : C.tAdjacent u w) : C.tAdjacent w u := by
  obtain ⟨hne, ha, hdvd⟩ := h
  have hmm := hC.min_dvd_max hne ha
  refine ⟨hne.symm, fun h0 => ha ?_, ?_⟩
  · have hsym := C.symm u.1 w.1
    rw [h0, mul_zero] at hsym
    exact (mul_eq_zero.1 hsym).resolve_left (by exact_mod_cast (C.d_pos u.1).ne')
  · rw [min_comm, max_comm]
    have h2 : ((2 * min (C.d u.1) (C.d w.1) : ℕ) : ℤ) ∣
        ((2 * max (C.d u.1) (C.d w.1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 hmm)
    have e : ((u.2 : ℕ) : ℤ) - (w.2 : ℕ) - (max (C.d u.1) (C.d w.1) : ℕ) =
        -((((w.2 : ℕ) : ℤ) - (u.2 : ℕ) - (max (C.d u.1) (C.d w.1) : ℕ)) +
          ((2 * max (C.d u.1) (C.d w.1) : ℕ) : ℤ)) := by
      push_cast
      ring
    rw [e]
    exact dvd_neg.2 (dvd_add hdvd h2)

omit [DecidableEq I] in
open scoped Classical in
/-- A residue over `i` has at most `-aᵢₖ` neighbours over `k`. -/
theorem IsFiniteType.card_tAdjacent_le (hC : C.IsFiniteType) (u : C.TVertex) {k : I}
    (hk : k ≠ u.1) :
    ((Finset.univ.filter fun n : Fin (2 * C.d k) => C.tAdjacent u ⟨k, n⟩).card : ℤ) ≤
      -C.cartan u.1 k := by
  by_cases ha : C.cartan u.1 k = 0
  · rw [Finset.filter_false_of_mem fun n _ h => h.2.1 ha]
    simp [ha]
  rcases hC.edge hk.symm ha with ⟨-, hle, e⟩ | ⟨m, hm, hd, e⟩
  · rw [e, neg_neg]
    norm_cast
    refine Finset.card_le_one.2 fun a haf b hbf => Fin.ext ?_
    have h₁ := (Finset.mem_filter.1 haf).2.2.2
    have h₂ := (Finset.mem_filter.1 hbf).2.2.2
    dsimp only at h₁ h₂
    rw [min_eq_right hle] at h₁ h₂
    have h₃ := dvd_sub h₁ h₂
    have : ((a : ℕ) : ℤ) - (b : ℕ) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (by simpa using h₃) ?_
      have := a.2; have := b.2
      rw [abs_lt]; omega
    omega
  · rw [e, neg_neg]
    norm_cast
    have hle : C.d u.1 ≤ C.d k := hd ▸ Nat.le_mul_of_pos_left _ (by omega)
    have hpos := C.d_pos u.1
    rw [← Finset.card_range m]
    refine Finset.card_le_card_of_injOn (fun n => (n : ℕ) / (2 * C.d u.1))
      (fun n _ => Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)) ?_
    · calc (n : ℕ) < 2 * C.d k := n.2
        _ = m * (2 * C.d u.1) := by rw [hd]; ring
    intro a haf b hbf hab
    have h₁ := (Finset.mem_filter.1 haf).2.2.2
    have h₂ := (Finset.mem_filter.1 hbf).2.2.2
    dsimp only at h₁ h₂ hab
    rw [min_eq_left hle] at h₁ h₂
    have h₃ := dvd_sub h₁ h₂
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h₃
    refine Fin.ext ?_
    have h₄ : (a : ℕ) % (2 * C.d u.1) = (b : ℕ) % (2 * C.d u.1) :=
      (Nat.modEq_iff_dvd.2 h₃).symm
    rw [← Nat.div_add_mod (a : ℕ) (2 * C.d u.1), ← Nat.div_add_mod (b : ℕ) (2 * C.d u.1), h₄, hab]

open scoped Classical in
/-- The form `2 - adjacency` of the covering graph is coercive. -/
theorem IsFiniteType.exists_sum_sq_le_tForm (hC : C.IsFiniteType) :
    ∃ S : ℕ, ∀ X : C.TVertex → ℤ, ∑ u, X u ^ 2 ≤ S * ∑ u, X u * C.tAction X u := by
  obtain ⟨x, hx, hMx⟩ := hC.exists_pos_pairing
  refine ⟨(∑ i, x i).toNat, fun X => ?_⟩
  rw [Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => (hx i).le)]
  let v : C.TVertex → ℚ := fun u => x u.1
  have hv : ∀ u, 0 < v u := fun u => Int.cast_pos.2 (hx u.1)
  let A : C.TVertex → C.TVertex → ℚ := fun u w => if C.tAdjacent u w then 1 else 0
  have hA : ∀ u w, A u w = A w u := fun u w =>
    if_congr ⟨hC.tAdjacent_symm, hC.tAdjacent_symm⟩ rfl rfl
  have hA0 : ∀ u w, 0 ≤ A u w := fun u w => by simp only [A]; split_ifs <;> norm_num
  let Y : C.TVertex → ℚ := fun u => X u
  have hrow : ∀ u, ∑ w, A u w * v w ≤ 2 * v u - 1 := by
    intro u
    have h1 : ∑ w, A u w * v w ≤ ∑ k, (if k = u.1 then 0 else -(C.cartan u.1 k : ℚ)) * x k := by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [A, v, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      split_ifs with hk
      · rw [Finset.filter_false_of_mem fun n _ h => h.1 hk.symm]
        simp
      · refine mul_le_mul_of_nonneg_right ?_ (Int.cast_pos.2 (hx k)).le
        exact_mod_cast hC.card_tAdjacent_le u hk
    refine h1.trans ?_
    have h2 : 1 ≤ ∑ k, C.cartan u.1 k * x k := by
      have h := hMx u.1
      simp only [pairing, mul_assoc, ← Finset.mul_sum] at h
      exact (pos_iff_pos_of_mul_pos h).1 (by exact_mod_cast C.d_pos u.1)
    have h3 : (1 : ℚ) ≤ ∑ k, (C.cartan u.1 k : ℚ) * x k := by exact_mod_cast h2
    have h4 : ∑ k, (if k = u.1 then 0 else -(C.cartan u.1 k : ℚ)) * x k =
        2 * v u - ∑ k, (C.cartan u.1 k : ℚ) * x k := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_eq_single u.1]
      · simp [v, C.cartan_diag]
      · intro k _ hk; simp [hk]
      · simp
    linarith
  have hamgm : ∑ u, ∑ w, A u w * (Y u * Y w) ≤ ∑ u, Y u ^ 2 / v u * ∑ w, A u w * v w := by
    have hpair : ∀ u w, 2 * (A u w * (Y u * Y w)) ≤
        Y u ^ 2 / v u * (A u w * v w) + Y w ^ 2 / v w * (A w u * v u) := fun u w => by
      have hu := hv u
      have hw := hv w
      have hsq : 0 ≤ A u w * ((Y u * v w - Y w * v u) ^ 2 / (v u * v w)) :=
        mul_nonneg (hA0 u w) (by positivity)
      have e : A u w * ((Y u * v w - Y w * v u) ^ 2 / (v u * v w)) =
          Y u ^ 2 / v u * (A u w * v w) + Y w ^ 2 / v w * (A w u * v u) -
            2 * (A u w * (Y u * Y w)) := by
        rw [hA w u]
        field_simp
        ring
      linarith
    have h := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hpair u w
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [Finset.sum_comm (f := fun u w => Y w ^ 2 / v w * (A w u * v u))] at h
    simp only [← Finset.mul_sum] at h
    linarith
  have hS : ∀ u : C.TVertex, v u ≤ ((∑ i, x i : ℤ) : ℚ) := fun u =>
    Int.cast_le.2 (Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ u.1))
  have hform : ((∑ u, X u * C.tAction X u : ℤ) : ℚ) =
      2 * ∑ u, Y u ^ 2 - ∑ u, ∑ w, A u w * (Y u * Y w) := by
    push_cast [tAction, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_sub, Finset.mul_sum]
    refine congrArg₂ (· - ·) (by simp only [Y]; ring) (Finset.sum_congr rfl fun w _ => ?_)
    simp only [A, Y]
    split_ifs <;> simp
  have hbound : ∑ u, Y u ^ 2 / v u ≤ ((∑ u, X u * C.tAction X u : ℤ) : ℚ) := by
    rw [hform]
    refine le_trans ?_ (sub_le_sub_left hamgm _)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    calc Y u ^ 2 / v u = Y u ^ 2 / v u * (2 * v u - (2 * v u - 1)) := by ring
      _ ≤ Y u ^ 2 / v u * (2 * v u - ∑ w, A u w * v w) :=
        mul_le_mul_of_nonneg_left (by linarith [hrow u]) (div_nonneg (sq_nonneg _) (hv u).le)
      _ = 2 * Y u ^ 2 - Y u ^ 2 / v u * ∑ w, A u w * v w := by
        rw [mul_sub]
        field_simp [(hv u).ne']
  have hmain : ((∑ u, X u ^ 2 : ℤ) : ℚ) ≤
      ((∑ i, x i : ℤ) : ℚ) * ((∑ u, X u * C.tAction X u : ℤ) : ℚ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound
      (Int.cast_nonneg (Finset.sum_nonneg fun i _ => (hx i).le)))
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← mul_div_assoc, le_div_iff₀ (hv u), mul_comm]
    have := hS u
    push_cast at this
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  exact_mod_cast hmain

end QuantumGroup.CartanDatum
