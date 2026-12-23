/-
The value of the moment map factor of one arrow on a row vector of the quantum plane.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgePowers

/-!
# A row vector against an edge pair

Let `z` be a row with quantum plane relations, exchanging with the matrices of an edge pair `(X, D)`
through the R-matrix, and `Y = 1 + c X D`, `c = q - q⁻¹`. At a root of unity the `ℓ`-th powers of
the entries of `z X` and of `z Y` are sums of products of `ℓ`-th powers, with no mixed monomials.

Route: the source does not compute these powers, taking the loop case from character varieties;
here one summand is split off at a time by the telescoping identity of `pow_add_smul_mul`.

* `QuantumGroup.QuiverFrobenius.IsEdgeRow`: the hypotheses on `z`.
* `QuantumGroup.QuiverFrobenius.IsEdgeRow.row_exchange`, `row_z`, `d_row`: the relations of `z X`.
* `QuantumGroup.QuiverFrobenius.IsEdgeRow.pow_row`, `pow_momentFactor`: the values.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {N M ℓ : ℕ}

/-- A row of the quantum plane that exchanges with the two matrices of an arrow at its source. -/
structure IsEdgeRow (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B)
    (z : Matrix (Fin 1) (Fin N) B) : Prop where
  plane : ∀ j l, j < l → z 0 j * z 0 l = (q : k) • (z 0 l * z 0 j)
  cross_x : legOne X 1 * legTwo M z = legTwo N z * rMat21 q N * legOne X N
  cross_d : legOne D 1 * legTwo N z = legTwo M z * legOne D N * rMat21 q⁻¹ N

variable {q} {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}
  {z : Matrix (Fin 1) (Fin N) B}

/-- The sum over the indices from `n` on splits off its first term. -/
theorem sum_filter_le_succ {A : Type*} [AddCommMonoid A] (f : Fin N → A) (n : Fin N) :
    ∑ t ∈ univ.filter (fun t : Fin N => (n : ℕ) ≤ t), f t = (∑ t ∈ Ioi n, f t) + f n := by
  rw [add_comm, ← Finset.sum_insert (show n ∉ Ioi n by simp)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp [le_iff_eq_or_lt, Fin.val_inj]

namespace IsEdgeRow

variable (hz : IsEdgeRow q X D z)
include hz

theorem x_z (i j : Fin N) (a : Fin M) :
    X i a * z 0 j = glRDiag q i j • (z 0 j * X i a) +
      if j = i then ((q : k) - ↑q⁻¹) • ∑ s ∈ Ioi i, z 0 s * X s a else 0 := by
  have h' := congrFun (congrFun hz.cross_x (i, 0)) (a, j)
  rw [legOne_mul_legTwo_apply, Matrix.mul_assoc, Matrix.mul_apply] at h'
  refine h'.trans ?_
  simp only [rMat21_mul_apply, kronecker_one_apply, one_kronecker_apply, Prod.swap, mul_add,
    mul_smul_comm, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero, smul_ite,
    smul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  simp only [glROff, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi,
    Finset.smul_sum]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem d_z (p : Fin M) (a j : Fin N) :
    D p a * z 0 j =
      glRDiag q⁻¹ a j • (z 0 j * D p a) + glROff q⁻¹ a j • (z 0 a * D p j) := by
  have h' := congrFun (congrFun hz.cross_d (p, 0)) (a, j)
  rw [legOne_mul_legTwo_apply, mul_rMat21_apply] at h'
  simpa only [legTwo_mul_legOne_apply, glRDiag_swap q⁻¹ j a] using h'

theorem row_z (a : Fin M) (l : Fin N) :
    (z * X) 0 a * z 0 l = (q : k) • (z 0 l * (z * X) 0 a) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc, hz.x_z _ l,
    mul_add, mul_smul_comm, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.smul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => l < i), Finset.filter_lt_eq_Ioi,
    add_assoc, ← Finset.sum_filter_add_sum_filter_not univ (fun i => l < i)
      (fun i => (q : k) • (z 0 l * (z 0 i * X i a))), Finset.filter_lt_eq_Ioi, add_comm
      (∑ x ∈ univ.filter (fun i => ¬l < i), _), ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hli := Finset.mem_Ioi.1 hi
    simp only [glRDiag, hli.ne', if_false, one_smul, ← mul_assoc,
      smul_exchange (hz.plane l i hli), smul_mul_assoc]
    module
  · refine Finset.sum_congr rfl fun i hi => ?_
    rcases (not_lt.1 (Finset.mem_filter.1 hi).2).lt_or_eq with hil | rfl
    · simp only [glRDiag, hil.ne, if_false, one_smul, ← mul_assoc, hz.plane i l hil, smul_mul_assoc]
    · simp [glRDiag]

variable (h : IsEdgePair q X D)
include h

/-- The entries of `z X` form a quantum plane. -/
theorem row_exchange {a b : Fin M} (hab : a < b) :
    (z * X) 0 a * (z * X) 0 b = (q : k) • ((z * X) 0 b * (z * X) 0 a) := by
  have e : ∀ c d : Fin M, (z * X) 0 c * (z * X) 0 d =
      (q : k) • ∑ p : Fin N × Fin N, z 0 p.1 * z 0 p.2 * (X p.2 c * X p.1 d) := by
    intro c d
    rw [Matrix.mul_apply (M := z) (k := d), Finset.mul_sum, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, hz.row_z, smul_mul_assoc, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_assoc]
  rw [e, e]
  congr 1
  rw [Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have key : ∀ i l : Fin N, i < l →
      z 0 l * z 0 i * (X i a * X l b) - (q : k) • (z 0 l * z 0 i * (X i b * X l a)) +
        (z 0 i * z 0 l * (X l a * X i b) - (q : k) • (z 0 i * z 0 l * (X l b * X i a))) = 0 := by
    intro i l hil
    rw [hz.plane i l hil, exch_anti h.xx hil hab, (exch_commute h.xx hil hab).eq]
    have hc : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
    simp only [smul_mul_assoc, mul_add, mul_smul_comm, smul_smul]
    match_scalars <;> grind
  have diag : ∀ i : Fin N,
      z 0 i * z 0 i * (X i a * X i b) - (q : k) • (z 0 i * z 0 i * (X i b * X i a)) = 0 := by
    intro i
    rw [exch_same_row h.xx i hab, mul_smul_comm, sub_self]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun p _ => Finset.mem_univ _)
    (fun p _ => Prod.swap_swap p)
  · rintro ⟨l, i⟩ -
    rcases lt_trichotomy i l with hil | rfl | hil
    · exact key i l hil
    · simp only [Prod.swap, diag i, add_zero]
    · rw [add_comm]
      exact key l i hil
  · rintro ⟨l, i⟩ - hne heq
    obtain rfl : i = l := congrArg Prod.fst heq
    exact hne (diag i)

/-- An entry of `D` against an entry of `z X`. -/
theorem d_row (b : Fin M) (l : Fin N) (a : Fin M) :
    D b l * (z * X) 0 a = glRDiag q a b • ((z * X) 0 a * D b l) +
      if a = b then ((q : k) - ↑q⁻¹) • (∑ t ∈ Ioi a, (z * X) 0 t * D t l) + z 0 l else 0 := by
  have hl : D b l * (z * X) 0 a = (∑ i ∈ univ.erase l, z 0 i * (D b l * X i a)) +
      z 0 l * ((↑q⁻¹ : k) • (D b l * X l a) +
        (↑q⁻¹ - (q : k)) • ∑ i ∈ Iio l, D b i * X i a) := by
    simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, hz.d_z b l, add_mul, smul_mul_assoc,
      Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ l), mul_add, mul_smul_comm, mul_smul_comm,
      Finset.mul_sum, Finset.smul_sum]
    simp only [glROff, inv_inv, ite_smul, zero_smul, ← Finset.sum_filter,
      Finset.filter_gt_eq_Iio, glRDiag, if_true, ← mul_assoc, add_assoc]
    rw [add_left_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      simp [Ne.symm (Finset.ne_of_mem_erase hi)]
  rw [hl]
  rcases eq_or_ne a b with rfl | hab
  · rw [h.sameIndex_both l a, if_pos rfl]
    have he : ∀ i ∈ univ.erase l, z 0 i * (D a l * X i a) = (q : k) • (z 0 i * (X i a * D a l)) +
        ((q : k) - ↑q⁻¹) • ∑ t ∈ Ioi a, z 0 i * (X i t * D t l) := fun i hi => by
      rw [h.sameIndex_col (Finset.ne_of_mem_erase hi) a, mul_add, mul_smul_comm, mul_smul_comm,
        Finset.mul_sum]
    rw [Finset.sum_congr rfl he, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm,
      Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, Finset.mul_sum]
    simp only [glRDiag, if_true, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Ioi a), ← Finset.sum_erase_add univ _ (Finset.mem_univ l),
      ← Finset.sum_erase_add univ (fun i => ∑ t ∈ Ioi a, z 0 i * (X i t * D t l))
        (Finset.mem_univ l), smul_add, smul_add]
    abel
  · rw [if_neg hab, add_zero, ← h.sameIndex_row l hab, glRDiag, if_neg hab, one_smul,
      Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_erase_add univ _ (Finset.mem_univ l),
      mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, (h.commute_entries (Finset.ne_of_mem_erase hi) hab).eq]

variable (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
include hℓ h1 hq

/-- `(z X)ₐ ^ ℓ = ∑ᵢ zᵢ ^ ℓ xᵢₐ ^ ℓ`. -/
theorem pow_row (a : Fin M) : (z * X) 0 a ^ ℓ = ∑ i, z 0 i ^ ℓ * X i a ^ ℓ := by
  set c : k := (q : k) - ↑q⁻¹ with hc
  have hc0 : c ^ ℓ ≠ 0 := by
    refine pow_ne_zero _ fun e => (pow_two_ne_one hℓ h1 hq).1 ?_
    rw [hc, sub_eq_zero] at e
    rw [pow_two]
    nth_rw 2 [e]
    exact q.mul_inv
  suffices hm : ∀ r n, n + r = N →
      (∑ i ∈ univ.filter (fun i : Fin N => n ≤ i), z 0 i * X i a) ^ ℓ =
        ∑ i ∈ univ.filter (fun i : Fin N => n ≤ i), z 0 i ^ ℓ * X i a ^ ℓ by
    simpa [Matrix.mul_apply] using hm N 0 (zero_add N)
  intro r
  induction r with
  | zero =>
    intro n hn
    rw [Finset.filter_false_of_mem fun i _ => by omega]
    simp [hℓ.pos.ne']
  | succ r ih =>
    intro n hn
    obtain ⟨i, rfl⟩ : ∃ i : Fin N, (i : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
    rw [sum_filter_le_succ _ i, sum_filter_le_succ _ i]
    have hf : univ.filter (fun t : Fin N => (i : ℕ) + 1 ≤ t) = Ioi i := by
      ext t
      simp
    have hW := ih ((i : ℕ) + 1) (by omega)
    rw [hf] at hW
    set W := ∑ t ∈ Ioi i, z 0 t * X t a with hWdef
    have hdu : X i a * z 0 i = (q : k) • (z 0 i * X i a) + c • W := by
      simpa [glRDiag, hc, hWdef] using hz.x_z i i a
    have hzW : z 0 i * (c • W) = (q : k) • (c • W * z 0 i) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_comm, hWdef]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hit := Finset.mem_Ioi.1 ht
      have ht' : X t a * z 0 i = z 0 i * X t a := by
        simpa [glRDiag, hit.ne, hit.ne'] using hz.x_z t i a
      rw [← mul_assoc, hz.plane i t hit, smul_mul_assoc, mul_assoc, ← ht', mul_assoc]
    have hxW : X i a * (c • W) = (↑q⁻¹ : k) • (c • W * X i a) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_comm, hWdef]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hit := Finset.mem_Ioi.1 ht
      have ht' : X i a * z 0 t = z 0 t * X i a := by
        simpa [glRDiag, hit.ne, hit.ne'] using hz.x_z i t a
      rw [← mul_assoc, ht', mul_assoc, smul_exchange (exch_same_col h.xx hit a), mul_smul_comm,
        mul_assoc]
    have key := pow_add_smul_mul q hℓ hq hdu hzW hxW
    rw [← hc, ← smul_add, smul_pow, smul_pow, ← smul_add] at key
    rw [← hW, ← inv_smul_smul₀ hc0 ((W + z 0 i * X i a) ^ ℓ), key, inv_smul_smul₀ hc0]

omit h1 in
/-- `(z Y)ⱼ ^ ℓ = zⱼ ^ ℓ + c ^ ℓ ∑ₐ (z X)ₐ ^ ℓ dₐⱼ ^ ℓ` for `Y = 1 + c X D`. -/
theorem pow_momentFactor (j : Fin N) :
    (z * ((1 : Matrix (Fin N) (Fin N) B) + ((q : k) - ↑q⁻¹) • (X * D))) 0 j ^ ℓ =
      z 0 j ^ ℓ + ((q : k) - ↑q⁻¹) ^ ℓ • ∑ a, (z * X) 0 a ^ ℓ * D a j ^ ℓ := by
  set c : k := (q : k) - ↑q⁻¹ with hc
  set u := fun a => (z * X) 0 a with hu
  have hY : (z * ((1 : Matrix (Fin N) (Fin N) B) + c • (X * D))) 0 j =
      z 0 j + c • ∑ a, u a * D a j := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply]
  suffices hm : ∀ r n, n + r = M →
      (z 0 j + c • ∑ a ∈ univ.filter (fun a : Fin M => n ≤ a), u a * D a j) ^ ℓ =
        z 0 j ^ ℓ + c ^ ℓ • ∑ a ∈ univ.filter (fun a : Fin M => n ≤ a), u a ^ ℓ * D a j ^ ℓ by
    rw [hY]
    simpa [hu] using hm M 0 (zero_add M)
  intro r
  induction r with
  | zero =>
    intro n hn
    rw [Finset.filter_false_of_mem fun i _ => by omega]
    simp
  | succ r ih =>
    intro n hn
    obtain ⟨a, rfl⟩ : ∃ a : Fin M, (a : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
    rw [sum_filter_le_succ _ a, sum_filter_le_succ _ a]
    have hf : univ.filter (fun t : Fin M => (a : ℕ) + 1 ≤ t) = Ioi a := by
      ext t
      simp
    have hW := ih ((a : ℕ) + 1) (by omega)
    rw [hf] at hW
    set S := ∑ t ∈ Ioi a, u t * D t j with hS
    have hdu : D a j * u a = (q : k) • (u a * D a j) + (z 0 j + c • S) := by
      have := hz.d_row h a j a
      rw [if_pos rfl, glRDiag, if_pos rfl] at this
      rw [this, add_comm (c • _) (z 0 j)]
    have hue : u a * (z 0 j + c • S) = (q : k) • ((z 0 j + c • S) * u a) := by
      rw [mul_add, add_mul, smul_add, hz.row_z a j]
      congr 1
      rw [mul_smul_comm, smul_mul_assoc, smul_comm, hS]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat := Finset.mem_Ioi.1 ht
      have ht' : D t j * u a = u a * D t j := by
        simpa [glRDiag, hu, hat.ne, hat.ne'] using hz.d_row h t j a
      rw [← mul_assoc, hz.row_exchange h hat, smul_mul_assoc, mul_assoc, ← ht', mul_assoc]
    have hde : D a j * (z 0 j + c • S) = (↑q⁻¹ : k) • ((z 0 j + c • S) * D a j) := by
      rw [mul_add, add_mul, smul_add]
      congr 1
      · simpa [glRDiag, glROff] using hz.d_z a j j
      rw [mul_smul_comm, smul_mul_assoc, smul_comm, hS]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat := Finset.mem_Ioi.1 ht
      have ht' : D a j * u t = u t * D a j := by
        simpa [glRDiag, hu, hat.ne, hat.ne'] using hz.d_row h a j t
      rw [← mul_assoc, ht', mul_assoc, smul_exchange (exch_same_col h.dd hat j), mul_smul_comm,
        mul_assoc]
    have key := pow_add_smul_mul q hℓ hq hdu hue hde
    rw [hW, add_assoc (z 0 j), ← smul_add, add_assoc (z 0 j ^ ℓ), ← smul_add] at key
    exact key

/-- `(z Y)ⱼ ^ ℓ = ∑ᵢ zᵢ ^ ℓ (δᵢⱼ + c ^ ℓ ∑ₐ xᵢₐ ^ ℓ dₐⱼ ^ ℓ)`. -/
theorem pow_momentFactor_eq_sum (j : Fin N) :
    (z * ((1 : Matrix (Fin N) (Fin N) B) + ((q : k) - ↑q⁻¹) • (X * D))) 0 j ^ ℓ =
      ∑ i, z 0 i ^ ℓ * ((if i = j then 1 else 0) +
        ((q : k) - ↑q⁻¹) ^ ℓ • ∑ a, X i a ^ ℓ * D a j ^ ℓ) := by
  rw [hz.pow_momentFactor h hℓ hq j]
  simp only [hz.pow_row h hℓ h1 hq, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum, mul_smul_comm,
    mul_assoc, Finset.smul_sum]
  rw [Finset.sum_comm]

end IsEdgeRow

end QuantumGroup.QuiverFrobenius
