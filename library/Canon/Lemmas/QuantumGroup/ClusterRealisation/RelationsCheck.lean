import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPathValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.PathSumForm
import Canon.Lemmas.QuantumGroup.QCommutingSums
import Canon.QuantumGroup.BorelDouble

/-!
# The cluster images satisfy the relations of `D_q(𝔟)`

The multiples of the path sums by scalars of product `-1`, `imageK` and `imageK'` in the quantum
torus of the `D_n`-quiver satisfy the defining relations of the Drinfeld double of the quantum Borel subalgebra, so there is
an algebra homomorphism with these values, and the products of `imageK` and `imageK'` at one node
are central monomials.  All relations are read off the values of the form on path exponents.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein Skein.QuantumTorus

variable {n : ℕ}

/-- The entries of the Cartan matrix of type `A` by cases. -/
theorem cartanA_apply (i j : Fin n) :
    CartanMatrix.A n i j = if (i : ℕ) = j then 2
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]

/-- The Cartan matrix of type `A` is unchanged by the diagram involution. -/
theorem cartanA_rev (i j : Fin n) : CartanMatrix.A n i.rev j.rev = CartanMatrix.A n i j := by
  have := i.isLt
  have := j.isLt
  simp only [cartanA_apply, Fin.val_rev]
  (repeat' split) <;> omega

/-- The Cartan matrix of type `A` is symmetric. -/
theorem cartanA_comm (i j : Fin n) : CartanMatrix.A n j i = CartanMatrix.A n i j := by
  simp only [cartanA_apply]
  (repeat' split) <;> omega

/-- A whole path against a proper piece of a path on the same side gives the Cartan matrix. -/
theorem form_full_piece_same (s : Bool) (i i' : Fin n) {J : ℕ} (hJ : J < 2 * i' + 2) :
    quiverForm (discMatrix n) (pathExponent s i (2 * i + 3))
        (pathExponent s i' (J + 1)) =
      CartanMatrix.A n i i' := by
  rw [cartanA_apply]
  rcases (show (i : ℕ) = i' ∨ (i' : ℕ) = i + 1 ∨ (i : ℕ) = i' + 1 ∨ (i : ℕ) + 1 < i' ∨
      (i' : ℕ) + 1 < i by omega) with h | h | h | h | h
  · obtain rfl := Fin.ext h
    rw [form_discMatrix_swap, form_pathExponent_self s i (J' := 2 * i + 2) hJ le_rfl, if_pos rfl]
    rfl
  · rw [form_discMatrix_swap,
      form_pathExponent_succ s i i' h (J := 2 * i + 2) le_rfl (J' := J) hJ.le]
    simp (disch := omega) only [if_pos, if_neg, true_and]
  · rw [form_pathExponent_succ s i' i h (J' := 2 * i + 2) hJ.le le_rfl]
    simp (disch := omega) only [if_pos, if_neg, and_true]
  all_goals
    rw [form_pathExponent_far s i i' (by omega) (J := 2 * i + 2) le_rfl hJ.le]
    simp (disch := omega) only [if_neg]

/-- A whole path against a proper piece of a path on the other side gives minus the Cartan
matrix, with the index of the other side reversed. -/
theorem form_full_piece_opposite (s : Bool) (i i' : Fin n) {J : ℕ} (hJ : J < 2 * i' + 2) :
    quiverForm (discMatrix n) (pathExponent s i (2 * i + 3))
        (pathExponent (!s) i' (J + 1)) =
      -CartanMatrix.A n i i'.rev := by
  have := i.isLt
  have := i'.isLt
  rw [cartanA_apply, Fin.val_rev,
    form_pathExponent_cross s i i' (J := 2 * i + 2) le_rfl hJ.le]
  rcases (show (i : ℕ) + i' + 2 < n ∨ (i : ℕ) + i' + 2 = n ∨ (i : ℕ) + i' + 1 = n ∨
      (i : ℕ) + i' = n ∨ n < (i : ℕ) + i' by omega) with h | h | h | h | h <;>
    simp (disch := omega) only [if_pos, if_neg, and_true, if_true] <;> omega

/-- Two whole paths are orthogonal. -/
theorem form_full_full (s t : Bool) (i i' : Fin n) :
    quiverForm (discMatrix n) (pathExponent s i (2 * i + 3))
      (pathExponent t i' (2 * i' + 3)) = 0 := by
  have := i.isLt
  have := i'.isLt
  obtain rfl | rfl : t = s ∨ t = !s := by cases s <;> cases t <;> simp
  · rcases (show (i : ℕ) = i' ∨ (i' : ℕ) = i + 1 ∨ (i : ℕ) = i' + 1 ∨ (i : ℕ) + 1 < i' ∨
        (i' : ℕ) + 1 < i by omega) with h | h | h | h | h
    · obtain rfl := Fin.ext h
      have h' := form_discMatrix_swap (pathExponent t i (2 * i + 3))
        (pathExponent t i (2 * i + 3))
      omega
    · rw [form_discMatrix_swap,
        form_pathExponent_succ t i i' h (J := 2 * i + 2) le_rfl (J' := 2 * i' + 2) le_rfl,
        if_pos ⟨rfl, rfl⟩, neg_zero]
    · rw [form_pathExponent_succ t i' i h (J := 2 * i' + 2) le_rfl (J' := 2 * i + 2) le_rfl,
        if_pos ⟨rfl, rfl⟩]
    all_goals
      exact form_pathExponent_far t i i' (by omega) (J := 2 * i + 2) le_rfl
        (J' := 2 * i' + 2) le_rfl
  · rw [form_pathExponent_cross s i i' (J := 2 * i + 2) le_rfl (J' := 2 * i' + 2) le_rfl]
    rcases (show (i : ℕ) + i' + 2 < n ∨ (i : ℕ) + i' + 2 = n ∨ (i : ℕ) + i' + 1 = n ∨
        (i : ℕ) + i' = n ∨ n < (i : ℕ) + i' by omega) with h | h | h | h | h <;>
      simp (disch := omega) only [if_pos, if_neg, and_true, if_true] <;> omega

/-- The piece with one vertex more. -/
theorem pathExponent_succ (s : Bool) (i : Fin n) {J : ℕ} (hJ : J < 2 * i + 3) :
    pathExponent s i (J + 1) = pathExponent s i J + Pi.single (pathVertex s i ⟨J, hJ⟩) 1 := by
  have : (Finset.univ.filter fun l : Fin (2 * (i : ℕ) + 3) => l.val < J + 1) =
      insert ⟨J, hJ⟩ (Finset.univ.filter fun l : Fin (2 * (i : ℕ) + 3) => l.val < J) := by
    ext l
    simp [Fin.ext_iff]
    omega
  rw [pathExponent, pathExponent, this, Finset.sum_insert (by simp), add_comm]

/-- The empty piece. -/
theorem pathExponent_zero (s : Bool) (i : Fin n) : pathExponent s i 0 = 0 :=
  Finset.sum_eq_zero fun _ hl => absurd (Finset.mem_filter.1 hl).2 (Nat.not_lt_zero _)

/-- Every vertex of the quiver lies on a path. -/
theorem exists_eq_pathVertex (u : DiscVertex n) :
    ∃ (s : Bool) (i : Fin n) (l : Fin (2 * (i : ℕ) + 3)), u = pathVertex s i l := by
  have := u.point.sum_eq
  have := u.point.y_lt
  have := u.pos
  refine ⟨u.side, ⟨n - u.point.y, by omega⟩, ⟨u.point.x, by dsimp only; omega⟩, ?_⟩
  unfold pathVertex
  rw [dif_pos (by dsimp only; omega)]
  ext <;> dsimp only <;> omega

/-- The exponent of the image of `K i K' i` is orthogonal to every piece of a path. -/
theorem form_exponentKK'_piece (i : Fin n) (s : Bool) (j : Fin n) {J : ℕ} (hJ : J ≤ 2 * j + 3) :
    quiverForm (discMatrix n) (exponentK i) (pathExponent s j J) +
      quiverForm (discMatrix n) (exponentK' i) (pathExponent s j J) = 0 := by
  rcases J with _ | J
  · rw [pathExponent_zero, map_zero, map_zero, add_zero]
  rw [exponentK, exponentK']
  rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hJ : J ≤ 2 * j + 2) with rfl | hlt
  · rw [form_full_full, form_full_full, add_zero]
  cases s
  · have ho := form_full_piece_opposite true i.rev j hlt
    rw [Bool.not_true] at ho
    rw [form_full_piece_same false i j hlt, ho, cartanA_rev, add_neg_cancel]
  · have ho := form_full_piece_opposite false i j hlt
    rw [Bool.not_false] at ho
    rw [form_full_piece_same true i.rev j hlt, ho, ← cartanA_rev i.rev j, Fin.rev_rev,
      neg_add_cancel]

/-- The exponent of the image of `K i K' i` is orthogonal to the whole lattice. -/
theorem form_exponentK_add_exponentK' (i : Fin n) (x : DiscVertex n → ℤ) :
    quiverForm (discMatrix n) (exponentK i + exponentK' i) x = 0 := by
  generalize hg : quiverForm (discMatrix n) (exponentK i + exponentK' i) = g
  have hpath : ∀ (s : Bool) (j : Fin n) (J : ℕ), J ≤ 2 * j + 3 →
      g (pathExponent s j J) = 0 := fun s j J hJ => by
    rw [← hg, map_add, AddMonoidHom.add_apply]
    exact form_exponentKK'_piece i s j hJ
  clear hg
  rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  obtain ⟨s, j, l, hu⟩ := exists_eq_pathVertex u
  have h1 : g (Pi.single u 1) = 0 := by
    have := congrArg g (pathExponent_succ s j l.isLt)
    rw [map_add, hpath s j _ l.isLt, hpath s j _ l.isLt.le, zero_add] at this
    rw [hu]
    exact this.symm
  have h2 : (Pi.single u (x u) : DiscVertex n → ℤ) = x u • Pi.single u 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h2, map_zsmul, h1, smul_zero]

section Torus

variable {k : Type*} [Field k] (v : kˣ)

/-- Two monomials commute up to `q` to the value of the form, for `q = v ^ 2`. -/
theorem e_mul_e_disc (a b : DiscVertex n → ℤ) :
    e v (quiverForm (discMatrix n)) a * e v (quiverForm (discMatrix n)) b =
      (((v ^ 2) ^ quiverForm (discMatrix n) a b : kˣ) : k) •
        (e v (quiverForm (discMatrix n)) b * e v (quiverForm (discMatrix n)) a) := by
  rw [e_mul_e_skew (fun a b => form_discMatrix_swap a b), zpow_mul]
  rfl

/-- The sum of the monomials of the proper pieces of a path. -/
theorem sum_Icc_pathExponent (s : Bool) (i : Fin n) :
    ∑ j ∈ Finset.Icc 1 (2 * (i : ℕ) + 2),
        e v (quiverForm (discMatrix n)) (pathExponent s i j) =
      ∑ J ∈ Finset.range (2 * (i : ℕ) + 2),
        e v (quiverForm (discMatrix n)) (pathExponent s i (J + 1)) := by
  rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_add' (fun j => e v (quiverForm (discMatrix n)) (pathExponent s i j))]

/-- A whole path moves past the sum of a path on the same side by the Cartan matrix. -/
theorem full_mul_sum_same (s : Bool) (i i' : Fin n) :
    e v (quiverForm (discMatrix n)) (pathExponent s i (2 * i + 3)) *
        ∑ J ∈ Finset.range (2 * (i' : ℕ) + 2),
          e v (quiverForm (discMatrix n)) (pathExponent s i' (J + 1)) =
      (((v ^ 2) ^ CartanMatrix.A n i i' : kˣ) : k) •
        ((∑ J ∈ Finset.range (2 * (i' : ℕ) + 2),
            e v (quiverForm (discMatrix n)) (pathExponent s i' (J + 1))) *
          e v (quiverForm (discMatrix n)) (pathExponent s i (2 * i + 3))) :=
  QCommutingSums.mul_sum_of_forall_eq_smul _ _ _ _ fun J hJ => by
    rw [e_mul_e_disc, form_full_piece_same s i i' (Finset.mem_range.1 hJ)]

/-- A whole path moves past the sum of a path on the other side by minus the Cartan matrix. -/
theorem full_mul_sum_opposite (s : Bool) (i i' : Fin n) :
    e v (quiverForm (discMatrix n)) (pathExponent s i (2 * i + 3)) *
        ∑ J ∈ Finset.range (2 * (i' : ℕ) + 2),
          e v (quiverForm (discMatrix n)) (pathExponent (!s) i' (J + 1)) =
      (((v ^ 2) ^ (-CartanMatrix.A n i i'.rev) : kˣ) : k) •
        ((∑ J ∈ Finset.range (2 * (i' : ℕ) + 2),
            e v (quiverForm (discMatrix n)) (pathExponent (!s) i' (J + 1))) *
          e v (quiverForm (discMatrix n)) (pathExponent s i (2 * i + 3))) :=
  QCommutingSums.mul_sum_of_forall_eq_smul _ _ _ _ fun J hJ => by
    rw [e_mul_e_disc, form_full_piece_opposite s i i' (Finset.mem_range.1 hJ)]

/-- The quantum Serre relation of two neighbouring path sums of one side. -/
theorem serre_pathSum (s : Bool) (i j : Fin n) (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    let S := fun l : Fin n => ∑ J ∈ Finset.range (2 * (l : ℕ) + 2),
      e v (quiverForm (discMatrix n)) (pathExponent s l (J + 1))
    S i * S i * S j + S j * S i * S i =
      (((v ^ 2 : kˣ) : k) + (((v ^ 2)⁻¹ : kˣ) : k)) • (S i * S j * S i) := by
  refine QCommutingSums.serre (v ^ 2) _ _
    (fun t r => quiverForm (discMatrix n) (pathExponent s i (r + 1))
      (pathExponent s j (t + 1))) _ _ (fun t ht r hr => ?_) (fun t _ r _ => e_mul_e_disc v _ _)
    (fun t ht r hr r' hr' hne => ?_)
  · rw [Finset.mem_range] at ht hr
    rcases h with h | h
    · rw [form_discMatrix_swap, form_pathExponent_succ s i j h hr.le ht.le]
      simp (disch := omega) only [if_neg]
      split <;> simp
    · rw [form_pathExponent_succ s j i h ht.le hr.le]
      simp (disch := omega) only [if_neg]
      split <;> simp
  · rw [Finset.mem_range] at ht hr hr'
    rw [e_mul_e_disc v (pathExponent s i (r + 1)) (pathExponent s i (r' + 1))]
    congr 3
    rcases h with h | h
    · simp only [form_discMatrix_swap (pathExponent s j (t + 1)),
        form_pathExponent_succ s i j h hr.le ht.le,
        form_pathExponent_succ s i j h hr'.le ht.le] at hne ⊢
      simp (disch := omega) only [if_neg] at hne ⊢
      rcases lt_trichotomy r r' with hlt | rfl | hlt
      · rw [form_pathExponent_self s i hlt hr'.le]
        (repeat' split at hne) <;> (repeat' split) <;> omega
      · exact absurd rfl hne
      · rw [form_discMatrix_swap, form_pathExponent_self s i hlt hr.le]
        (repeat' split at hne) <;> (repeat' split) <;> omega
    · simp only [form_pathExponent_succ s j i h ht.le hr.le,
        form_pathExponent_succ s j i h ht.le hr'.le] at hne ⊢
      simp (disch := omega) only [if_neg] at hne ⊢
      rcases lt_trichotomy r r' with hlt | rfl | hlt
      · rw [form_pathExponent_self s i hlt hr'.le]
        (repeat' split at hne) <;> (repeat' split) <;> omega
      · exact absurd rfl hne
      · rw [form_discMatrix_swap, form_pathExponent_self s i hlt hr.le]
        (repeat' split at hne) <;> (repeat' split) <;> omega

/-- Path sums of one side at distance at least two commute. -/
theorem commute_pathSum (s : Bool) (i j : Fin n) (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    Commute (∑ J ∈ Finset.range (2 * (i : ℕ) + 2),
        e v (quiverForm (discMatrix n)) (pathExponent s i (J + 1)))
      (∑ J ∈ Finset.range (2 * (j : ℕ) + 2),
        e v (quiverForm (discMatrix n)) (pathExponent s j (J + 1))) := by
  refine Commute.sum_left _ _ _ fun J hJ => Commute.sum_right _ _ _ fun J' hJ' => ?_
  rw [Finset.mem_range] at hJ hJ'
  show _ = _
  rw [e_mul_e_disc, form_pathExponent_far s i j h hJ.le hJ'.le, zpow_zero, Units.val_one,
    one_smul]

/-- The commutator of two monomials in terms of their sum. -/
theorem e_mul_e_sub (a b : DiscVertex n → ℤ) :
    e v (quiverForm (discMatrix n)) a * e v (quiverForm (discMatrix n)) b -
        e v (quiverForm (discMatrix n)) b * e v (quiverForm (discMatrix n)) a =
      (((v ^ quiverForm (discMatrix n) a b : kˣ) : k) -
        ((v ^ (-quiverForm (discMatrix n) a b) : kˣ) : k)) •
          e v (quiverForm (discMatrix n)) (a + b) := by
  rw [e_mul_e, e_mul_e, form_discMatrix_swap a b, add_comm b a, sub_smul]

/-- The commutator of the two path sums of one node, one of each side. -/
theorem commutator_pathSum_rev (i i' : Fin n) (h : (i : ℕ) + i' + 1 = n) :
    let w := fun J => e v (quiverForm (discMatrix n)) (pathExponent false i (J + 1))
    let m := fun J => e v (quiverForm (discMatrix n)) (pathExponent true i' (J + 1))
    (∑ J ∈ Finset.range (2 * (i : ℕ) + 2), w J) * (∑ J ∈ Finset.range (2 * (i' : ℕ) + 2), m J) -
        (∑ J ∈ Finset.range (2 * (i' : ℕ) + 2), m J) * (∑ J ∈ Finset.range (2 * (i : ℕ) + 2), w J) =
      (((v ^ 2 : kˣ) : k) - (((v ^ 2)⁻¹ : kˣ) : k)) •
        (e v (quiverForm (discMatrix n)) (pathExponent true i' (2 * i' + 3)) -
          e v (quiverForm (discMatrix n)) (pathExponent false i (2 * i + 3))) := by
  intro w m
  have hi := i.isLt
  have hi' := i'.isLt
  have hform : ∀ {J J' : ℕ}, J < 2 * i + 2 → J' < 2 * i' + 2 →
      quiverForm (discMatrix n) (pathExponent false i (J + 1))
          (pathExponent true i' (J' + 1)) =
        (if J = 0 ∧ J' = 2 * i' + 1 then 2 else 0) -
          (if J' = 0 ∧ J = 2 * i + 1 then 2 else 0) := fun {J J'} hJ hJ' => by
    rw [show true = !false from rfl, form_pathExponent_cross false i i' hJ.le hJ'.le]
    simp (disch := omega) only [if_pos, if_neg]
    omega
  rw [QCommutingSums.commutator_eq_sum w m _ _
    {(0, 2 * (i' : ℕ) + 1), (2 * (i : ℕ) + 1, 0)} ?_ ?_]
  · rw [Finset.sum_pair (by simp)]
    simp only [w, m, e_mul_e_sub]
    rw [hform (by omega) (by omega), hform (by omega) (by omega)]
    simp (disch := omega) only [if_neg, and_true, if_true]
    have hfirst : pathVertex false i ⟨0, by omega⟩ =
        pathVertex true i' ⟨2 * (i' : ℕ) + 2, by omega⟩ := by
      unfold pathVertex
      rw [dif_pos (Nat.zero_le _), dif_neg (by dsimp only; omega)]
      ext <;> simp <;> omega
    have hlast : pathVertex true i' ⟨0, by omega⟩ =
        pathVertex false i ⟨2 * (i : ℕ) + 2, by omega⟩ := by
      unfold pathVertex
      rw [dif_pos (Nat.zero_le _), dif_neg (by dsimp only; omega)]
      ext <;> simp <;> omega
    have h1 : pathExponent false i (0 + 1) + pathExponent true i' (2 * i' + 1 + 1) =
        pathExponent true i' (2 * i' + 3) := by
      rw [pathExponent_succ false i (J := 0) (by omega), pathExponent_zero, zero_add,
        pathExponent_succ true i' (J := 2 * i' + 2) (by omega), hfirst, add_comm]
    have h2 : pathExponent false i (2 * i + 1 + 1) + pathExponent true i' (0 + 1) =
        pathExponent false i (2 * i + 3) := by
      rw [pathExponent_succ true i' (J := 0) (by omega), pathExponent_zero, zero_add,
        pathExponent_succ false i (J := 2 * i + 2) (by omega), hlast]
    rw [h1, h2]
    simp [zpow_neg]
    module
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  · intro J hJ J' hJ' hne
    rw [Finset.mem_range] at hJ hJ'
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hne
    simp only [w, m]
    rw [e_mul_e_disc, hform hJ hJ']
    simp (disch := omega) only [if_neg, sub_zero, zpow_zero, Units.val_one, one_smul]

/-- The form between pieces of two overlapping paths of opposite sides is supported at four
pairs. -/
theorem form_opposite_of_overlap (i i' : Fin n) {d : ℕ} (hd : (i : ℕ) + i' + 1 = n + d)
    (hd1 : 1 ≤ d) {J J' : ℕ} (hJ : J < 2 * i + 2) (hJ' : J' < 2 * i' + 2) :
    quiverForm (discMatrix n) (pathExponent false i (J + 1))
        (pathExponent true i' (J' + 1)) =
      (if J = d ∧ J' + i = i' + n then 2 else 0) - (if J' = d ∧ J + i' = i + n then 2 else 0) -
        (if J + 1 = d ∧ J' + i = i' + 1 + n then 2 else 0) +
        (if J' + 1 = d ∧ J + i' = i + 1 + n then 2 else 0) := by
  have := i.isLt
  have := i'.isLt
  rw [show true = !false from rfl, form_pathExponent_cross false i i' hJ.le hJ'.le]
  simp (disch := omega) only [if_pos, if_neg]
  simp only [show (J + n = i + i' + 1 ∧ J' + i + 1 = i' + 1 + n) ↔ (J = d ∧ J' + i = i' + n) by omega,
    show (J' + n = i + i' + 1 ∧ J + i' + 1 = i + 1 + n) ↔ (J' = d ∧ J + i' = i + n) by omega,
    show (J + n = i + i' ∧ J' + i = i' + 1 + n) ↔ (J + 1 = d ∧ J' + i = i' + 1 + n) by omega,
    show (J' + n = i + i' ∧ J + i' = i + 1 + n) ↔ (J' + 1 = d ∧ J + i' = i + 1 + n) by omega]
  ring

/-- Two pairs of pieces of overlapping paths with the same total exponent. -/
theorem pathExponent_add_overlap (s : Bool) (i i' : Fin n) {d : ℕ}
    (hd : (i : ℕ) + i' + 1 = n + d) (hd1 : 1 ≤ d) :
    pathExponent s i (d + 1) + pathExponent (!s) i' (i' + n - (i : ℕ) + 1) =
      pathExponent s i (d - 1 + 1) + pathExponent (!s) i' (i' + 1 + n - (i : ℕ) + 1) := by
  have := i.isLt
  have := i'.isLt
  have hv : pathVertex s i ⟨d, by omega⟩ =
      pathVertex (!s) i' ⟨i' + 1 + n - (i : ℕ), by omega⟩ := by
    unfold pathVertex
    rw [dif_pos (by dsimp only; omega), dif_neg (by dsimp only; omega)]
    ext <;> simp <;> omega
  rw [show d - 1 + 1 = d by omega, pathExponent_succ s i (J := d) (by omega), hv,
    pathExponent_succ (!s) i' (J := i' + 1 + n - (i : ℕ)) (by omega),
    show (i' : ℕ) + n - (i : ℕ) + 1 = i' + 1 + n - (i : ℕ) by omega]
  abel

/-- `pathExponent_add_overlap` with the two sides exchanged. -/
theorem pathExponent_add_overlap' (i i' : Fin n) {d : ℕ} (hd : (i : ℕ) + i' + 1 = n + d)
    (hd1 : 1 ≤ d) :
    pathExponent false i (i + n - (i' : ℕ) + 1) + pathExponent true i' (d + 1) =
      pathExponent false i (i + 1 + n - (i' : ℕ) + 1) + pathExponent true i' (d - 1 + 1) := by
  have := pathExponent_add_overlap true i' i (by omega : (i' : ℕ) + i + 1 = n + d) hd1
  rw [Bool.not_true] at this
  rw [add_comm, this, add_comm]

/-- Path sums of opposite sides at different nodes commute. -/
theorem commute_pathSum_opposite (i i' : Fin n) (h : (i : ℕ) + i' + 1 ≠ n) :
    Commute (∑ J ∈ Finset.range (2 * (i : ℕ) + 2),
        e v (quiverForm (discMatrix n)) (pathExponent false i (J + 1)))
      (∑ J ∈ Finset.range (2 * (i' : ℕ) + 2),
        e v (quiverForm (discMatrix n)) (pathExponent true i' (J + 1))) := by
  have hi := i.isLt
  have hi' := i'.isLt
  set w := fun J => e v (quiverForm (discMatrix n)) (pathExponent false i (J + 1))
  set m := fun J => e v (quiverForm (discMatrix n)) (pathExponent true i' (J + 1))
  show (∑ J ∈ Finset.range (2 * (i : ℕ) + 2), w J) * (∑ J ∈ Finset.range (2 * (i' : ℕ) + 2), m J) =
    (∑ J ∈ Finset.range (2 * (i' : ℕ) + 2), m J) * (∑ J ∈ Finset.range (2 * (i : ℕ) + 2), w J)
  by_cases hlow : (i : ℕ) + i' + 1 < n
  · refine Commute.sum_left _ _ _ fun J hJ => Commute.sum_right _ _ _ fun J' hJ' => ?_
    rw [Finset.mem_range] at hJ hJ'
    show _ = _
    simp only [w, m]
    rw [e_mul_e_disc, show true = !false from rfl,
      form_pathExponent_cross false i i' hJ.le hJ'.le]
    simp (disch := omega) only [if_pos, if_neg]
    split <;> simp
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (i : ℕ) + i' + 1 = n + d := ⟨i + i' + 1 - n, by omega⟩
  have hd1 : 1 ≤ d := by omega
  rw [← sub_eq_zero, QCommutingSums.commutator_eq_sum w m _ _
    {(d, i' + n - (i : ℕ)), (d - 1, i' + 1 + n - (i : ℕ)), (i + n - (i' : ℕ), d),
      (i + 1 + n - (i' : ℕ), d - 1)} ?_ ?_]
  · rw [Finset.sum_insert (by simp [Prod.ext_iff]; omega),
      Finset.sum_insert (by simp [Prod.ext_iff]; omega),
      Finset.sum_insert (by simp [Prod.ext_iff]; omega), Finset.sum_singleton]
    simp only [w, m, e_mul_e_sub]
    rw [form_opposite_of_overlap i i' hd (by omega) (by omega) (by omega),
      form_opposite_of_overlap i i' hd (by omega) (by omega) (by omega),
      form_opposite_of_overlap i i' hd (by omega) (by omega) (by omega),
      form_opposite_of_overlap i i' hd (by omega) (by omega) (by omega)]
    simp (disch := omega) only [if_pos, if_neg, true_and]
    have ho := pathExponent_add_overlap false i i' hd hd1
    rw [Bool.not_false] at ho
    rw [ho, pathExponent_add_overlap' i i' hd hd1]
    simp [zpow_neg]
    module
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp <;> omega
  · intro J hJ J' hJ' hne
    rw [Finset.mem_range] at hJ hJ'
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hne
    simp only [w, m]
    rw [e_mul_e_disc, form_opposite_of_overlap i i' hd hd1 hJ hJ']
    simp (disch := omega) only [if_neg, sub_zero, add_zero, zpow_zero, Units.val_one, one_smul]

/-- The relation `[E i, F j] = δ i j (q - q⁻¹) (K i - K' i)` for multiples of the path sums by
scalars of product `-1`. -/
theorem smul_pathImage_commutator {a b : k} (hab : a * b = -1) (i j : Fin n) :
    (a • pathImage v false i) * (b • pathImage v true j.rev) -
        (b • pathImage v true j.rev) * (a • pathImage v false i) =
      if i = j then (((v ^ 2 : kˣ) : k) - (((v ^ 2)⁻¹ : kˣ) : k)) • (imageK v i - imageK' v i)
      else 0 := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b a, ← smul_sub, hab, neg_one_smul]
  simp only [pathImage, imageK, imageK', exponentK, exponentK', sum_Icc_pathExponent]
  set X := ∑ J ∈ Finset.range (2 * (i : ℕ) + 2),
    e v (quiverForm (discMatrix n)) (pathExponent false i (J + 1))
  set Y := ∑ J ∈ Finset.range (2 * (j.rev : ℕ) + 2),
    e v (quiverForm (discMatrix n)) (pathExponent true j.rev (J + 1)) with hY
  split_ifs with h
  · subst h
    have hr : (i : ℕ) + (i.rev : ℕ) + 1 = n := by
      have := i.isLt
      simp only [Fin.val_rev]
      omega
    rw [hY, commutator_pathSum_rev v i i.rev hr, ← smul_neg, neg_sub]
  · have hr : (i : ℕ) + (j.rev : ℕ) + 1 ≠ n := by
      have := i.isLt
      have := j.isLt
      simp only [Fin.val_rev]
      intro h'
      exact h (Fin.ext (by omega))
    rw [hY, (commute_pathSum_opposite v i j.rev hr).eq, sub_self, neg_zero]

/-- The quantum Serre relation is homogeneous: rescaling both elements keeps it. -/
theorem smul_serre {A : Type*} [Ring A] [Algebra k A] (c Q : k) (x y : A)
    (h : x * x * y + y * x * x = Q • (x * y * x)) :
    (c • x) ^ 2 * (c • y) + c • y * (c • x) ^ 2 = Q • (c • x * (c • y) * (c • x)) := by
  calc (c • x) ^ 2 * (c • y) + c • y * (c • x) ^ 2
      = (c * c * c) • (x * x * y + y * x * x) := by
        simp only [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, smul_add]
    _ = Q • (c • x * (c • y) * (c • x)) := by
        rw [h]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        congr 1
        ring

/-- Values on the generators that are the images of p.13, up to two scalars of product `-1` on the
path sums, with the inverse monomials on the inverses, respect the relations of `D_q(𝔟)`. -/
theorem lift_rel_of_values {a₀ b₀ : k} (hab : a₀ * b₀ = -1) (g : BorelDouble.Gen n → DiscTorus k v n)
    (hE : ∀ i, g (.E i) = a₀ • pathImage v false i)
    (hF : ∀ i, g (.F i) = b₀ • pathImage v true i.rev)
    (hK : ∀ i, g (.K i) = imageK v i)
    (hKinv : ∀ i, g (.Kinv i) = e v (quiverForm (discMatrix n)) (-exponentK i))
    (hK' : ∀ i, g (.K' i) = imageK' v i)
    (hK'inv : ∀ i, g (.K'inv i) = e v (quiverForm (discMatrix n)) (-exponentK' i))
    ⦃a b : FreeAlgebra k (BorelDouble.Gen n)⦄ (h : BorelDouble.Rel k (v ^ 2) n a b) :
    FreeAlgebra.lift k g a = FreeAlgebra.lift k g b := by
  have hself : ∀ a : DiscVertex n → ℤ, quiverForm (discMatrix n) a a = 0 := fun a => by
    have := form_discMatrix_swap a a
    omega
  have hinv : ∀ a : DiscVertex n → ℤ,
      e v (quiverForm (discMatrix n)) a * e v (quiverForm (discMatrix n)) (-a) = 1 ∧
      e v (quiverForm (discMatrix n)) (-a) * e v (quiverForm (discMatrix n)) a = 1 :=
    fun a => by simp [e_mul_e_neg, e_neg_mul_e, hself]
  have hcomm : ∀ (s t : Bool) (a b : Fin n),
      e v (quiverForm (discMatrix n)) (pathExponent s a (2 * a + 3)) *
          e v (quiverForm (discMatrix n)) (pathExponent t b (2 * b + 3)) =
        e v (quiverForm (discMatrix n)) (pathExponent t b (2 * b + 3)) *
          e v (quiverForm (discMatrix n)) (pathExponent s a (2 * a + 3)) := fun s t a b => by
    rw [e_mul_e_disc, form_full_full, zpow_zero, Units.val_one, one_smul]
  have hne : ∀ {i j : Fin n}, CartanMatrix.A n i j = -1 →
      (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 := fun {i j} h => by
    rw [cartanA_apply] at h
    (repeat' split at h) <;> omega
  have hfar : ∀ {i j : Fin n}, CartanMatrix.A n i j = 0 →
      (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := fun {i j} h => by
    rw [cartanA_apply] at h
    (repeat' split at h) <;> omega
  cases h <;> simp only [map_mul, map_add, map_sub, map_smul, map_pow, map_one,
      FreeAlgebra.lift_ι_apply, hE, hF, hK, hKinv, hK', hK'inv]
  case K_Kinv i => exact (hinv _).1
  case Kinv_K i => exact (hinv _).2
  case K'_K'inv i => exact (hinv _).1
  case K'inv_K' i => exact (hinv _).2
  case K_K i j => exact hcomm _ _ _ _
  case K'_K' i j => exact hcomm _ _ _ _
  case K_K' i j => exact hcomm _ _ _ _
  case K_E i j =>
    simp only [imageK, exponentK, pathImage, sum_Icc_pathExponent, mul_smul_comm, smul_mul_assoc]
    rw [full_mul_sum_same, smul_comm]
  case K_F i j =>
    simp only [imageK, exponentK, pathImage, sum_Icc_pathExponent, mul_smul_comm, smul_mul_assoc]
    rw [show true = !false from rfl, full_mul_sum_opposite, Fin.rev_rev, smul_comm]
  case K'_E i j =>
    simp only [imageK', exponentK', pathImage, sum_Icc_pathExponent, mul_smul_comm, smul_mul_assoc]
    rw [show false = !true from rfl, full_mul_sum_opposite, cartanA_rev, smul_comm]
  case K'_F i j =>
    simp only [imageK', exponentK', pathImage, sum_Icc_pathExponent, mul_smul_comm, smul_mul_assoc]
    rw [full_mul_sum_same, cartanA_rev, smul_comm]
  case E_F i => rw [smul_pathImage_commutator v hab, if_pos rfl]
  case E_F_ne i j hij => rw [← sub_eq_zero, smul_pathImage_commutator v hab, if_neg hij]
  case serre_E i j h =>
    simp only [pathImage, sum_Icc_pathExponent]
    exact smul_serre a₀ _ _ _ (serre_pathSum v false i j (hne h))
  case serre_F i j h =>
    have h' : CartanMatrix.A n i.rev j.rev = -1 := by rw [cartanA_rev, h]
    simp only [pathImage, sum_Icc_pathExponent]
    exact smul_serre b₀ _ _ _ (serre_pathSum v true i.rev j.rev (hne h'))
  case comm_E i j h =>
    simp only [pathImage, sum_Icc_pathExponent]
    exact (((commute_pathSum v false i j (hfar h)).smul_left a₀).smul_right a₀).eq
  case comm_F i j h =>
    have h' : CartanMatrix.A n i.rev j.rev = 0 := by rw [cartanA_rev, h]
    simp only [pathImage, sum_Icc_pathExponent]
    exact (((commute_pathSum v true i.rev j.rev (hfar h')).smul_left b₀).smul_right b₀).eq

/-- The path sums with the scalars `1`, `-1` define a homomorphism from `D_q(𝔟)` to the quantum torus. -/
theorem exists_algHom_image :
    ∃ ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n,
      ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
        ι (BorelDouble.F k (v ^ 2) n i) = -pathImage v true i.rev ∧
        ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
        ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i := by
  let g : BorelDouble.Gen n → DiscTorus k v n := fun x => match x with
    | .E i => pathImage v false i
    | .F i => -pathImage v true i.rev
    | .K i => imageK v i
    | .Kinv i => e v (quiverForm (discMatrix n)) (-exponentK i)
    | .K' i => imageK' v i
    | .K'inv i => e v (quiverForm (discMatrix n)) (-exponentK' i)
  have hrel := lift_rel_of_values v (one_mul (-1 : k)) g (fun _ => (one_smul k _).symm)
    (fun _ => (neg_one_smul k _).symm) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, hrel⟩, fun i => ?_⟩
  exact ⟨(RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel _).trans (FreeAlgebra.lift_ι_apply g _),
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel _).trans (FreeAlgebra.lift_ι_apply g _),
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel _).trans (FreeAlgebra.lift_ι_apply g _),
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel _).trans (FreeAlgebra.lift_ι_apply g _)⟩

/-- A monomial orthogonal to the lattice is central. -/
theorem e_mem_center {a : DiscVertex n → ℤ}
    (ha : ∀ b, quiverForm (discMatrix n) a b = 0) :
    e v (quiverForm (discMatrix n)) a ∈ Subalgebra.center k (DiscTorus k v n) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  have hx : x ∈ Submodule.span k
      (Set.range fun c : DiscVertex n → ℤ => e v (quiverForm (discMatrix n)) c) := by
    rw [show (Set.range fun c : DiscVertex n → ℤ => e v (quiverForm (discMatrix n)) c) =
      Set.range (e v (quiverForm (discMatrix n)) :
        (DiscVertex n → ℤ) → DiscTorus k v n) from rfl, span_e]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    rw [e_mul_e_disc, form_discMatrix_swap, ha, neg_zero, zpow_zero, Units.val_one, one_smul]
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | smul c y _ hy => rw [smul_mul_assoc, mul_smul_comm, hy]

/-- The product of the images of `K i` and `K' i` is a central monomial. -/
theorem imageK_mul_imageK' (i : Fin n) :
    imageK v i * imageK' v i =
        e v (quiverForm (discMatrix n)) (exponentK i + exponentK' i) ∧
      imageK v i * imageK' v i ∈ Subalgebra.center k (DiscTorus k v n) := by
  have h : imageK v i * imageK' v i =
      e v (quiverForm (discMatrix n)) (exponentK i + exponentK' i) := by
    rw [imageK, imageK', e_mul_e, exponentK, exponentK', form_full_full, zpow_zero, Units.val_one,
      one_smul]
  exact ⟨h, h ▸ e_mem_center v (form_exponentK_add_exponentK' i)⟩

end Torus

end QuantumGroup.ClusterRealisation
