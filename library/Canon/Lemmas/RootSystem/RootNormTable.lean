/-
The quotient of the square lengths of the long and the short roots for the Cartan matrices of
finite type.
-/
import Canon.Lemmas.RootSystem.RootNorm
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Long and short roots for the Cartan matrices of finite type

For a Cartan datum `C` whose Cartan matrix is one of the matrices `CartanMatrix.A n`, `B n`,
`C n`, `D n`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂` of Mathlib, whatever its symmetrizers, this file
shows that `C` is indecomposable and computes the integer part of the quotient of the greatest
by the least square length of a root: `1` for `A`, `D`, `E`, `2` for `B`, `C`, `F₄` and `3` for
`G₂`.  The ranks are `n ≥ 1` for `A`, `n ≥ 2` for `B` and `C`, `n ≥ 3` for `D`.  It also gives
the symmetrizers of such a datum up to their common factor: they are all equal for `A`, `D`,
`E`, and take two values, in the ratio `2` for `B`, `C`, `F₄` and `3` for `G₂`.

Mathlib's matrices follow Bourbaki, `A i j = ⟨α_i, α_j^∨⟩`, while a Cartan datum has
`a i j = ⟨α_j, α_i^∨⟩`; so a datum on `CartanMatrix.B n` has its last simple root long and is of
type `C_n` as a datum, and a datum on `CartanMatrix.C n` is of type `B_n`.
-/

namespace QuantumGroup

namespace CartanDatum

/-! ### Indecomposability -/

/-- A Cartan datum on the Cartan matrix of type `A`, of rank at least one, is indecomposable. -/
theorem isIndecomposable_of_cartan_eq_A {n : ℕ} {C : CartanDatum (Fin (n + 1))}
    (h : C.cartan = CartanMatrix.A (n + 1)) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_lt fun i hi => ?_
  have hi' : 0 < i.val := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
  refine ⟨⟨i.val - 1, by omega⟩, Fin.lt_def.mpr (show i.val - 1 < i.val by omega), ?_⟩
  rw [h]
  simp [CartanMatrix.A, Fin.ext_iff]
  omega

/-- A Cartan datum on the Cartan matrix `CartanMatrix.B` of Mathlib, of rank at least two, is
indecomposable. -/
theorem isIndecomposable_of_cartan_eq_B {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.B (n + 2)) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_lt fun i hi => ?_
  have hi' : 0 < i.val := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
  refine ⟨⟨i.val - 1, by omega⟩, Fin.lt_def.mpr (show i.val - 1 < i.val by omega), ?_⟩
  rw [h]
  simp [CartanMatrix.B, Fin.ext_iff]
  omega

/-- A Cartan datum on the Cartan matrix `CartanMatrix.C` of Mathlib, of rank at least two, is
indecomposable. -/
theorem isIndecomposable_of_cartan_eq_C {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.C (n + 2)) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_lt fun i hi => ?_
  have hi' : 0 < i.val := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
  refine ⟨⟨i.val - 1, by omega⟩, Fin.lt_def.mpr (show i.val - 1 < i.val by omega), ?_⟩
  rw [h]
  simp [CartanMatrix.C, Fin.ext_iff]
  omega

/-- A Cartan datum on the Cartan matrix of type `D`, of rank at least three, is
indecomposable. -/
theorem isIndecomposable_of_cartan_eq_D {n : ℕ} {C : CartanDatum (Fin (n + 3))}
    (h : C.cartan = CartanMatrix.D (n + 3)) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_lt fun i hi => ?_
  have hi' : 0 < i.val := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
  by_cases hin : i.val + 2 < n + 3
  · refine ⟨⟨i.val - 1, by omega⟩, Fin.lt_def.mpr (show i.val - 1 < i.val by omega), ?_⟩
    rw [h]
    simp [CartanMatrix.D, Fin.ext_iff]
    omega
  · refine ⟨⟨n, by omega⟩, Fin.lt_def.mpr (show n < i.val by omega), ?_⟩
    rw [h]
    simp [CartanMatrix.D, Fin.ext_iff]
    omega

/-- A Cartan datum on the Cartan matrix of type `E₆` is indecomposable. -/
theorem isIndecomposable_of_cartan_eq_E₆ {C : CartanDatum (Fin 6)}
    (h : C.cartan = CartanMatrix.E₆) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_rank_lt (fun i => 5 - i.val) 5 fun i hi => ?_
  rw [h]
  fin_cases i <;> first | exact absurd rfl hi | decide

/-- A Cartan datum on the Cartan matrix of type `E₇` is indecomposable. -/
theorem isIndecomposable_of_cartan_eq_E₇ {C : CartanDatum (Fin 7)}
    (h : C.cartan = CartanMatrix.E₇) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_rank_lt (fun i => 6 - i.val) 6 fun i hi => ?_
  rw [h]
  fin_cases i <;> first | exact absurd rfl hi | decide

/-- A Cartan datum on the Cartan matrix of type `E₈` is indecomposable. -/
theorem isIndecomposable_of_cartan_eq_E₈ {C : CartanDatum (Fin 8)}
    (h : C.cartan = CartanMatrix.E₈) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_rank_lt (fun i => 7 - i.val) 7 fun i hi => ?_
  rw [h]
  fin_cases i <;> first | exact absurd rfl hi | decide

/-- A Cartan datum on the Cartan matrix of type `F₄` is indecomposable. -/
theorem isIndecomposable_of_cartan_eq_F₄ {C : CartanDatum (Fin 4)}
    (h : C.cartan = CartanMatrix.F₄) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_lt (n := 3) fun i hi => ?_
  rw [h]
  fin_cases i <;> first | exact absurd rfl hi | decide

/-- A Cartan datum on the Cartan matrix of type `G₂` is indecomposable. -/
theorem isIndecomposable_of_cartan_eq_G₂ {C : CartanDatum (Fin 2)}
    (h : C.cartan = CartanMatrix.G₂) : C.IsIndecomposable := by
  refine isIndecomposable_of_exists_lt (n := 1) fun i hi => ?_
  rw [h]
  fin_cases i <;> first | exact absurd rfl hi | decide

/-! ### The quotient of the square lengths -/

/-- On an indecomposable Cartan datum whose Cartan matrix is symmetric all roots have the same
square length. -/
theorem IsIndecomposable.sSup_div_sInf_rootNorm_roots_of_isSymm {I : Type*} [Fintype I]
    {C : CartanDatum I} (hC : C.IsIndecomposable) (h : C.cartan.IsSymm) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 1 := by
  obtain ⟨i₀⟩ := hC.1
  exact hC.sSup_div_sInf_rootNorm_roots (fun _ => 1) (fun _ => Nat.one_pos)
    (fun i j => by rw [h.apply i j]) (i₀ := i₀) (j₀ := i₀) (fun _ => le_rfl) (fun _ => le_rfl)

/-- Type `A`: for a Cartan datum on `CartanMatrix.A`, of rank at least one, the quotient of the
greatest by the least square length of a root is `1`. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_A {n : ℕ} {C : CartanDatum (Fin (n + 1))}
    (h : C.cartan = CartanMatrix.A (n + 1)) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 1 :=
  (isIndecomposable_of_cartan_eq_A h).sSup_div_sInf_rootNorm_roots_of_isSymm
    (h ▸ CartanMatrix.A_isSymm (n + 1))

/-- Type `D`: for a Cartan datum on `CartanMatrix.D`, of rank at least three, the quotient of
the greatest by the least square length of a root is `1`. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_D {n : ℕ} {C : CartanDatum (Fin (n + 3))}
    (h : C.cartan = CartanMatrix.D (n + 3)) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 1 :=
  (isIndecomposable_of_cartan_eq_D h).sSup_div_sInf_rootNorm_roots_of_isSymm
    (h ▸ CartanMatrix.D_isSymm (n + 3))

/-- Type `E₆`: the quotient of the greatest by the least square length of a root is `1`. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₆ {C : CartanDatum (Fin 6)}
    (h : C.cartan = CartanMatrix.E₆) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 1 :=
  (isIndecomposable_of_cartan_eq_E₆ h).sSup_div_sInf_rootNorm_roots_of_isSymm
    (h ▸ CartanMatrix.E₆_isSymm)

/-- Type `E₇`: the quotient of the greatest by the least square length of a root is `1`. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₇ {C : CartanDatum (Fin 7)}
    (h : C.cartan = CartanMatrix.E₇) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 1 :=
  (isIndecomposable_of_cartan_eq_E₇ h).sSup_div_sInf_rootNorm_roots_of_isSymm
    (h ▸ CartanMatrix.E₇_isSymm)

/-- Type `E₈`: the quotient of the greatest by the least square length of a root is `1`. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_E₈ {C : CartanDatum (Fin 8)}
    (h : C.cartan = CartanMatrix.E₈) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 1 :=
  (isIndecomposable_of_cartan_eq_E₈ h).sSup_div_sInf_rootNorm_roots_of_isSymm
    (h ▸ CartanMatrix.E₈_isSymm)

/-- For a Cartan datum on `CartanMatrix.B`, of rank at least two, the quotient of the greatest
by the least square length of a root is `2`: the last simple root is twice as long as the
others. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_B {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.B (n + 2)) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 2 := by
  refine (isIndecomposable_of_cartan_eq_B h).sSup_div_sInf_rootNorm_roots
    (fun i => if i.val + 1 = n + 2 then 2 else 1) (fun i => by split_ifs <;> norm_num) ?_
    (i₀ := ⟨n + 1, by omega⟩) (j₀ := ⟨0, by omega⟩) (fun i => by simp; split_ifs <;> norm_num)
    (fun i => by simp; split_ifs <;> norm_num) |>.trans (by simp)
  intro i j
  rw [h]
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- For a Cartan datum on `CartanMatrix.C`, of rank at least two, the quotient of the greatest
by the least square length of a root is `2`: the last simple root is half as long as the
others. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_C {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.C (n + 2)) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 2 := by
  refine (isIndecomposable_of_cartan_eq_C h).sSup_div_sInf_rootNorm_roots
    (fun i => if i.val + 1 = n + 2 then 1 else 2) (fun i => by split_ifs <;> norm_num) ?_
    (i₀ := ⟨0, by omega⟩) (j₀ := ⟨n + 1, by omega⟩) (fun i => by simp; split_ifs <;> norm_num)
    (fun i => by simp; split_ifs <;> norm_num) |>.trans (by simp)
  intro i j
  rw [h]
  simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- Type `F₄`: the quotient of the greatest by the least square length of a root is `2`. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_F₄ {C : CartanDatum (Fin 4)}
    (h : C.cartan = CartanMatrix.F₄) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 2 :=
  (isIndecomposable_of_cartan_eq_F₄ h).sSup_div_sInf_rootNorm_roots ![1, 1, 2, 2] (by decide)
    (by rw [h]; decide) (i₀ := 2) (j₀ := 0) (by decide) (by decide)

/-- Type `G₂`: the quotient of the greatest by the least square length of a root is `3`. -/
theorem sSup_div_sInf_rootNorm_roots_of_cartan_eq_G₂ {C : CartanDatum (Fin 2)}
    (h : C.cartan = CartanMatrix.G₂) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = 3 :=
  (isIndecomposable_of_cartan_eq_G₂ h).sSup_div_sInf_rootNorm_roots ![1, 3] (by decide)
    (by rw [h]; decide) (i₀ := 1) (j₀ := 0) (by decide) (by decide)

/-! ### The symmetrizers of the Cartan matrices of finite type -/

/-- On an indecomposable Cartan datum whose Cartan matrix is symmetric all symmetrizers are
equal. -/
theorem IsIndecomposable.d_eq_of_isSymm {I : Type*} [Fintype I] {C : CartanDatum I}
    (hC : C.IsIndecomposable) (h : C.cartan.IsSymm) (i j : I) : C.d i = C.d j := by
  simpa using hC.d_mul_eq (fun _ => 1) (fun i j => by rw [h.apply i j]) i j

/-- For a Cartan datum on `CartanMatrix.B`, of rank at least two, the symmetrizers are equal to
the first one, but the last, which is twice the first. -/
theorem d_eq_of_cartan_eq_B {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.B (n + 2)) (i : Fin (n + 2)) :
    C.d i = if i.val + 1 = n + 2 then 2 * C.d 0 else C.d 0 := by
  have key : C.d i = C.d 0 * (if i.val + 1 = n + 2 then 2 else 1) := by
    simpa using (isIndecomposable_of_cartan_eq_B h).d_mul_eq
      (fun i => if i.val + 1 = n + 2 then 2 else 1) (fun i j => by
        rw [h]
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | omega) i 0
  by_cases hi : i.val + 1 = n + 2
  · rw [if_pos hi] at key ⊢
    omega
  · rw [if_neg hi] at key ⊢
    omega

/-- For a Cartan datum on `CartanMatrix.C`, of rank at least two, the symmetrizers are equal to
twice the last one, but the last. -/
theorem d_eq_of_cartan_eq_C {n : ℕ} {C : CartanDatum (Fin (n + 2))}
    (h : C.cartan = CartanMatrix.C (n + 2)) (i : Fin (n + 2)) :
    C.d i = if i.val + 1 = n + 2 then C.d (Fin.last (n + 1)) else 2 * C.d (Fin.last (n + 1)) := by
  have key : C.d i = C.d (Fin.last (n + 1)) * (if i.val + 1 = n + 2 then 1 else 2) := by
    simpa using (isIndecomposable_of_cartan_eq_C h).d_mul_eq
      (fun i => if i.val + 1 = n + 2 then 1 else 2) (fun i j => by
        rw [h]
        simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | omega) i (Fin.last (n + 1))
  by_cases hi : i.val + 1 = n + 2
  · rw [if_pos hi] at key ⊢
    omega
  · rw [if_neg hi] at key ⊢
    omega

/-- For a Cartan datum on `CartanMatrix.F₄` the symmetrizers are `d`, `d`, `2 d`, `2 d`. -/
theorem d_eq_of_cartan_eq_F₄ {C : CartanDatum (Fin 4)} (h : C.cartan = CartanMatrix.F₄) :
    C.d 1 = C.d 0 ∧ C.d 2 = 2 * C.d 0 ∧ C.d 3 = 2 * C.d 0 := by
  have key : ∀ i j, C.d i * ![1, 1, 2, 2] j = C.d j * ![1, 1, 2, 2] i :=
    (isIndecomposable_of_cartan_eq_F₄ h).d_mul_eq ![1, 1, 2, 2] (by rw [h]; decide)
  have h1 := key 1 0
  have h2 := key 2 0
  have h3 := key 3 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
  omega

/-- For a Cartan datum on `CartanMatrix.G₂` the symmetrizers are `d`, `3 d`. -/
theorem d_eq_of_cartan_eq_G₂ {C : CartanDatum (Fin 2)} (h : C.cartan = CartanMatrix.G₂) :
    C.d 1 = 3 * C.d 0 := by
  have key := (isIndecomposable_of_cartan_eq_G₂ h).d_mul_eq ![1, 3] (by rw [h]; decide) 1 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
  omega

end CartanDatum

end QuantumGroup
