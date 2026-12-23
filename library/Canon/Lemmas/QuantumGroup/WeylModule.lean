/-
The Weyl modules of a quantum group of rank one, as modules with an explicit basis.
-/
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.SmallModules
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Weyl modules of a quantum group of rank one

Let `C` be a Cartan datum on an index type with a single element, `R` a root datum for `C`, and
`wt` a weight with `wt (R.root default) = d * n`.  The matrix representation `Sl2Weyl.rep` makes
the space of column vectors `Fin (n + 1) → k` a module over `Uq k q R`:

* `QuantumGroup.columnRep ρ`: the representation on column vectors of a matrix representation;
* `Sl2Weyl.WeylModule q R wt n hv hwt`: the Weyl module of dimension `n + 1`;
* `Sl2Weyl.basisVec j`: its basis vectors `e_0, …, e_n`, with
  `K μ e_j = q ^ (wt μ - j * pairing μ) e_j`, `E e_j = [n - j + 1] e_(j - 1)` and
  `F e_j = [j + 1] e_(j + 1)`.

The statements are about the action of the generators only, so that they can be used for any
notion built on the action.  The last section fixes a concrete instance: quantum `𝔰𝔩₂` over `ℚ`
at `q = 2` (`Sl2Weyl.unitTwo`, `Sl2Weyl.ratDatum`, `Sl2Weyl.RatWeylModule n`).
-/

namespace QuantumGroup

/-- If `q` is not a root of unity, the powers `q ^ a`, for integers `a`, are pairwise
different. -/
theorem val_zpow_injective {k : Type*} [Field k] {q : kˣ} (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    {a b : ℤ} (h : ((q ^ a : kˣ) : k) = ((q ^ b : kˣ) : k)) : a = b := by
  by_contra hab
  have h1 : q ^ (a - b) = 1 := by
    rw [zpow_sub, Units.ext h, mul_inv_cancel]
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : q ^ (a - b).natAbs = 1 := by
    rcases Int.natAbs_eq (a - b) with e | e
    · rw [← zpow_natCast, ← e, h1]
    · have : q ^ (-(a - b)) = 1 := by rw [zpow_neg, h1, inv_one]
      rw [← zpow_natCast]
      rw [e, neg_neg] at this
      exact this
  exact hq _ (Int.natAbs_ne_zero.mpr hne) h2

/-- If `q` is not a root of unity, then `q ^ d - q ^ (-d) ≠ 0` for every positive `d`. -/
theorem val_pow_sub_inv_ne_zero {k : Type*} [Field k] {q : kˣ}
    (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) {d : ℕ} (hd : 0 < d) :
    ((q ^ d : kˣ) : k) - (((q ^ d)⁻¹ : kˣ) : k) ≠ 0 := by
  intro h
  have h1 : q ^ d = (q ^ d)⁻¹ := Units.ext (sub_eq_zero.mp h)
  have h2 : q ^ (2 * d) = 1 := by
    rw [two_mul, pow_add]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel _
  exact hq (2 * d) (by omega) h2

/-- If `q` is not a root of unity, the quantum integers `[m]` at `v = q ^ d`, for `d` positive
and `m ≠ 0`, do not vanish. -/
theorem qInt_pow_ne_zero {k : Type*} [Field k] {q : kˣ} (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    {d : ℕ} (hd : 0 < d) {m : ℤ} (hm : m ≠ 0) : qInt (q ^ d) m ≠ 0 := by
  have hv : ((q ^ d : kˣ) : k) - ((q ^ d : kˣ) : k)⁻¹ ≠ 0 := by
    have := val_pow_sub_inv_ne_zero hq hd
    rwa [Units.val_inv_eq_inv_val] at this
  rw [Ne, qInt_eq_zero_iff _ hv]
  intro h
  have h1 : ((q ^ ((d : ℤ) * (2 * m)) : kˣ) : k) = ((q ^ (0 : ℤ) : kˣ) : k) := by
    rw [zpow_mul, zpow_natCast, h, zpow_zero]
  have h2 := val_zpow_injective hq h1
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hd' h3
  · omega

section ColumnRep

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The representation on column vectors defined by a matrix representation `ρ`: the element
`a` acts on `ι → k` as multiplication by the matrix `ρ a`. -/
noncomputable def columnRep (ρ : A →ₐ[k] Matrix ι ι k) : A →ₐ[k] Module.End k (ι → k) :=
  (Matrix.toLinAlgEquiv' : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k)).toAlgHom.comp ρ

/-- In the representation on column vectors, `a` acts as multiplication by the matrix `ρ a`. -/
@[simp]
theorem columnRep_apply (ρ : A →ₐ[k] Matrix ι ι k) (a : A) (x : ι → k) :
    columnRep ρ a x = (ρ a).mulVec x :=
  Matrix.toLinAlgEquiv'_apply _ _

end ColumnRep

namespace Sl2Weyl

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)
variable (wt : Λ →+ ℤ) (n : ℕ)
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
  (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ))

/-- The Weyl module of dimension `n + 1` and highest weight `wt` of a quantum group of rank one:
the space of column vectors `Fin (n + 1) → k` with the action of `Uq k q R` through the matrix
representation `Sl2Weyl.rep`. -/
abbrev WeylModule : Type _ :=
  RepModule (columnRep (rep q R wt n hv hwt))

/-- The basis vector `e_j` of the Weyl module. -/
noncomputable def basisVec (j : Fin (n + 1)) : WeylModule q R wt n hv hwt :=
  RepModule.of _ (Pi.single j 1)

variable {q R wt n hv hwt}

/-- The action of `K μ` on the Weyl module in coordinates: the `j`-th coordinate is multiplied
by `q ^ (wt μ - j * pairing μ)`. -/
theorem K_smul_of (μ : Λ) (x : Fin (n + 1) → k) :
    Uq.K k q R μ • RepModule.of (columnRep (rep q R wt n hv hwt)) x =
      RepModule.of _ fun j : Fin (n + 1) =>
        ((q ^ (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : kˣ) : k) * x j := by
  rw [RepModule.smul_of, columnRep_apply, rep_K]
  congr 1
  funext j
  rw [torus, Matrix.mulVec_diagonal]

/-- The action of `E` on the Weyl module in coordinates. -/
theorem E_smul_of (i : I) (x : Fin (n + 1) → k) :
    Uq.E k q R i • RepModule.of (columnRep (rep q R wt n hv hwt)) x =
      RepModule.of _ ((E (q ^ C.d default) n).mulVec x) := by
  rw [RepModule.smul_of, columnRep_apply, rep_E]

/-- The action of `F` on the Weyl module in coordinates. -/
theorem F_smul_of (i : I) (x : Fin (n + 1) → k) :
    Uq.F k q R i • RepModule.of (columnRep (rep q R wt n hv hwt)) x =
      RepModule.of _ ((F (q ^ C.d default) n).mulVec x) := by
  rw [RepModule.smul_of, columnRep_apply, rep_F]

/-- `K μ e_j = q ^ (wt μ - j * pairing μ) e_j`. -/
theorem K_smul_basisVec (μ : Λ) (j : Fin (n + 1)) :
    Uq.K k q R μ • basisVec q R wt n hv hwt j =
      ((q ^ (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : kˣ) : k) •
        basisVec q R wt n hv hwt j := by
  rw [basisVec, K_smul_of, ← map_smul]
  congr 1
  funext l
  by_cases h : l = j
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- `E e_0 = 0`. -/
theorem E_smul_basisVec_zero (i : I) : Uq.E k q R i • basisVec q R wt n hv hwt 0 = 0 := by
  rw [basisVec, E_smul_of, Matrix.mulVec_single_one]
  have : (E (q ^ C.d default) n).col 0 = 0 := by
    funext l
    simp [Matrix.col, E_apply]
  rw [this, map_zero]

/-- `E e_(j + 1) = [n - j] e_j`. -/
theorem E_smul_basisVec_succ (i : I) (j : ℕ) (hj : j + 1 < n + 1) :
    Uq.E k q R i • basisVec q R wt n hv hwt ⟨j + 1, hj⟩ =
      qInt (q ^ C.d default) ((n - j : ℕ) : ℤ) •
        basisVec q R wt n hv hwt ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  rw [basisVec, E_smul_of, Matrix.mulVec_single_one, basisVec, ← map_smul]
  congr 1
  funext l
  by_cases h : l = ⟨j, Nat.lt_of_succ_lt hj⟩
  · subst h
    simp [Matrix.col, E_apply]
  · have h' : (l : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [Matrix.col, E_apply, Pi.single_eq_of_ne h, h']

/-- `F e_j = [j + 1] e_(j + 1)`. -/
theorem F_smul_basisVec (i : I) (j : ℕ) (hj : j + 1 < n + 1) :
    Uq.F k q R i • basisVec q R wt n hv hwt ⟨j, Nat.lt_of_succ_lt hj⟩ =
      qInt (q ^ C.d default) ((j + 1 : ℕ) : ℤ) • basisVec q R wt n hv hwt ⟨j + 1, hj⟩ := by
  rw [basisVec, F_smul_of, Matrix.mulVec_single_one, basisVec, ← map_smul]
  congr 1
  funext l
  by_cases h : l = ⟨j + 1, hj⟩
  · subst h
    simp [Matrix.col, F_apply]
  · have h' : (l : ℕ) ≠ j + 1 := fun e => h (Fin.ext e)
    simp [Matrix.col, F_apply, Pi.single_eq_of_ne h, h']

/-- `F e_n = 0`. -/
theorem F_smul_basisVec_last (i : I) :
    Uq.F k q R i • basisVec q R wt n hv hwt (Fin.last n) = 0 := by
  rw [basisVec, F_smul_of, Matrix.mulVec_single_one]
  have : (F (q ^ C.d default) n).col (Fin.last n) = 0 := by
    funext l
    have hl := l.isLt
    simp [Matrix.col, F_apply]
    omega
  rw [this, map_zero]

/-- `F ^ j e_0 = [1] [2] ⋯ [j] e_j`. -/
theorem F_pow_smul_basisVec_zero (i : I) (j : ℕ) (hj : j < n + 1) :
    Uq.F k q R i ^ j • basisVec q R wt n hv hwt 0 =
      (∏ l ∈ Finset.range j, qInt (q ^ C.d default) ((l + 1 : ℕ) : ℤ)) •
        basisVec q R wt n hv hwt ⟨j, hj⟩ := by
  induction j with
  | zero =>
    rw [pow_zero, one_smul, Finset.prod_range_zero, one_smul]
    rfl
  | succ j ih =>
    rw [pow_succ', mul_smul, ih (Nat.lt_of_succ_lt hj), smul_algebra_smul_comm,
      F_smul_basisVec i j hj, smul_smul, Finset.prod_range_succ]

/-- `F ^ (n + 1) e_0 = 0`. -/
theorem F_pow_succ_smul_basisVec_zero (i : I) :
    Uq.F k q R i ^ (n + 1) • basisVec q R wt n hv hwt 0 = 0 := by
  rw [pow_succ', mul_smul, F_pow_smul_basisVec_zero i n (Nat.lt_succ_self n),
    smul_algebra_smul_comm]
  have h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [h, F_smul_basisVec_last, smul_zero]

/-- Every vector of the Weyl module is the combination of the basis vectors with its
coordinates as coefficients. -/
theorem of_eq_sum (x : Fin (n + 1) → k) :
    RepModule.of (columnRep (rep q R wt n hv hwt)) x =
      ∑ j, x j • basisVec q R wt n hv hwt j := by
  simp only [basisVec, ← map_smul, ← map_sum]
  congr 1
  funext l
  simp [Finset.sum_apply, Pi.single_apply]

/-- The basis vectors are not zero. -/
theorem basisVec_ne_zero (j : Fin (n + 1)) : basisVec q R wt n hv hwt j ≠ 0 := by
  intro h
  have h1 : (Pi.single j 1 : Fin (n + 1) → k) = 0 :=
    (RepModule.of (columnRep (rep q R wt n hv hwt))).injective (by rw [map_zero]; exact h)
  have h2 := congrFun h1 j
  simp at h2

/-- A vector of the Weyl module is an eigenvector of `K μ` for the eigenvalue `c` exactly when
`q ^ (wt μ - j * pairing μ) = c` for every index `j` at which its coordinate does not vanish. -/
theorem K_smul_of_eq_smul_iff (μ : Λ) (c : k) (x : Fin (n + 1) → k) :
    Uq.K k q R μ • RepModule.of (columnRep (rep q R wt n hv hwt)) x =
        c • RepModule.of (columnRep (rep q R wt n hv hwt)) x ↔
      ∀ j : Fin (n + 1), x j ≠ 0 →
        ((q ^ (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : kˣ) : k) = c := by
  rw [K_smul_of, ← map_smul, (RepModule.of _).injective.eq_iff]
  constructor
  · intro h j hj
    have h1 := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ hj h1
  · intro h
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hj : x j = 0
    · rw [hj, mul_zero, mul_zero]
    · rw [h j hj]

/-- The coordinates of `E x`: the `l`-th one is `[n - l] x_(l + 1)`. -/
theorem mulVec_E_apply (v : kˣ) (x : Fin (n + 1) → k) (l : Fin (n + 1)) :
    (E v n).mulVec x l =
      if h : (l : ℕ) + 1 < n + 1 then qInt v ((n - (l : ℕ) : ℕ) : ℤ) * x ⟨(l : ℕ) + 1, h⟩
      else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have e : ∀ j : Fin (n + 1), E v n l j * x j =
      if (l : ℕ) + 1 = (j : ℕ) then qInt v ((n - (l : ℕ) : ℕ) : ℤ) * x j else 0 := by
    intro j
    rw [E_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => e j]
  exact sum_ite_val_eq n ((l : ℕ) + 1) fun j => qInt v ((n - (l : ℕ) : ℕ) : ℤ) * x j

/-- If the quantum integers `[1], …, [n]` do not vanish, the vectors of the Weyl module killed
by `E` are the multiples of `e_0`. -/
theorem E_smul_of_eq_zero_iff
    (hE : ∀ m : ℕ, 1 ≤ m → m ≤ n → qInt (q ^ C.d default) (m : ℤ) ≠ 0) (i : I)
    (x : Fin (n + 1) → k) :
    Uq.E k q R i • RepModule.of (columnRep (rep q R wt n hv hwt)) x = 0 ↔
      ∀ j : Fin (n + 1), j ≠ 0 → x j = 0 := by
  rw [E_smul_of, ← map_zero (RepModule.of (columnRep (rep q R wt n hv hwt))),
    (RepModule.of _).injective.eq_iff]
  constructor
  · intro h j hj
    have hj0 : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
    have hl : (j : ℕ) - 1 < n + 1 := by omega
    have h1 := congrFun h ⟨(j : ℕ) - 1, hl⟩
    rw [mulVec_E_apply] at h1
    have h2 : (j : ℕ) - 1 + 1 < n + 1 := by omega
    simp only [Pi.zero_apply] at h1
    rw [dif_pos h2] at h1
    have h3 : (⟨(j : ℕ) - 1 + 1, h2⟩ : Fin (n + 1)) = j := Fin.ext (by simp; omega)
    rw [h3] at h1
    rcases mul_eq_zero.mp h1 with h4 | h4
    · exact absurd h4 (hE _ (by omega) (by omega))
    · exact h4
  · intro h
    funext l
    rw [mulVec_E_apply]
    split_ifs with hl
    · rw [h ⟨(l : ℕ) + 1, hl⟩ (fun e => by simpa using congrArg Fin.val e), mul_zero]
      rfl
    · rfl

/-- If the quantum integers `[1], …, [n]` do not vanish, the Weyl module is generated by `e_0`
as a module over the quantum group. -/
theorem span_basisVec_zero
    (hF : ∀ m : ℕ, 1 ≤ m → m ≤ n → qInt (q ^ C.d default) (m : ℤ) ≠ 0) :
    Submodule.span (Uq k q R) {basisVec q R wt n hv hwt 0} = ⊤ := by
  have key : ∀ j : ℕ, ∀ hj : j < n + 1,
      basisVec q R wt n hv hwt ⟨j, hj⟩ ∈
        Submodule.span (Uq k q R) {basisVec q R wt n hv hwt 0} := by
    intro j
    induction j with
    | zero => intro hj; exact Submodule.subset_span rfl
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.lt_of_succ_lt hj)
      have h2 := Submodule.smul_mem _ (Uq.F k q R default) h1
      rw [F_smul_basisVec default j hj] at h2
      have h3 := Submodule.smul_mem _
        (algebraMap k (Uq k q R) (qInt (q ^ C.d default) ((j + 1 : ℕ) : ℤ))⁻¹) h2
      rw [algebraMap_smul, smul_smul, inv_mul_cancel₀ (hF (j + 1) (by omega) (by omega)),
        one_smul] at h3
      exact h3
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := (RepModule.of (columnRep (rep q R wt n hv hwt))).surjective y
  rw [of_eq_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 := Submodule.smul_mem _ (algebraMap k (Uq k q R) (x j)) (key j j.isLt)
  rw [algebraMap_smul] at h1
  exact h1

/-- If the quantum integers `[1], …, [n]` do not vanish, every nonzero submodule of the Weyl
module contains `e_0`. -/
theorem basisVec_zero_mem_of_ne_bot
    (hE : ∀ m : ℕ, 1 ≤ m → m ≤ n → qInt (q ^ C.d default) (m : ℤ) ≠ 0)
    {N : Submodule (Uq k q R) (WeylModule q R wt n hv hwt)} (hN : N ≠ ⊥) :
    basisVec q R wt n hv hwt 0 ∈ N := by
  have key : ∀ l : ℕ, ∀ x : Fin (n + 1) → k, (∀ j : Fin (n + 1), l < (j : ℕ) → x j = 0) →
      RepModule.of (columnRep (rep q R wt n hv hwt)) x ∈ N → x ≠ 0 →
      basisVec q R wt n hv hwt 0 ∈ N := by
    intro l
    induction l with
    | zero =>
      intro x hx hxN hx0
      have h0 : x 0 ≠ 0 := by
        intro h
        apply hx0
        funext j
        by_cases hj : j = 0
        · rw [hj, h]; rfl
        · exact hx j (Nat.pos_of_ne_zero fun e => hj (Fin.ext e))
      have h1 : RepModule.of (columnRep (rep q R wt n hv hwt)) x
          = x 0 • basisVec q R wt n hv hwt 0 := by
        rw [of_eq_sum]
        refine Finset.sum_eq_single 0 (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)
        rw [hx j (Nat.pos_of_ne_zero fun e => hj (Fin.ext e)), zero_smul]
      have h2 := N.smul_mem (algebraMap k (Uq k q R) (x 0)⁻¹) hxN
      rwa [algebraMap_smul, h1, smul_smul, inv_mul_cancel₀ h0, one_smul] at h2
    | succ l ih =>
      intro x hx hxN hx0
      by_cases hl : l + 1 < n + 1
      · by_cases hxl : x ⟨l + 1, hl⟩ = 0
        · refine ih x (fun j hj => ?_) hxN hx0
          by_cases hj' : (j : ℕ) = l + 1
          · have : j = ⟨l + 1, hl⟩ := Fin.ext hj'
            rw [this, hxl]
          · exact hx j (by omega)
        · have hyN := N.smul_mem (Uq.E k q R default) hxN
          rw [E_smul_of] at hyN
          refine ih _ (fun j hj => ?_) hyN ?_
          · rw [mulVec_E_apply]
            split_ifs with h
            · rw [hx ⟨(j : ℕ) + 1, h⟩ (by simp; omega), mul_zero]
            · rfl
          · intro h
            have h1 := congrFun h ⟨l, Nat.lt_of_succ_lt hl⟩
            rw [mulVec_E_apply] at h1
            simp only [Pi.zero_apply] at h1
            rw [dif_pos hl] at h1
            rcases mul_eq_zero.mp h1 with h2 | h2
            · exact hE (n - l) (by omega) (by omega) h2
            · exact hxl h2
      · exact ih x (fun j hj => absurd j.isLt (by omega)) hxN hx0
  obtain ⟨y, hyN, hy0⟩ := (Submodule.ne_bot_iff N).mp hN
  obtain ⟨x, rfl⟩ := (RepModule.of (columnRep (rep q R wt n hv hwt))).surjective y
  refine key n x (fun j hj => absurd j.isLt (by omega)) hyN ?_
  rintro rfl
  exact hy0 (map_zero _)

/-- If the quantum integers `[1], …, [n]` do not vanish, the Weyl module is a simple module
over the quantum group. -/
theorem isSimpleModule_weylModule
    (hE : ∀ m : ℕ, 1 ≤ m → m ≤ n → qInt (q ^ C.d default) (m : ℤ) ≠ 0) :
    IsSimpleModule (Uq k q R) (WeylModule q R wt n hv hwt) := by
  have : Nontrivial (WeylModule q R wt n hv hwt) :=
    ⟨⟨_, 0, basisVec_ne_zero (0 : Fin (n + 1))⟩⟩
  refine (isSimpleModule_iff _ _).mpr ⟨fun N => ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · refine Or.inr (eq_top_iff.mpr ?_)
    rw [← span_basisVec_zero hE]
    exact Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (basisVec_zero_mem_of_ne_bot hE hN))

/-! ### Quantum `𝔰𝔩₂` over the rational numbers at `q = 2` -/

section Rational

/-- The unit `2` of the field of rational numbers.  It is not a root of unity. -/
def unitTwo : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The rational number `2` is not a root of unity. -/
theorem unitTwo_pow_ne_one (m : ℕ) (hm : m ≠ 0) : unitTwo ^ m ≠ 1 := by
  intro h
  have h1 : (2 : ℚ) ^ m = 1 := by
    have := congrArg Units.val h
    simpa [unitTwo] using this
  have h2 := (pow_eq_one_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2) hm).mp h1
  norm_num at h2

/-- The powers of the rational number `2` with integer exponents are pairwise different. -/
theorem unitTwo_zpow_injective {a b : ℤ}
    (h : ((unitTwo ^ a : ℚˣ) : ℚ) = ((unitTwo ^ b : ℚˣ) : ℚ)) : a = b :=
  val_zpow_injective unitTwo_pow_ne_one h

/-- The root datum of quantum `𝔰𝔩₂` with the torus generated by `K = K_α`: the root lattice
datum of the Cartan datum of rank one with symmetrizer `1`. -/
noncomputable abbrev ratDatum : LatticeDatum (CartanDatum.rankOne 1 Nat.one_pos) (Unit →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)

/-- The weight `n ϖ` of quantum `𝔰𝔩₂`: the additive map on the root lattice with value `n` on
the simple root. -/
noncomputable def ratWeight (n : ℤ) : (Unit →₀ ℤ) →+ ℤ :=
  n • Finsupp.applyAddHom ()

/-- The value of the weight `n ϖ` on `μ = m α` is `n m`. -/
theorem ratWeight_apply (n : ℤ) (μ : Unit →₀ ℤ) : ratWeight n μ = n * μ () := by
  simp [ratWeight]

/-- The simple root of `ratDatum`, as a weight, is `2 ϖ`. -/
theorem ratDatum_pairing : ratDatum.pairing default = ratWeight 2 := by
  ext
  simp [ratDatum, RootDatum.rootLattice, CartanDatum.rankOne, ratWeight]

/-- At `q = 2`, `q - q⁻¹ ≠ 0`. -/
theorem ratWeyl_hv :
    ((unitTwo ^ (CartanDatum.rankOne 1 Nat.one_pos).d default : ℚˣ) : ℚ) -
      (((unitTwo ^ (CartanDatum.rankOne 1 Nat.one_pos).d default)⁻¹ : ℚˣ) : ℚ) ≠ 0 :=
  val_pow_sub_inv_ne_zero unitTwo_pow_ne_one Nat.one_pos

/-- The weight `n ϖ` takes the value `n` on the simple root. -/
theorem ratWeyl_hwt (n : ℕ) :
    ratWeight n (ratDatum.root default) =
      ((CartanDatum.rankOne 1 Nat.one_pos).d default : ℤ) * (n : ℤ) := by
  simp [ratWeight, ratDatum, RootDatum.rootLattice, CartanDatum.rankOne]

/-- The Weyl module of dimension `n + 1` of quantum `𝔰𝔩₂` over `ℚ` at `q = 2`. -/
abbrev RatWeylModule (n : ℕ) : Type :=
  WeylModule unitTwo ratDatum (ratWeight n) n ratWeyl_hv (ratWeyl_hwt n)

/-- The basis vector `e_j` of the Weyl module of dimension `n + 1` of quantum `𝔰𝔩₂` over `ℚ` at
`q = 2`. -/
noncomputable def ratBasisVec (n : ℕ) (j : Fin (n + 1)) : RatWeylModule n :=
  basisVec unitTwo ratDatum (ratWeight n) n ratWeyl_hv (ratWeyl_hwt n) j

/-- `K μ e_j = 2 ^ ((n - 2 j) m) e_j` for `μ = m α`. -/
theorem K_smul_ratBasisVec (n : ℕ) (μ : Unit →₀ ℤ) (j : Fin (n + 1)) :
    Uq.K ℚ unitTwo ratDatum μ • ratBasisVec n j =
      ((unitTwo ^ (((n : ℤ) - 2 * ((j : ℕ) : ℤ)) * μ ()) : ℚˣ) : ℚ) • ratBasisVec n j := by
  rw [ratBasisVec, K_smul_basisVec, ratDatum_pairing, ratWeight_apply, ratWeight_apply]
  congr 3
  ring

/-- In the module of dimension two, `F e_0 = e_1`. -/
theorem F_smul_ratBasisVec_zero :
    Uq.F ℚ unitTwo ratDatum () • ratBasisVec 1 0 = ratBasisVec 1 1 := by
  have h := F_smul_basisVec (q := unitTwo) (R := ratDatum) (wt := ratWeight 1) (n := 1)
    (hv := ratWeyl_hv) (hwt := ratWeyl_hwt 1) () 0 (by norm_num)
  rw [show ((0 + 1 : ℕ) : ℤ) = 1 by norm_num, qInt_one, one_smul] at h
  exact h

/-- The basis vectors are not zero. -/
theorem ratBasisVec_ne_zero (n : ℕ) (j : Fin (n + 1)) : ratBasisVec n j ≠ 0 :=
  basisVec_ne_zero j

end Rational

end Sl2Weyl

end QuantumGroup
