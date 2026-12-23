/-
Complete reducibility of the weight modules of quantum `sl₂` when `q` is not a root of unity.
-/
import Canon.Lemmas.QuantumSl2.Weyl
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Complete reducibility for quantum `sl₂` at generic `q`

Let `q` be a unit of a field `k` such that no quantum integer `[n]_q` with `n ≥ 1` vanishes:
`q` is not a root of unity, or `q = ±1` and `k` has characteristic zero.  Then every weight
module of quantum `sl₂` is a direct sum of the modules `V_n`.

The proof splits a module `V_n` off every non-zero idempotent endomorphism `g` of a weight
module `X`.  A non-zero column of `g` of maximal weight is a highest weight vector `x`; its
weight is an integer `n ≥ 0`, `F ^ (n + 1)` kills it, and its divided powers
`x, F x, …, F ^ n x / [n]!` are the columns of a morphism `V_n ⟶ X`.  The same construction in the
contragredient module, whose `E` and `F` are the transposes of `F` and `E`, applied to a row of
`g`, gives a morphism `X ⟶ V_n`, and the composite `V_n ⟶ X ⟶ V_n` is a non-zero scalar.  An
induction on the rank of `g` finishes the proof.

## Main statements

* `QuantumSl2.WeightModuleB.IsWt.exists_eq_natCast`: a highest weight is a non-negative integer.
* `QuantumSl2.WeightModuleB.chainMatrix_mem`: the morphism from `V_n` that a highest weight vector
  gives.
* `QuantumSl2.WeightModuleB.exists_retract_weylModule`: a retract `V_n` of a non-zero idempotent.
* `QuantumSl2.WeightModuleB.exists_weylModule_decomposition`: complete reducibility.
* `QuantumSl2.isFundamentalSummand_of_generic`: every weight module is a direct summand of a
  direct sum of tensor powers of the fundamental module.
-/

namespace QuantumSl2

open CategoryTheory QuantumGroup

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- When `q` is not a root of unity, no quantum integer `[n]_q` with `n ≥ 1` vanishes. -/
theorem qInt_ne_zero_of_not_isRoot (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (n : ℕ) (hn : n ≠ 0) :
    qInt q (n : ℤ) ≠ 0 := by
  have hv : (q : k) - (q : k)⁻¹ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    refine hq 2 (by norm_num) (Units.ext ?_)
    rw [zpow_two, Units.val_mul, Units.val_one]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ q.ne_zero
  rw [Ne, qInt_eq_zero_iff q hv]
  exact hq _ (by omega)

/-- When no quantum integer `[n]_q` with `n ≥ 1` vanishes, no quantum integer of a non-zero
integer vanishes. -/
theorem qInt_ne_zero_of_generic (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) {z : ℤ} (hz : z ≠ 0) :
    qInt q z ≠ 0 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · exact hq n fun h => hz (by rw [h, Nat.cast_zero])
  · rw [qInt_neg, neg_ne_zero]
    exact hq n fun h => hz (by rw [h, Nat.cast_zero, neg_zero])

namespace WeightModuleB

/-- The contragredient of a weight module of quantum `sl₂` for the Cartan involution: the same
weight basis, with the transposes of `F` and `E` as `E` and `F`. -/
@[reducible]
def transpose (X : WeightModuleB q) : WeightModuleB q where
  ι := X.ι
  wt := X.wt
  E := X.F.transpose
  F := X.E.transpose
  E_wt i j h := by
    have := X.F_wt j i h
    omega
  F_wt i j h := by
    have := X.E_wt j i h
    omega
  comm := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_sub, X.comm,
      Matrix.diagonal_transpose]

/-- A vector of a weight module has weight `μ` when it is a combination of basis vectors of
weight `μ`. -/
def IsWt (X : WeightModuleB q) (μ : ℤ) (x : X.ι → k) : Prop :=
  ∀ i, x i ≠ 0 → X.wt i = μ

variable {X : WeightModuleB q} {μ : ℤ} {x : X.ι → k}

/-- `F` lowers the weight of a vector by `2`. -/
theorem IsWt.mulVec_F (h : X.IsWt μ x) : X.IsWt (μ - 2) (X.F.mulVec x) := by
  intro i hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  rw [X.F_wt i j (left_ne_zero_of_mul hj), h j (right_ne_zero_of_mul hj)]

/-- `F ^ m` lowers the weight of a vector by `2 m`. -/
theorem IsWt.mulVec_F_pow (h : X.IsWt μ x) (m : ℕ) :
    X.IsWt (μ - 2 * m) ((X.F ^ m).mulVec x) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have h1 := ih.mulVec_F
    have e : μ - 2 * (m : ℤ) - 2 = μ - 2 * ((m + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rwa [e] at h1

/-- On a vector of weight `μ` the commutator of `E` and `F` is the quantum integer `[μ]_q`. -/
theorem IsWt.comm_mulVec (h : X.IsWt μ x) :
    X.E.mulVec (X.F.mulVec x) - X.F.mulVec (X.E.mulVec x) = qInt q μ • x := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, X.comm]
  ext i
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hi : x i = 0
  · rw [hi, mul_zero, mul_zero]
  · rw [h i hi]

/-- On a highest weight vector `x` of weight `μ`,
`E F ^ (m + 1) x = [m + 1]_q [μ - m]_q F ^ m x`. -/
theorem IsWt.E_mulVec_F_pow_succ (h : X.IsWt μ x) (hE : X.E.mulVec x = 0) (m : ℕ) :
    X.E.mulVec ((X.F ^ (m + 1)).mulVec x) =
      (qInt q ((m : ℤ) + 1) * qInt q (μ - m)) • (X.F ^ m).mulVec x := by
  induction m with
  | zero =>
    have hc := h.comm_mulVec
    rw [hE, Matrix.mulVec_zero, sub_zero] at hc
    simp [hc, qInt_one]
  | succ m ih =>
    have hc := (h.mulVec_F_pow (m + 1)).comm_mulVec
    have h1 : X.F.mulVec ((X.F ^ m).mulVec x) = (X.F ^ (m + 1)).mulVec x := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    have h2 : X.F.mulVec ((X.F ^ (m + 1)).mulVec x) = (X.F ^ (m + 1 + 1)).mulVec x := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [ih, Matrix.mulVec_smul, h1, h2] at hc
    have hid := qInt_weyl q μ ((m : ℤ) + 1)
    rw [sub_eq_iff_eq_add] at hc
    rw [hc, ← add_smul]
    congr 1
    push_cast
    have e1 : μ + 1 - ((m : ℤ) + 1 + 1) = μ - ((m : ℤ) + 1) := by ring
    have e2 : μ + 1 - ((m : ℤ) + 1) = μ - m := by ring
    rw [e1, e2] at hid
    linear_combination (-1 : k) * hid

/-- For `q` not a root of unity, a non-zero highest weight vector has weight `n ≥ 0`, and
`F ^ (n + 1)` kills it. -/
theorem IsWt.exists_eq_natCast (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) (h : X.IsWt μ x)
    (hE : X.E.mulVec x = 0) (hx : x ≠ 0) :
    ∃ n : ℕ, μ = n ∧ (X.F ^ (n + 1)).mulVec x = 0 := by
  classical
  have hex : ∃ m, (X.F ^ m).mulVec x = 0 :=
    ⟨Fintype.card X.ι, by rw [F_pow_eq_zero X le_rfl, Matrix.zero_mulVec]⟩
  have hd : Nat.find hex ≠ 0 := by
    intro h0
    have h1 := Nat.find_spec hex
    rw [h0, pow_zero, Matrix.one_mulVec] at h1
    exact hx h1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have h1 : (X.F ^ (n + 1)).mulVec x = 0 := by
    have := Nat.find_spec hex
    rwa [hn] at this
  have h2 : (X.F ^ n).mulVec x ≠ 0 := Nat.find_min hex (by omega)
  have h3 := h.E_mulVec_F_pow_succ hE n
  rw [h1, Matrix.mulVec_zero] at h3
  have h4 : qInt q ((n : ℤ) + 1) * qInt q (μ - n) = 0 :=
    (smul_eq_zero.mp h3.symm).resolve_right h2
  have h5 : qInt q (μ - n) = 0 := by
    refine (mul_eq_zero.mp h4).resolve_left ?_
    have := hq (n + 1) (Nat.succ_ne_zero n)
    rwa [Nat.cast_add, Nat.cast_one] at this
  refine ⟨n, ?_, h1⟩
  by_contra hne
  exact qInt_ne_zero_of_generic hq (sub_ne_zero.mpr hne) h5

/-- The matrix with columns the divided powers `x, F x, …, F ^ n x / [n]!`. -/
def chainMatrix (X : WeightModuleB q) (n : ℕ) (x : X.ι → k) :
    Matrix X.ι (weylModule q n).ι k :=
  Matrix.of fun i (a : Fin (n + 1)) => (qFactorial q a)⁻¹ * (X.F ^ (a : ℕ)).mulVec x i

/-- The columns of the product of a matrix `M` with the matrix of the divided powers of `F` on `x`
are the images under `M` of these divided powers. -/
theorem mul_chainMatrix_apply (M : Matrix X.ι X.ι k) (n : ℕ) (i : X.ι) (b : Fin (n + 1)) :
    (M * chainMatrix X n x) i b =
      (qFactorial q b)⁻¹ * M.mulVec ((X.F ^ (b : ℕ)).mulVec x) i := by
  change ∑ l, M i l * ((qFactorial q b)⁻¹ * (X.F ^ (b : ℕ)).mulVec x l) =
    (qFactorial q b)⁻¹ * ∑ l, M i l * (X.F ^ (b : ℕ)).mulVec x l
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

/-- A highest weight vector `x` of weight `n ≥ 0` that `F ^ (n + 1)` kills gives a morphism from
the module `V_n`, which sends the basis vector `v_a` to `F ^ a x / [a]!`. -/
theorem chainMatrix_mem (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) {n : ℕ} (h : X.IsWt n x)
    (hE : X.E.mulVec x = 0) (hF : (X.F ^ (n + 1)).mulVec x = 0) :
    chainMatrix X n x ∈ homSubmodule (weylModule q n) X := by
  have h0 (m : ℕ) : qInt q ((m : ℤ) + 1) ≠ 0 := by
    have := hq (m + 1) (Nat.succ_ne_zero m)
    rwa [Nat.cast_succ] at this
  have hfac (m : ℕ) : qFactorial q m ≠ 0 :=
    qFactorial_ne_zero_of_qInt_ne_zero q (fun i hi _ => hq i (by omega)) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.ext fun i (b : Fin (n + 1)) => ?_
    refine Eq.trans ?_ (mul_chainMatrix_apply X.E n i b).symm
    change ∑ a : Fin (n + 1), (qFactorial q a)⁻¹ * (X.F ^ (a : ℕ)).mulVec x i *
      (weylModule q n).E a b = _
    obtain ⟨b, hb⟩ := b
    cases b with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec, hE, Pi.zero_apply, mul_zero]
      refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
      change (if (0 : ℕ) = (a : ℕ) + 1 then qInt q ((n : ℤ) - (a : ℕ)) else 0) = 0
      exact if_neg (Nat.succ_ne_zero _).symm
    | succ m =>
      rw [h.E_mulVec_F_pow_succ hE m, Fintype.sum_eq_single (⟨m, by omega⟩ : Fin (n + 1)),
        show (weylModule q n).E ⟨m, by omega⟩ ⟨m + 1, hb⟩ = qInt q ((n : ℤ) - m) from if_pos rfl,
        Pi.smul_apply, smul_eq_mul, qFactorial_succ]
      · have h1 := hfac m
        have h2 := h0 m
        field_simp
      · intro a ha
        rw [show (weylModule q n).E a ⟨m + 1, hb⟩ = 0 from
          if_neg fun h' => ha (Fin.ext (by simp only at h' ⊢; omega)), mul_zero]
  · refine Matrix.ext fun i (b : Fin (n + 1)) => ?_
    refine Eq.trans ?_ (mul_chainMatrix_apply X.F n i b).symm
    change ∑ a : Fin (n + 1), (qFactorial q a)⁻¹ * (X.F ^ (a : ℕ)).mulVec x i *
      (weylModule q n).F a b = _
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    by_cases hb : (b : ℕ) + 1 < n + 1
    · rw [Fintype.sum_eq_single (⟨(b : ℕ) + 1, hb⟩ : Fin (n + 1)),
        show (weylModule q n).F ⟨(b : ℕ) + 1, hb⟩ b = qInt q ((b : ℕ) + 1 : ℤ) from if_pos rfl,
        qFactorial_succ]
      · have h1 := hfac b
        have h2 := h0 b
        field_simp
      · intro a ha
        rw [show (weylModule q n).F a b = 0 from if_neg fun h' => ha (Fin.ext h'), mul_zero]
    · have hbn : (b : ℕ) + 1 = n + 1 := by omega
      rw [hbn, hF, Pi.zero_apply, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [show (weylModule q n).F a b = 0 from if_neg (by omega), mul_zero]
  · intro i (a : Fin (n + 1)) hia
    have := h.mulVec_F_pow (a : ℕ) i (right_ne_zero_of_mul hia)
    rw [this]
    rfl

/-- The matrix with columns the divided powers `x, F x, …, F ^ n x / [n]!` is fixed by left
multiplication with a matrix that commutes with `F` and fixes `x`. -/
theorem mul_chainMatrix {G : Matrix X.ι X.ι k} (hG : G * X.F = X.F * G) (hx : G.mulVec x = x)
    (n : ℕ) : G * chainMatrix X n x = chainMatrix X n x := by
  refine Matrix.ext fun i (a : Fin (n + 1)) => ?_
  have hc : Commute G (X.F ^ (a : ℕ)) := Commute.pow_right hG _
  rw [mul_chainMatrix_apply, Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec, hx]
  rfl

/-- The transpose of a morphism to the contragredient of `X` is a morphism from `X` to the
contragredient. -/
theorem transpose_mem_homSubmodule {X Y : WeightModuleB q} {f : Matrix X.ι Y.ι k}
    (hf : f ∈ homSubmodule Y X.transpose) : f.transpose ∈ homSubmodule X Y.transpose := by
  obtain ⟨h1, h2, h3⟩ := hf
  have h1' : f * Y.E = X.F.transpose * f := h1
  have h2' : f * Y.F = X.E.transpose * f := h2
  refine ⟨?_, ?_, fun i j h => (h3 j i h).symm⟩
  · have := congrArg Matrix.transpose h2'
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    exact this.symm
  · have := congrArg Matrix.transpose h1'
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    exact this.symm

/-- For `q` not a root of unity the Gaussian binomial coefficients `[n choose a]`, `a ≤ n`, do not
vanish. -/
theorem qBinomial_ne_zero_of_generic (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) {n a : ℕ}
    (ha : a ≤ n) : qBinomial q n a ≠ 0 := by
  have h : qFactorial q n ≠ 0 :=
    qFactorial_ne_zero_of_qInt_ne_zero q (fun i hi _ => hq i (by omega)) le_rfl
  rw [← qBinomial_mul_qFactorial q ha] at h
  exact left_ne_zero_of_mul h

/-- The diagonal matrix with entries `1 / [n choose a]`, which identifies the contragredient of
`V_n` with `V_n` when `q` is not a root of unity. -/
def weylDiag (q : kˣ) (n : ℕ) : Matrix (weylModule q n).ι (weylModule q n).ι k :=
  Matrix.diagonal fun a : Fin (n + 1) => (qBinomial q n a)⁻¹

/-- For `q` not a root of unity the diagonal matrix with entries `1 / [n choose a]` is a morphism
from the contragredient of `V_n` to `V_n`. -/
theorem weylDiag_mem (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) (n : ℕ) :
    weylDiag q n ∈ homSubmodule (weylModule q n).transpose (weylModule q n) := by
  have key (a : ℕ) (ha : a + 1 ≤ n) : (qBinomial q n a)⁻¹ * qInt q ((a : ℤ) + 1) =
      qInt q ((n : ℤ) - a) * (qBinomial q n (a + 1))⁻¹ := by
    have h1 := qBinomial_ne_zero_of_generic hq (show a ≤ n by omega)
    have h2 := qBinomial_ne_zero_of_generic hq ha
    have h3 := qInt_mul_qBinomial_succ q n a
    field_simp
    rw [h3, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.ext fun (a b : Fin (n + 1)) => ?_
    refine (Matrix.diagonal_mul (fun a : Fin (n + 1) => (qBinomial q n a)⁻¹)
      (weylModule q n).F.transpose a b).trans (Eq.trans ?_ (Matrix.mul_diagonal
        (fun a : Fin (n + 1) => (qBinomial q n a)⁻¹) (weylModule q n).E a b).symm)
    change (qBinomial q n a)⁻¹ * (if (b : ℕ) = a + 1 then qInt q ((a : ℕ) + 1 : ℤ) else 0) =
      (if (b : ℕ) = a + 1 then qInt q ((n : ℤ) - (a : ℕ)) else 0) * (qBinomial q n b)⁻¹
    by_cases hab : (b : ℕ) = a + 1
    · rw [if_pos hab, if_pos hab, hab]
      exact key a (by omega)
    · rw [if_neg hab, if_neg hab, mul_zero, zero_mul]
  · refine Matrix.ext fun (a b : Fin (n + 1)) => ?_
    refine (Matrix.diagonal_mul (fun a : Fin (n + 1) => (qBinomial q n a)⁻¹)
      (weylModule q n).E.transpose a b).trans (Eq.trans ?_ (Matrix.mul_diagonal
        (fun a : Fin (n + 1) => (qBinomial q n a)⁻¹) (weylModule q n).F a b).symm)
    change (qBinomial q n a)⁻¹ * (if (a : ℕ) = b + 1 then qInt q ((n : ℤ) - (b : ℕ)) else 0) =
      (if (a : ℕ) = b + 1 then qInt q ((b : ℕ) + 1 : ℤ) else 0) * (qBinomial q n b)⁻¹
    by_cases hab : (a : ℕ) = b + 1
    · rw [if_pos hab, if_pos hab, hab, mul_comm, ← key b (by omega), mul_comm]
    · rw [if_neg hab, if_neg hab, mul_zero, zero_mul]
  · intro (a : Fin (n + 1)) (b : Fin (n + 1)) hab
    have : a = b := by
      by_contra hne
      exact hab (Matrix.diagonal_apply_ne _ hne)
    rw [this]

/-- For `q` not a root of unity, every non-zero idempotent endomorphism `g` of a weight module
splits off a module `V_n`: there are `v : V_n ⟶ X` and `u : X ⟶ V_n` with `v ≫ u = 𝟙`,
`g ≫ u = u` and `v ≫ g = v`. -/
theorem exists_retract_weylModule (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0)
    {X : WeightModuleB q} (g : X ⟶ X) (hg : g ≫ g = g) (h0 : g ≠ 0) :
    ∃ (n : ℕ) (u : X ⟶ weylModule q n) (v : weylModule q n ⟶ X),
      v ≫ u = 𝟙 _ ∧ g ≫ u = u ∧ v ≫ g = v := by
  classical
  let G : Matrix X.ι X.ι k := g.1
  have hGG : G * G = G := congrArg Subtype.val hg
  have hGE : G * X.E = X.E * G := g.2.1
  have hGF : G * X.F = X.F * G := g.2.2.1
  have hGwt : ∀ i j, G i j ≠ 0 → X.wt i = X.wt j := g.2.2.2
  let S : Finset X.ι := Finset.univ.filter fun j => ∃ i, G i j ≠ 0
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine h0 (hom_ext (Matrix.ext fun i j => ?_))
    by_contra hij
    have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij⟩
    rw [hne] at this
    exact absurd this (Finset.notMem_empty _)
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image S X.wt hS
  obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hj₀).2
  have hcol : ∀ j, X.wt j₀ < X.wt j → ∀ i, G i j = 0 := by
    intro j hj i
    by_contra hij
    exact absurd (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij⟩)) (not_le.mpr hj)
  let w : X.ι → k := fun i => G i j₀
  let φ : X.ι → k := fun j => G i₀ j
  have hi₀wt : X.wt i₀ = X.wt j₀ := hGwt i₀ j₀ hi₀
  have hw : X.IsWt (X.wt j₀) w := fun i hi => hGwt i j₀ hi
  have hφ : X.transpose.IsWt (X.wt j₀) φ := fun j hj => (hGwt i₀ j hj).symm.trans hi₀wt
  have hwE : X.E.mulVec w = 0 := by
    ext i
    have h1 : X.E.mulVec w i = (G * X.E) i j₀ := by
      rw [hGE]
      rfl
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : X.E l j₀ = 0
    · rw [hl, mul_zero]
    · rw [hcol l (by have := X.E_wt l j₀ hl; omega) i, zero_mul]
  have hφE : X.transpose.E.mulVec φ = 0 := by
    ext j
    have h1 : X.transpose.E.mulVec φ j = (X.F * G) i₀ j := by
      rw [← hGF, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : X.F i₀ l = 0
    · rw [hl, zero_mul]
    · by_cases hlj : G l j = 0
      · rw [hlj, mul_zero]
      · exfalso
        have h2 := X.F_wt i₀ l hl
        have h3 := hGwt l j hlj
        exact hlj (hcol j (by omega) l)
  have hGw : G.mulVec w = w := by
    ext i
    have h1 : G.mulVec w i = (G * G) i j₀ := rfl
    rw [h1, hGG]
  have hGφ : G.transpose.mulVec φ = φ := by
    ext j
    have h1 : G.transpose.mulVec φ j = (G * G) i₀ j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h1, hGG]
  have hpair : ∑ l, φ l * w l = G i₀ j₀ := by
    have h1 : ∑ l, φ l * w l = (G * G) i₀ j₀ := rfl
    rw [h1, hGG]
  have hw0 : w ≠ 0 := fun h => hi₀ (congrFun h i₀)
  have hφ0 : φ ≠ 0 := fun h => hi₀ (congrFun h j₀)
  obtain ⟨n, hn, hwF⟩ := hw.exists_eq_natCast hq hwE hw0
  obtain ⟨n', hn', hφF⟩ := hφ.exists_eq_natCast hq hφE hφ0
  have hnn : n' = n := by
    have := hn'.symm.trans hn
    exact_mod_cast this
  subst hnn
  rw [hn] at hw hφ
  let f : weylModule q n' ⟶ X := ⟨chainMatrix X n' w, chainMatrix_mem hq hw hwE hwF⟩
  let p : X ⟶ weylModule q n' :=
    ⟨weylDiag q n' * (chainMatrix X.transpose n' φ).transpose,
      mul_mem_homSubmodule (Y := (weylModule q n').transpose)
        (transpose_mem_homSubmodule (chainMatrix_mem hq hφ hφE hφF)) (weylDiag_mem hq n')⟩
  have hn1 : qInt q ((n' : ℤ) + 1) ≠ 0 := by
    have := hq (n' + 1) (Nat.succ_ne_zero n')
    rwa [Nat.cast_succ] at this
  obtain ⟨c, hc⟩ := end_weylModule hn1 (f ≫ p)
  have hc1 : c = G i₀ j₀ := by
    have h1 : (f ≫ p).1 (0 : Fin (n' + 1)) (0 : Fin (n' + 1)) = c := by
      rw [hc]
      change c • (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) k) 0 0 = c
      rw [Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [← h1, ← hpair]
    change ∑ l, (weylDiag q n' * (chainMatrix X.transpose n' φ).transpose) (0 : Fin (n' + 1)) l *
      chainMatrix X n' w l (0 : Fin (n' + 1)) = _
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : (weylDiag q n' * (chainMatrix X.transpose n' φ).transpose) (0 : Fin (n' + 1)) l =
        φ l := by
      refine (Matrix.diagonal_mul (fun a : Fin (n' + 1) => (qBinomial q n' a)⁻¹)
        (chainMatrix X.transpose n' φ).transpose 0 l).trans ?_
      change (qBinomial q n' 0)⁻¹ * ((qFactorial q 0)⁻¹ * (X.transpose.F ^ 0).mulVec φ l) = φ l
      rw [qBinomial_zero_right, qFactorial_zero, inv_one, one_mul, one_mul, pow_zero,
        Matrix.one_mulVec]
    have h3 : chainMatrix X n' w l (0 : Fin (n' + 1)) = w l := by
      change (qFactorial q 0)⁻¹ * (X.F ^ 0).mulVec w l = w l
      rw [qFactorial_zero, inv_one, one_mul, pow_zero, Matrix.one_mulVec]
    rw [h2, h3]
  have hc0 : c ≠ 0 := by
    rw [hc1]
    exact hi₀
  refine ⟨n', c⁻¹ • p, f, ?_, ?_, ?_⟩
  · rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rw [Linear.comp_smul]
    congr 1
    refine hom_ext ?_
    change weylDiag q n' * (chainMatrix X.transpose n' φ).transpose * G =
      weylDiag q n' * (chainMatrix X.transpose n' φ).transpose
    have hGt : G.transpose * X.transpose.F = X.transpose.F * G.transpose := by
      change G.transpose * X.E.transpose = X.E.transpose * G.transpose
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hGE]
    have h1 := mul_chainMatrix (X := X.transpose) hGt hGφ n'
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at h2
    rw [Matrix.mul_assoc, h2]
  · refine hom_ext ?_
    exact mul_chainMatrix hGF hGw n'

/-- Splitting a retract off an idempotent matrix lowers its rank. -/
theorem rank_sub_mul_lt {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (G : Matrix ι ι k) (U : Matrix κ ι k) (V : Matrix ι κ k) (hGG : G * G = G)
    (hUV : U * V = 1) (hGV : G * V = V) (hUG : U * G = U) :
    (G - V * U).rank < G.rank := by
  have hle : LinearMap.range (G - V * U).mulVecLin ≤ LinearMap.range G.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(G - V * U).mulVec x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub,
      ← Matrix.mul_assoc, hGG, hGV]
  obtain ⟨a⟩ := ‹Nonempty κ›
  have hy : V.mulVec (Pi.single a 1) ∈ LinearMap.range G.mulVecLin :=
    ⟨V.mulVec (Pi.single a 1), by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hGV]⟩
  have hy' : V.mulVec (Pi.single a 1) ∉ LinearMap.range (G - V * U).mulVecLin := by
    rintro ⟨x, hx⟩
    have h1 := congrArg U.mulVec hx
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_sub,
      ← Matrix.mul_assoc, hUG, hUV, Matrix.one_mul, sub_self, Matrix.zero_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 a
    rw [Pi.single_eq_same, Pi.zero_apply] at h2
    exact zero_ne_one h2
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun h => hy' (h ▸ hy))

/-- For `q` not a root of unity, every idempotent endomorphism of a weight module is a sum of
orthogonal idempotents that factor through modules `V_n` as retracts. -/
theorem exists_weylModule_decomposition_of_idem (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0)
    {X : WeightModuleB q} (g : X ⟶ X) (hg : g ≫ g = g) :
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (u : ∀ j, X ⟶ weylModule q (n j))
      (v : ∀ j, weylModule q (n j) ⟶ X),
      (∀ j, v j ≫ u j = 𝟙 _) ∧ (∀ i j, i ≠ j → v i ≫ u j = 0) ∧ ∑ j, u j ≫ v j = g := by
  classical
  induction hr : g.1.rank using Nat.strong_induction_on generalizing g with
  | _ r ih =>
    by_cases h0 : g = 0
    · refine ⟨PEmpty, inferInstance, fun j => j.elim, fun j => j.elim, fun j => j.elim,
        fun j => j.elim, fun j => j.elim, ?_⟩
      rw [h0]
      rfl
    · obtain ⟨n₀, u₀, v₀, h1, h2, h3⟩ := exists_retract_weylModule hq g hg h0
      have hlt : (g - u₀ ≫ v₀).1.rank < r := by
        rw [← hr]
        exact rank_sub_mul_lt (κ := Fin (n₀ + 1)) g.1 u₀.1 v₀.1 (congrArg Subtype.val hg)
          (congrArg Subtype.val h1) (congrArg Subtype.val h3) (congrArg Subtype.val h2)
      have hg' : (g - u₀ ≫ v₀) ≫ (g - u₀ ≫ v₀) = g - u₀ ≫ v₀ := by
        have e1 : g ≫ u₀ ≫ v₀ = u₀ ≫ v₀ := by rw [← Category.assoc, h2]
        have e2 : (u₀ ≫ v₀) ≫ g = u₀ ≫ v₀ := by rw [Category.assoc, h3]
        have e3 : (u₀ ≫ v₀) ≫ u₀ ≫ v₀ = u₀ ≫ v₀ := by
          rw [Category.assoc, ← Category.assoc v₀, h1, Category.id_comp]
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, hg, e1, e2, e3]
        abel
      obtain ⟨J, hJ, n, u, v, hvu, horth, hsum⟩ := ih _ hlt (g - u₀ ≫ v₀) hg' rfl
      have hu : ∀ j, (g - u₀ ≫ v₀) ≫ u j = u j := by
        intro j
        rw [← hsum, Preadditive.sum_comp, Finset.sum_eq_single j]
        · rw [Category.assoc, hvu, Category.comp_id]
        · intro i _ hij
          rw [Category.assoc, horth i j hij, Limits.comp_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hv : ∀ j, v j ≫ (g - u₀ ≫ v₀) = v j := by
        intro j
        rw [← hsum, Preadditive.comp_sum, Finset.sum_eq_single j]
        · rw [← Category.assoc, hvu, Category.id_comp]
        · intro i _ hij
          rw [← Category.assoc, horth j i (Ne.symm hij), Limits.zero_comp]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hv₀ : v₀ ≫ (g - u₀ ≫ v₀) = 0 := by
        rw [Preadditive.comp_sub, h3, ← Category.assoc, h1, Category.id_comp, sub_self]
      have hu₀ : (g - u₀ ≫ v₀) ≫ u₀ = 0 := by
        rw [Preadditive.sub_comp, h2, Category.assoc, h1, Category.comp_id, sub_self]
      refine ⟨Option J, inferInstance, fun o => o.elim n₀ n,
        fun o => match o with
          | none => u₀
          | some j => u j,
        fun o => match o with
          | none => v₀
          | some j => v j, ?_, ?_, ?_⟩
      · rintro (_ | j)
        · exact h1
        · exact hvu j
      · rintro (_ | i) (_ | j) hij
        · exact absurd rfl hij
        · change v₀ ≫ u j = 0
          rw [← hu j, ← Category.assoc, hv₀, Limits.zero_comp]
        · change v i ≫ u₀ = 0
          rw [← hv i, Category.assoc, hu₀, Limits.comp_zero]
        · exact horth i j fun h => hij (congrArg some h)
      · rw [Fintype.sum_option]
        change u₀ ≫ v₀ + ∑ j, u j ≫ v j = g
        rw [hsum]
        abel

/-- **Complete reducibility.** For `q` not a root of unity (no quantum integer `[n]_q` with
`n ≥ 1` vanishes), every weight module of quantum `sl₂` is a direct sum of modules `V_n`. -/
theorem exists_weylModule_decomposition (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0)
    (X : WeightModuleB q) :
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (u : ∀ j, X ⟶ weylModule q (n j))
      (v : ∀ j, weylModule q (n j) ⟶ X),
      (∀ j, v j ≫ u j = 𝟙 _) ∧ (∀ i j, i ≠ j → v i ≫ u j = 0) ∧ ∑ j, u j ≫ v j = 𝟙 X :=
  exists_weylModule_decomposition_of_idem hq (𝟙 X) (Category.id_comp _)

end WeightModuleB

/-- For `q` not a root of unity, every weight module of quantum `sl₂` is a direct summand of a
direct sum of tensor powers of the fundamental module. -/
theorem isFundamentalSummand_of_generic (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0)
    (X : WeightModuleB q) : IsFundamentalSummand q X := by
  obtain ⟨J, _, n, u, v, -, -, h⟩ := WeightModuleB.exists_weylModule_decomposition hq X
  exact IsFundamentalSummand.of_sum (fun j => weylModule q (n j))
    (fun j => isFundamentalSummand_weylModule (n j) fun i hi _ => hq i (by omega)) u v h

end QuantumSl2
