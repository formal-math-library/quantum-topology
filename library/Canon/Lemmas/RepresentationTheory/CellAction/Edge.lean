import Canon.Lemmas.RepresentationTheory.CellAction.Pull
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Tactic.FieldSimp

/-!
# The cell ideals of an edge

For two letters `s`, `o` with non-zero pairings the ideal of level `j` with top `s` is generated
by the other variables, the invariant quadratic form of the edge and `X o ^ j`. Modulo the first
two, `(root o + nbrSum o) ^ j` is a combination of `nbrSum o ^ j` and `root o * nbrSum o ^ (j - 1)`
with coefficients `pairSeq`, and a point of the isotropic line over a quadratic algebra detects
them.
-/

open MvPolynomial

namespace CellAction

variable {k S : Type*} [Field k]

/-- The two coefficients of `(1 + η) ^ j`, where `η * η = -c`. -/
def pairSeq (c : k) : ℕ → k × k
  | 0 => (1, 0)
  | j + 1 => ((pairSeq c j).1 - c * (pairSeq c j).2, (pairSeq c j).1 + (pairSeq c j).2)

theorem pairSeq_one (c : k) : pairSeq c 1 = (1, 1) := by simp [pairSeq]

theorem pairSeq_norm (c : k) (j : ℕ) :
    (pairSeq c j).1 ^ 2 + c * (pairSeq c j).2 ^ 2 = (1 + c) ^ j := by
  induction j with
  | zero => simp [pairSeq]
  | succ j ih => rw [pairSeq, pow_succ (1 + c), ← ih]; ring

theorem pairSeq_sub (c : k) (j : ℕ) :
    (pairSeq c (j + 1)).2 - (pairSeq c (j + 1)).1 = (1 + c) * (pairSeq c j).2 := by
  simp only [pairSeq]; ring

theorem pow_eq_pairSeq (c : k) (j : ℕ) :
    (⟨1, 1⟩ : QuadraticAlgebra k (-c) 0) ^ j = ⟨(pairSeq c j).1, (pairSeq c j).2⟩ := by
  induction j with
  | zero => ext <;> simp [pairSeq] <;> rfl
  | succ j ih =>
    rw [pow_succ, ih]
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pairSeq] <;> ring

/-- The point of the quadratic algebra on the isotropic line of a form. -/
theorem isotropic_eq {c e f : k} (he : e ≠ 0) (hf : f ≠ 0) (h2 : (2 : k) ≠ 0)
    (hc : c + 1 = 4 / (e * f)) :
    ((⟨e, 0⟩ : QuadraticAlgebra k (-c) 0) * ⟨-e⁻¹, 0⟩ ^ 2 +
      ⟨e, 0⟩ * ⟨f, 0⟩ * (⟨-e⁻¹, 0⟩ * ⟨(2 : k)⁻¹, (2 : k)⁻¹⟩) +
      ⟨f, 0⟩ * ⟨(2 : k)⁻¹, (2 : k)⁻¹⟩ ^ 2) = 0 := by
  obtain rfl : c = 4 / (e * f) - 1 := eq_sub_of_add_eq hc
  rw [pow_two, pow_two]
  ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] <;>
    field_simp <;> ring

namespace Weights

variable [NeZero (2 : k)] [Fintype S] [DecidableEq S] (Ω : Weights k S)

/-- The constant of an edge: one less than four over the product of its two pairings. -/
def edgeConst (s o : S) : k := 4 / (Ω.entry s o * Ω.entry o s) - 1

/-- Two distinct letters with non-zero pairings. -/
structure IsEdge (s o : S) : Prop where
  ne : s ≠ o
  entry_ne : Ω.entry s o ≠ 0
  entry_ne' : Ω.entry o s ≠ 0

variable {Ω} in
omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem IsEdge.symm {s o : S} (h : Ω.IsEdge s o) : Ω.IsEdge o s :=
  ⟨h.ne.symm, h.entry_ne', h.entry_ne⟩

variable {Ω} in
omit [Fintype S] [DecidableEq S] in
theorem IsEdge.one_add_edgeConst_ne_zero {s o : S} (h : Ω.IsEdge s o) :
    1 + Ω.edgeConst s o ≠ 0 := by
  rw [edgeConst, add_sub_cancel]
  refine div_ne_zero ?_ (mul_ne_zero h.entry_ne h.entry_ne')
  rw [show (4 : k) = 2 * 2 by norm_num]
  exact mul_ne_zero two_ne_zero two_ne_zero

/-- The invariant quadratic form of an edge. -/
noncomputable def quad (s o : S) : MvPolynomial S k :=
  C (Ω.entry s o) * X s ^ 2 + C (Ω.entry s o * Ω.entry o s) * (X s * X o) +
    C (Ω.entry o s) * X o ^ 2

/-- The ideal of the other variables and the quadratic form of an edge. -/
noncomputable def edgeIdeal (s o : S) : Ideal (MvPolynomial S k) :=
  Ideal.span (insert (Ω.quad s o) (X '' {a | a ≠ s ∧ a ≠ o}))

/-- The ideal of level `j` of an edge with top letter `s`. -/
noncomputable def levelIdeal (s o : S) (j : ℕ) : Ideal (MvPolynomial S k) :=
  Ω.edgeIdeal s o ⊔ Ideal.span {X o ^ j}

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem edgeIdeal_comm (s o : S) : Ω.edgeIdeal s o = Ω.edgeIdeal o s := by
  have h : Ω.quad s o = Ω.quad o s := by rw [quad, quad, mul_comm (Ω.entry o s)]; ring
  rw [edgeIdeal, edgeIdeal, h]
  simp only [and_comm]

variable {s o : S}

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem edgeIdeal_le_levelIdeal (j : ℕ) : Ω.edgeIdeal s o ≤ Ω.levelIdeal s o j := le_sup_left

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem X_mem_edgeIdeal {a : S} (h1 : a ≠ s) (h2 : a ≠ o) :
    (X a : MvPolynomial S k) ∈ Ω.edgeIdeal s o :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨a, ⟨h1, h2⟩, rfl⟩)

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem quad_mem_edgeIdeal : Ω.quad s o ∈ Ω.edgeIdeal s o :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem pow_mem_levelIdeal (j : ℕ) : (X o : MvPolynomial S k) ^ j ∈ Ω.levelIdeal s o j :=
  Ideal.mem_sup_right (Ideal.subset_span rfl)

omit [NeZero (2 : k)] in
/-- Modulo the other variables the neighbour sum is a multiple of the variable of the partner. -/
theorem nbrSum_add_mem (hne : s ≠ o) :
    Ω.nbrSum o + C (Ω.entry s o) * X s ∈ Ω.edgeIdeal s o := by
  rw [nbrSum, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ s⟩),
    neg_add_rev, neg_add_cancel_right]
  refine neg_mem (sum_mem fun a ha => Ideal.mul_mem_left _ _ ?_)
  obtain ⟨has, ha'⟩ := Finset.mem_erase.1 ha
  exact Ω.X_mem_edgeIdeal has (Finset.ne_of_mem_erase ha')

omit [NeZero (2 : k)] in
/-- The square of the root relation on an edge. -/
theorem root_sq_add_mem (h : Ω.IsEdge s o) :
    Ω.root o * Ω.root o + C (Ω.edgeConst s o) * (Ω.nbrSum o * Ω.nbrSum o) ∈
      Ω.edgeIdeal s o := by
  have hM := Ω.nbrSum_add_mem (s := s) (o := o) h.ne
  set M := Ω.nbrSum o + C (Ω.entry s o) * X s
  set c := Ω.edgeConst s o with hc
  set e := Ω.entry s o
  set f := Ω.entry o s
  have hN : Ω.nbrSum o = M - C e * X s := (add_sub_cancel_right _ _).symm
  have h1 : (C (1 + c) : MvPolynomial S k) * (C e * C e) = C (4 / f) * C e := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    simp only [hc, edgeConst, add_sub_cancel, e, f]
    have := h.entry_ne; have := h.entry_ne'
    field_simp
  have h2 : (C (4 / f) : MvPolynomial S k) * C f = 4 := by
    rw [← map_mul, div_mul_cancel₀ _ h.entry_ne', map_ofNat]
  have : Ω.root o * Ω.root o + C c * (Ω.nbrSum o * Ω.nbrSum o) = C (4 / f) * Ω.quad s o +
      M * (-2 * (2 * X o + C e * X s) + M + C c * (M - 2 * (C e * X s))) := by
    rw [Ω.root_eq, hN, quad, map_mul]
    rw [map_add, map_one] at h1
    linear_combination (X s ^ 2) * h1 - (C e * X s * X o + X o ^ 2) * h2
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ Ω.quad_mem_edgeIdeal) (Ideal.mul_mem_right _ _ hM)

/-- A span is stable under a Demazure operator if its generators go into it. -/
theorem demazure_mem_span {t : S} {G : Set (MvPolynomial S k)}
    (hG : ∀ g ∈ G, Ω.demazure t g ∈ Ideal.span G) :
    ∀ f ∈ Ideal.span G, Ω.demazure t f ∈ Ideal.span G := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul r p hp hD =>
    rw [smul_eq_mul, demazure_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hD)

theorem demazure_mem_edgeIdeal (hne : s ≠ o) :
    ∀ f ∈ Ω.edgeIdeal s o, Ω.demazure o f ∈ Ω.edgeIdeal s o := by
  refine Ω.demazure_mem_span fun g hg => ?_
  rcases hg with rfl | ⟨a, ⟨-, ha⟩, rfl⟩
  · have hC : ∀ c : k, Ω.demazure o (C c) = 0 := fun c => Ω.demazure_eq_zero.2 (Ω.refl_C o c)
    have : Ω.demazure o (Ω.quad s o) =
        C (Ω.entry o s) * (Ω.nbrSum o + C (Ω.entry s o) * X s) := by
      simp only [quad, pow_two, map_add, demazure_mul, hC, demazure_X_self,
        Ω.demazure_X_of_ne hne, refl_X_self, Ω.refl_X_of_ne hne, refl_C, map_mul]
      linear_combination (-(C (Ω.entry o s))) * Ω.root_eq o
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ω.nbrSum_add_mem hne)
  · rw [Ω.demazure_X_of_ne ha]; exact zero_mem _

theorem parts_mem_edgeIdeal (hne : s ≠ o) {f : MvPolynomial S k} (hf : f ∈ Ω.edgeIdeal s o) :
    Ω.evenPart o f ∈ Ω.edgeIdeal s o ∧ Ω.oddPart o f ∈ Ω.edgeIdeal s o := by
  have ho : Ω.oddPart o f ∈ Ω.edgeIdeal s o :=
    Ideal.mul_mem_left _ _ (Ω.demazure_mem_edgeIdeal hne f hf)
  refine ⟨?_, ho⟩
  rw [eq_sub_of_add_eq (Ω.evenPart_add_root_mul_oddPart o f)]
  exact sub_mem hf (Ideal.mul_mem_left _ _ ho)

theorem demazure_mem_levelIdeal (hne : s ≠ o) (j : ℕ) :
    ∀ f ∈ Ω.levelIdeal s o j, Ω.demazure s f ∈ Ω.levelIdeal s o j := by
  intro f hf
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hf
  rw [map_add]
  refine add_mem (Ω.edgeIdeal_le_levelIdeal j ?_) (Ideal.mem_sup_right ?_)
  · rw [edgeIdeal_comm] at hp ⊢
    exact Ω.demazure_mem_edgeIdeal hne.symm p hp
  · refine Ω.demazure_mem_span (fun g hg => ?_) q hq
    rw [Set.mem_singleton_iff.1 hg, Ω.demazure_eq_zero.2 (by
      rw [map_pow, Ω.refl_X_of_ne hne.symm])]
    exact zero_mem _

/-! ### Powers of the variable of the partner -/

omit [NeZero (2 : k)] in
theorem root_pow_sub_mem (h : Ω.IsEdge s o) (j : ℕ) :
    (Ω.root o + Ω.nbrSum o) ^ (j + 1) -
      (C (pairSeq (Ω.edgeConst s o) (j + 1)).1 * Ω.nbrSum o ^ (j + 1) +
        Ω.root o * (C (pairSeq (Ω.edgeConst s o) (j + 1)).2 * Ω.nbrSum o ^ j)) ∈
      Ω.edgeIdeal s o := by
  induction j with
  | zero => simp [pairSeq_one, add_comm]
  | succ j ih =>
    set c := Ω.edgeConst s o
    set a := (pairSeq c (j + 1)).1 with ha
    set b := (pairSeq c (j + 1)).2 with hb
    have h1 : (pairSeq c (j + 1 + 1)).1 = a - c * b := rfl
    have h2 : (pairSeq c (j + 1 + 1)).2 = a + b := rfl
    rw [h1, h2, map_sub, map_add, map_mul]
    convert add_mem (Ideal.mul_mem_right (Ω.root o + Ω.nbrSum o) _ ih)
      (Ideal.mul_mem_left _ (C b * Ω.nbrSum o ^ j) (Ω.root_sq_add_mem h)) using 1
    ring

/-- The two parts of a power of the variable of the partner, modulo the edge. -/
theorem parts_X_pow_mem (h : Ω.IsEdge s o) (j : ℕ) :
    Ω.evenPart o (X o ^ (j + 1)) - C (((2 : k)⁻¹) ^ (j + 1) *
        (pairSeq (Ω.edgeConst s o) (j + 1)).1) * Ω.nbrSum o ^ (j + 1) ∈ Ω.edgeIdeal s o ∧
      Ω.oddPart o (X o ^ (j + 1)) - C (((2 : k)⁻¹) ^ (j + 1) *
        (pairSeq (Ω.edgeConst s o) (j + 1)).2) * Ω.nbrSum o ^ j ∈ Ω.edgeIdeal s o := by
  set a := C (((2 : k)⁻¹) ^ (j + 1) * (pairSeq (Ω.edgeConst s o) (j + 1)).1) *
    Ω.nbrSum o ^ (j + 1)
  set b := C (((2 : k)⁻¹) ^ (j + 1) * (pairSeq (Ω.edgeConst s o) (j + 1)).2) * Ω.nbrSum o ^ j
  have hmem : X o ^ (j + 1) - (a + Ω.root o * b) ∈ Ω.edgeIdeal s o := by
    have hX : (X o : MvPolynomial S k) = C (2 : k)⁻¹ * (Ω.root o + Ω.nbrSum o) := by
      linear_combination -(C (2 : k)⁻¹) * Ω.root_eq o - X o * two_inv_mul (k := k) (S := S)
    convert Ideal.mul_mem_left _ (C (2 : k)⁻¹ ^ (j + 1)) (Ω.root_pow_sub_mem h j) using 1
    rw [hX, mul_pow]
    simp only [a, b, map_mul, map_pow]
    ring
  obtain ⟨h1, h2⟩ := Ω.parts_mem_edgeIdeal h.ne hmem
  obtain ⟨e1, e2⟩ := Ω.parts_eq (t := o) (r := X o ^ (j + 1) - (a + Ω.root o * b))
    (a := Ω.evenPart o (X o ^ (j + 1)) - a) (b := Ω.oddPart o (X o ^ (j + 1)) - b)
    (by linear_combination Ω.evenPart_add_root_mul_oddPart o (X o ^ (j + 1)))
    (by simp only [a, map_sub, map_mul, map_pow, evenPart_invariant, refl_C, refl_nbrSum])
    (by simp only [b, map_sub, map_mul, map_pow, oddPart_invariant, refl_C, refl_nbrSum])
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

/-! ### The point of the isotropic line -/

/-- The value at a point of the isotropic line of the edge: the neighbour sum of `o` goes to the
variable and the root at `o` to `η` times it. -/
noncomputable def lineEval (s o : S) :
    MvPolynomial S k →ₐ[k] Polynomial (QuadraticAlgebra k (-Ω.edgeConst s o) 0) :=
  aeval fun a => Polynomial.C (if a = s then ⟨-(Ω.entry s o)⁻¹, 0⟩
    else if a = o then ⟨(2 : k)⁻¹, (2 : k)⁻¹⟩ else 0) * Polynomial.X

omit [NeZero (2 : k)] [Fintype S] in
theorem lineEval_X_of_ne {a : S} (h1 : a ≠ s) (h2 : a ≠ o) : Ω.lineEval s o (X a) = 0 := by
  simp [lineEval, h1, h2]

omit [NeZero (2 : k)] [Fintype S] in
theorem lineEval_X_top :
    Ω.lineEval s o (X s) = Polynomial.C ⟨-(Ω.entry s o)⁻¹, 0⟩ * Polynomial.X := by
  simp [lineEval]

omit [NeZero (2 : k)] [Fintype S] in
theorem lineEval_X_partner (hne : s ≠ o) :
    Ω.lineEval s o (X o) = Polynomial.C ⟨(2 : k)⁻¹, (2 : k)⁻¹⟩ * Polynomial.X := by
  simp [lineEval, hne.symm]

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem algebraMap_lineEval (c : k) :
    algebraMap k (Polynomial (QuadraticAlgebra k (-Ω.edgeConst s o) 0)) c =
      Polynomial.C ⟨c, 0⟩ :=
  rfl

omit [NeZero (2 : k)] [Fintype S] in
theorem lineEval_C (c : k) : Ω.lineEval s o (C c) = Polynomial.C ⟨c, 0⟩ := by
  rw [lineEval, aeval_C, algebraMap_lineEval]

omit [Fintype S] in
theorem lineEval_quad (h : Ω.IsEdge s o) : Ω.lineEval s o (Ω.quad s o) = 0 := by
  have h0 := h.entry_ne; have h0' := h.entry_ne'; have h2 : (2 : k) ≠ 0 := two_ne_zero
  have := isotropic_eq (c := Ω.edgeConst s o) h0 h0' h2 (by rw [edgeConst, sub_add_cancel])
  rw [quad]
  simp only [map_add, map_mul, map_pow, lineEval_C, lineEval_X_top, Ω.lineEval_X_partner h.ne]
  have h3 := congrArg Polynomial.C this
  simp only [map_add, map_mul, map_pow, map_zero] at h3
  linear_combination Polynomial.X ^ 2 * h3

omit [NeZero (2 : k)] in
theorem lineEval_nbrSum (h : Ω.IsEdge s o) : Ω.lineEval s o (Ω.nbrSum o) = Polynomial.X := by
  rw [nbrSum, map_neg, map_sum, Finset.sum_eq_single s]
  · rw [map_mul, lineEval_C, lineEval_X_top, ← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
    convert one_mul (Polynomial.X (R := QuadraticAlgebra k (-Ω.edgeConst s o) 0)) using 2
    rw [← Polynomial.C_1]
    congr 1
    ext <;> simp [mul_inv_cancel₀ h.entry_ne] <;> rfl
  · intro a ha has
    rw [map_mul, Ω.lineEval_X_of_ne has (Finset.ne_of_mem_erase ha), mul_zero]
  · intro hs; simp [h.ne] at hs

theorem lineEval_root (h : Ω.IsEdge s o) :
    Ω.lineEval s o (Ω.root o) = Polynomial.C ⟨0, 1⟩ * Polynomial.X := by
  rw [Ω.root_eq, map_sub, Ω.lineEval_nbrSum h, map_mul, map_ofNat, Ω.lineEval_X_partner h.ne]
  rw [← map_ofNat Polynomial.C 2, ← mul_assoc, ← map_mul]
  nth_rewrite 2 [← one_mul Polynomial.X]
  rw [← Polynomial.C_1, ← sub_mul, ← map_sub]
  congr 2
  ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one] <;>
    simp [show (OfNat.ofNat 2 : k) = (2 : k) from rfl, mul_inv_cancel₀ (two_ne_zero (α := k))]

omit [NeZero (2 : k)] [Fintype S] in
theorem coeff_lineEval (hne : s ≠ o) (f : MvPolynomial S k) :
    (Ω.lineEval s o f).coeff 0 = ⟨constCoeff k f, 0⟩ ∧
      (Ω.lineEval s o f).coeff 1 = ⟨-(Ω.entry s o)⁻¹ * linCoeff k s f +
        (2 : k)⁻¹ * linCoeff k o f, (2 : k)⁻¹ * linCoeff k o f⟩ := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [QuadraticAlgebra.ext_iff]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ext <;> simp <;> ring
  | mul_X p a hp =>
    have hX : Ω.lineEval s o (X a) = Polynomial.C (if a = s then ⟨-(Ω.entry s o)⁻¹, 0⟩
        else if a = o then ⟨(2 : k)⁻¹, (2 : k)⁻¹⟩ else 0) * Polynomial.X := by simp [lineEval]
    rw [map_mul, hX, ← mul_assoc, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, hp.1, constCoeff_mul, constCoeff_X, linCoeff_mul, linCoeff_mul,
      linCoeff_X, linCoeff_X, constCoeff_X]
    refine ⟨by ext <;> simp, ?_⟩
    by_cases h1 : a = s
    · subst h1
      ext <;> simp [hne]
      ring
    · by_cases h2 : a = o
      · subst h2; ext <;> simp [hne.symm] <;> ring
      · ext <;> simp [h1, h2]

omit [Fintype S] in
theorem lineEval_edgeIdeal (h : Ω.IsEdge s o) {f : MvPolynomial S k}
    (hf : f ∈ Ω.edgeIdeal s o) : Ω.lineEval s o f = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with rfl | ⟨a, ⟨h1, h2⟩, rfl⟩
    exacts [Ω.lineEval_quad h, Ω.lineEval_X_of_ne h1 h2]
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
  | smul r p _ hp => rw [smul_eq_mul, map_mul, hp, mul_zero]

omit [Fintype S] in
/-- The values of the members of a level ideal. -/
theorem coeff_lineEval_levelIdeal (h : Ω.IsEdge s o) {j : ℕ} {f : MvPolynomial S k}
    (hf : f ∈ Ω.levelIdeal s o j) :
    (∀ i < j, (Ω.lineEval s o f).coeff i = 0) ∧ ∃ l : k, (Ω.lineEval s o f).coeff j =
      ⟨l * (pairSeq (Ω.edgeConst s o) j).1, l * (pairSeq (Ω.edgeConst s o) j).2⟩ := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hq
  rw [map_add, Ω.lineEval_edgeIdeal h hp, zero_add, map_mul, map_pow, Ω.lineEval_X_partner h.ne,
    mul_pow, ← Polynomial.C_pow, ← mul_assoc]
  refine ⟨fun i hi => by rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)],
    constCoeff k r * (2 : k)⁻¹ ^ j, ?_⟩
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_mul_C,
    (Ω.coeff_lineEval h.ne r).1]
  have : (⟨(2 : k)⁻¹, (2 : k)⁻¹⟩ : QuadraticAlgebra k (-Ω.edgeConst s o) 0) =
      algebraMap k _ (2 : k)⁻¹ * ⟨1, 1⟩ := by
    ext <;> simp [QuadraticAlgebra.algebraMap_eq]
  rw [this, mul_pow, pow_eq_pairSeq, ← map_pow]
  ext <;> simp [QuadraticAlgebra.algebraMap_eq] <;> ring

/-! ### The level ideals -/

omit [Fintype S] in
theorem constCoeff_levelIdeal (h : Ω.IsEdge s o) {j : ℕ} (hj : 1 ≤ j) {f : MvPolynomial S k}
    (hf : f ∈ Ω.levelIdeal s o j) : constCoeff k f = 0 :=
  congrArg QuadraticAlgebra.re
    ((Ω.coeff_lineEval h.ne f).1.symm.trans ((Ω.coeff_lineEval_levelIdeal h hf).1 0 hj))

omit [NeZero (2 : k)] [Fintype S] in
theorem isHomogeneous_mem_levelIdeal (h : Ω.IsEdge s o) {j n : ℕ} (hn : j < n)
    {f : MvPolynomial S k} (hf : f.IsHomogeneous n) : f ∈ Ω.levelIdeal s o j := by
  classical
  -- modulo the edge, degree `p + 1` is spanned by `X o ^ (p + 1)` and `X o ^ p * X s`
  have key : ∀ p, ∀ f, f ∈ (homogeneousSubmodule S k 1) ^ (p + 1) →
      ∃ u v : k, f - (C u * X o ^ (p + 1) + C v * (X o ^ p * X s)) ∈ Ω.edgeIdeal s o := by
    intro p
    induction p with
    | zero =>
      intro f hf
      rw [pow_one, homogeneousSubmodule_one_eq_span_X] at hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨a, rfl⟩ := hg
        by_cases h1 : a = o
        · subst h1; exact ⟨1, 0, by simp⟩
        by_cases h2 : a = s
        · subst h2; exact ⟨0, 1, by simp⟩
        exact ⟨0, 0, by simpa using Ω.X_mem_edgeIdeal h2 h1⟩
      | zero => exact ⟨0, 0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨u, v, ha⟩ := ha
        obtain ⟨u', v', hb⟩ := hb
        exact ⟨u + u', v + v', by convert add_mem ha hb using 1; simp only [map_add]; ring⟩
      | smul c a _ ha =>
        obtain ⟨u, v, ha⟩ := ha
        exact ⟨c * u, c * v, by
          convert Ideal.mul_mem_left _ (C c) ha using 1
          simp only [map_mul, smul_eq_C_mul]; ring⟩
    | succ p ih =>
      intro f hf
      rw [pow_succ] at hf
      induction hf using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        obtain ⟨u, v, hu⟩ := ih a ha
        rw [homogeneousSubmodule_one_eq_span_X] at hb
        induction hb using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨x, rfl⟩ := hg
          by_cases h1 : x = o
          · subst h1
            exact ⟨u, v, by convert Ideal.mul_mem_right (X x) _ hu using 1; ring⟩
          by_cases h2 : x = s
          · subst h2
            -- eliminate `X s ^ 2` by the quadratic form
            refine ⟨-(v * Ω.entry o x / Ω.entry x o), u - v * Ω.entry o x, ?_⟩
            convert add_mem (Ideal.mul_mem_right (X x) _ hu) (Ideal.mul_mem_left _
              (C (v / Ω.entry x o) * X o ^ p) (Ω.quad_mem_edgeIdeal (s := x) (o := o))) using 1
            have e1 : (C (v / Ω.entry x o) : MvPolynomial S k) * C (Ω.entry x o) = C v := by
              rw [← map_mul, div_mul_cancel₀ _ h.entry_ne]
            have e2 : (C (v * Ω.entry o x / Ω.entry x o) : MvPolynomial S k) =
                C (v / Ω.entry x o) * C (Ω.entry o x) := by
              rw [← map_mul, div_mul_eq_mul_div]
            rw [quad, map_sub, map_neg, e2, map_mul, map_mul]
            linear_combination -(X o ^ p * X x ^ 2 + C (Ω.entry o x) * (X o ^ (p + 1) * X x)) * e1
          refine ⟨0, 0, ?_⟩
          simpa using Ideal.mul_mem_left _ a (Ω.X_mem_edgeIdeal h2 h1)
        | zero => exact ⟨0, 0, by simp⟩
        | add a' b' _ _ ha' hb' =>
          obtain ⟨u₁, v₁, ha'⟩ := ha'
          obtain ⟨u₂, v₂, hb'⟩ := hb'
          exact ⟨u₁ + u₂, v₁ + v₂, by
            convert add_mem ha' hb' using 1; simp only [map_add]; ring⟩
        | smul c a' _ ha' =>
          obtain ⟨u₁, v₁, ha'⟩ := ha'
          exact ⟨c * u₁, c * v₁, by
            convert Ideal.mul_mem_left _ (C c) ha' using 1
            simp only [map_mul, smul_eq_C_mul]; ring⟩
      | add a _ b _ ha hb =>
        obtain ⟨u, v, ha⟩ := ha
        obtain ⟨u', v', hb⟩ := hb
        exact ⟨u + u', v + v', by convert add_mem ha hb using 1; simp only [map_add]; ring⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, v, hu⟩ := key p f (by rw [homogeneousSubmodule_one_pow]; exact hf)
  have hp : ∀ i, j ≤ i → (X o : MvPolynomial S k) ^ i ∈ Ω.levelIdeal s o j := fun i hi => by
    rw [← Nat.sub_add_cancel hi, pow_add]
    exact Ideal.mul_mem_left _ _ (Ω.pow_mem_levelIdeal j)
  have := add_mem (Ω.edgeIdeal_le_levelIdeal j hu) (add_mem
    (Ideal.mul_mem_left _ (C u) (hp (p + 1) (by omega)))
    (Ideal.mul_mem_left _ (C v) (Ideal.mul_mem_right (X s) _ (hp p (by omega)))))
  rwa [sub_add_cancel] at this

omit [NeZero (2 : k)] [Fintype S] in
/-- Going down one level, the letters exchanged, enlarges the ideal. -/
theorem levelIdeal_le (h : Ω.IsEdge s o) (j : ℕ) :
    Ω.levelIdeal o s (j + 1) ≤ Ω.levelIdeal s o j := by
  refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  · rw [edgeIdeal_comm]; exact Ω.edgeIdeal_le_levelIdeal j
  · exact Ω.isHomogeneous_mem_levelIdeal h (n := j + 1) (by omega)
      (by simpa using (isHomogeneous_X k s).pow (j + 1))

omit [NeZero (2 : k)] [Fintype S] in
/-- A linear polynomial without coefficients at the two letters is in the edge ideal. -/
theorem mem_edgeIdeal_of_linCoeff (hne : s ≠ o) {f : MvPolynomial S k} (hf : f.IsHomogeneous 1)
    (hs : linCoeff k s f = 0) (ho : linCoeff k o f = 0) : f ∈ Ω.edgeIdeal s o := by
  classical
  suffices h : f - C (linCoeff k s f) * X s - C (linCoeff k o f) * X o ∈ Ω.edgeIdeal s o by
    simpa [hs, ho] using h
  have hf' : f ∈ Submodule.span k (Set.range (X : S → MvPolynomial S k)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]; exact hf
  clear hf hs ho
  induction hf' using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, rfl⟩ := hg
    rw [linCoeff_X, linCoeff_X]
    by_cases h1 : a = s
    · subst h1; simp [hne]
    · by_cases h2 : a = o
      · subst h2; simp [hne.symm]
      · simpa [h1, h2] using Ω.X_mem_edgeIdeal h1 h2
  | zero => simp
  | add p q _ _ hp hq => convert add_mem hp hq using 1; simp only [map_add]; ring
  | smul c p _ hp =>
    convert Ideal.mul_mem_left _ (C c) hp using 1
    simp only [smul_eq_C_mul, linCoeff_mul, linCoeff_C, constCoeff_C, zero_mul, add_zero, map_mul]
    ring

/-- The top degree of a level. -/
theorem hasTop_levelIdeal (h : Ω.IsEdge s o) {j : ℕ} (hj : 1 ≤ j)
    (hb : (pairSeq (Ω.edgeConst s o) j).2 ≠ 0) : HasTop (Ω.levelIdeal s o j) j := by
  set c := Ω.edgeConst s o with hc
  have hNX : ∀ i, Ω.lineEval s o (Ω.nbrSum o ^ i) = Polynomial.X ^ i := fun i => by
    rw [map_pow, Ω.lineEval_nbrSum h]
  refine ⟨hj, fun {n f} hn hf => Ω.isHomogeneous_mem_levelIdeal h hn hf,
    ⟨Ω.nbrSum o ^ j, by simpa using (Ω.isHomogeneous_nbrSum o).pow j, fun hmem => ?_⟩,
    fun {f} hf hg => ?_⟩
  · obtain ⟨-, l, hl⟩ := Ω.coeff_lineEval_levelIdeal h hmem
    rw [hNX, Polynomial.coeff_X_pow, if_pos rfl, QuadraticAlgebra.ext_iff] at hl
    have h1 : (1 : k) = l * (pairSeq c j).1 := hl.1
    have h2 : (0 : k) = l * (pairSeq c j).2 := hl.2
    rw [(mul_eq_zero.1 h2.symm).resolve_right hb, zero_mul] at h1
    exact one_ne_zero h1
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  rcases p with _ | p
  · have := hg 1 (isHomogeneous_one _ _)
    rwa [mul_one] at this
  obtain ⟨-, l, hl⟩ := Ω.coeff_lineEval_levelIdeal h (hg _
    (by simpa using (Ω.isHomogeneous_nbrSum o).pow (p + 1)))
  obtain ⟨-, l', hl'⟩ := Ω.coeff_lineEval_levelIdeal h (hg (Ω.root o * Ω.nbrSum o ^ p)
    (by
      have := (Ω.isHomogeneous_root o).mul ((Ω.isHomogeneous_nbrSum o).pow p)
      rw [show 1 + 1 * p = p + 1 + 1 - 1 by omega] at this
      exact this))
  rw [map_mul, hNX, Polynomial.coeff_mul_X_pow', if_pos (by omega),
    show p + 1 + 1 - (p + 1) = 1 by omega] at hl
  rw [map_mul, map_mul, hNX, Ω.lineEval_root h, show Ω.lineEval s o f * (Polynomial.C ⟨0, 1⟩ *
      Polynomial.X * Polynomial.X ^ p) = Ω.lineEval s o f * Polynomial.C ⟨0, 1⟩ *
        Polynomial.X ^ (p + 1) by ring, Polynomial.coeff_mul_X_pow', if_pos (by omega),
    show p + 1 + 1 - (p + 1) = 1 by omega, Polynomial.coeff_mul_C, hl, QuadraticAlgebra.ext_iff]
    at hl'
  have hl0 : l = 0 := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ← hc] at hl'
    have hN := pairSeq_norm c (p + 1 + 1)
    have h0 : (l * (pairSeq c (p + 1 + 1)).1) * (pairSeq c (p + 1 + 1)).1 +
        c * (l * (pairSeq c (p + 1 + 1)).2) * (pairSeq c (p + 1 + 1)).2 = 0 := by
      linear_combination (pairSeq c (p + 1 + 1)).1 * hl'.2 - (pairSeq c (p + 1 + 1)).2 * hl'.1
    refine (mul_eq_zero.1 (show l * (1 + c) ^ (p + 1 + 1) = 0 from ?_)).resolve_right
      (pow_ne_zero _ h.one_add_edgeConst_ne_zero)
    rw [← hN]
    linear_combination h0
  subst hl0
  rw [(Ω.coeff_lineEval h.ne f).2, QuadraticAlgebra.ext_iff] at hl
  have ho : linCoeff k o f = 0 :=
    (mul_eq_zero.1 (show (2 : k)⁻¹ * linCoeff k o f = 0 by simpa using hl.2)).resolve_left
      (inv_ne_zero two_ne_zero)
  have hs : linCoeff k s f = 0 := by
    have := hl.1
    rw [ho] at this
    exact (mul_eq_zero.1 (show -(Ω.entry s o)⁻¹ * linCoeff k s f = 0 by simpa using this)
      ).resolve_left (neg_ne_zero.2 (inv_ne_zero h.entry_ne))
  exact Ω.edgeIdeal_le_levelIdeal _ (Ω.mem_edgeIdeal_of_linCoeff h.ne hf hs ho)

end Weights

end CellAction
