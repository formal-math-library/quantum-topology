/-
The state sum of the vector representations of types B, C and D on a braid word.
-/
import Canon.Lemmas.SharedLemmasB.VectorBraiding
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.QuantumInvariant.TensorPowerConj
import Canon.Lemmas.Hopf.FRT.VectorHalfTurn
import Canon.Lemmas.QuantumInvariant.BraidingUnit
import Canon.Lemmas.YangBaxter.OneTangle

/-!
# The state sum of a vector representation on a braid word

`QuantumInvariant.wordTrace` is the trace of a braid word in the braiding of a module of a quantum
group, followed by `K_{-2ρ}` on every factor. `YangBaxter.vectorFramedInvariant` is a state sum in a
matrix given by a formula. For the vector representation of type `B`, `C` or `D` they agree: a
monomial change of the basis carries the braiding and `K_{-2ρ}` to the matrices of the state sum.

## Main results

* `SharedLemmasB.wordTrace_reverse_eq_vectorFramedInvariant`: the two numbers of a braid word agree.
-/

open QuantumGroup FurtherTheory.ClassicalRMatrix
open ClassicalSeries (A)
open scoped Kronecker

universe u

namespace SharedLemmasB

variable {K : Type u} [Field K] {S : ClassicalSeries} {n : ℕ}

/-- Along a raising operator the exponent of `ρ` falls by the symmetrizer. -/
theorem rhoExponent_of_vectorE_ne_zero {t : Kˣ} (hS : S ≠ A) (hn : S.minParam ≤ n)
    {i : Fin (S.rank n)} {r a : Fin (S.dim n)} (h : S.vectorE n t i r a ≠ 0) :
    S.rhoExponent n a = S.rhoExponent n r + (S.cartanDatum n).d i := by
  have hN := ClassicalSeries.dim_eq hS n
  have := i.isLt
  have := r.isLt
  have := a.isLt
  have hp := vectorE_position hn h
  rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
  · simp only [reduceCtorEq, ClassicalSeries.orthogonal.injEq, Bool.false_eq_true, if_false,
      if_true, false_and, true_and, or_false, false_or, ne_eq, not_false_eq_true] at hN hp
    simp only [ClassicalSeries.rhoExponent, ClassicalSeries.cartanDatum,
      ClassicalSeries.symmetrizer]
    split_ifs <;> omega

/-- The pairing of the sum of the positive roots with a weight of the vector representation. -/
theorem sum_twoRho_mul_rootWeightPairing (hS : S ≠ A) (hn : S.minParam ≤ n)
    (hC : (S.cartanDatum n).IsFiniteType) (a : Fin (S.dim n)) :
    ∑ i, (S.cartanDatum n).twoRho i * S.rootWeightPairing n i a = -(2 * S.rhoExponent n a) := by
  set P : Fin (S.dim n) → ℤ := fun a =>
    ∑ i, (S.cartanDatum n).twoRho i * S.rootWeightPairing n i a with hP
  -- the sum of the two sides does not change along a raising operator
  have step : ∀ {i : Fin (S.rank n)} {r a : Fin (S.dim n)}, S.vectorE n (1 : ℚˣ) i r a ≠ 0 →
      P a + 2 * S.rhoExponent n a = P r + 2 * S.rhoExponent n r := by
    intro i r a h
    have hr := hC.form_twoRho_simpleRoot i
    have e : P r = P a + (S.cartanDatum n).form (S.cartanDatum n).twoRho
        ((S.cartanDatum n).simpleRoot i) := by
      simp only [hP, CartanDatum.form, CartanDatum.simpleRoot, form_eq hn, ← Finset.sum_add_distrib,
        ← mul_add, ClassicalSeries.rootWeightPairing]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      simp only [dotProduct, (vectorE_shift hn h).2, mul_add, Finset.sum_add_distrib]
    rw [e, hr, rhoExponent_of_vectorE_ne_zero hS hn h]
    ring
  have key : ∀ (m : ℕ) (a b : Fin (S.dim n)), (a : ℕ) + m + 1 = S.dim n → (b : ℕ) + 1 = S.dim n →
      P a + 2 * S.rhoExponent n a = P b + 2 * S.rhoExponent n b := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b ha hb
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [show a = b from Fin.ext (by omega)]
      obtain ⟨i, r, hr⟩ := exists_vectorE_ne_zero hn (1 : ℚˣ) (a := a) (by omega)
      have hlt := Fin.lt_def.1 (vectorE_shift hn hr).1
      have hrt := r.isLt
      rw [step hr]
      exact ih (m + a - r) (by omega) r b (by omega) hb
  have hrev : ∀ a : Fin (S.dim n), P a.rev = -P a := by
    intro a
    simp only [hP, ClassicalSeries.rootWeightPairing, ClassicalSeries.vectorWeight, hS, ne_eq,
      not_false_eq_true, true_and, Fin.rev_rev, dotProduct, ← Finset.sum_neg_distrib, ← mul_neg,
      neg_sub]
  have hl : 0 < S.dim n := a.pos
  have h₁ := key (S.dim n - 1 - a) a ⟨S.dim n - 1, by omega⟩ (by omega) (by simp; omega)
  have h₂ := key (S.dim n - 1 - a.rev) a.rev ⟨S.dim n - 1, by omega⟩ (by omega) (by simp; omega)
  rw [hrev, ClassicalSeries.rhoExponent_rev hS] at h₂
  change P a = _
  linarith

/-- The matrix of a braid word is the operator of the reversed word. -/
theorem wordMatrix_eq_wordOp {N m : ℕ} (c : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (w : List (Fin (m - 1) × Bool)) :
    YangBaxter.wordMatrix c c⁻¹ m w = QuantumInvariant.IsLinkValue.wordOp c w.reverse := by
  have happ : ∀ (w : List (Fin (m - 1) × Bool)) (l : Fin (m - 1) × Bool),
      QuantumInvariant.IsLinkValue.wordOp c (w ++ [l]) =
        QuantumInvariant.IsLinkValue.siteOp l.1 (if l.2 then c else c⁻¹) *
          QuantumInvariant.IsLinkValue.wordOp c w := by
    intro w l
    induction w with
    | nil => simp [QuantumInvariant.IsLinkValue.wordOp]
    | cons x w ih =>
      rw [List.cons_append, QuantumInvariant.IsLinkValue.wordOp, ih,
        QuantumInvariant.IsLinkValue.wordOp, mul_assoc]
  induction w with
  | nil => rw [YangBaxter.wordMatrix_nil]; rfl
  | cons x w ih =>
    rw [YangBaxter.wordMatrix_cons, ih, List.reverse_cons, happ]
    congr 1
    obtain ⟨i, b⟩ := x
    ext f g
    cases b <;> rfl

variable {s : Kˣ}
  {π : Uq K (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[K]
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) K}

/-- **The state sum of the vector representation on a braid word.** Outside type `A` the trace of
a braid word in the braiding of the quantum group is the closed state sum of the series. -/
theorem wordTrace_reverse_eq_vectorFramedInvariant
    (hπ : S.IsVectorRepresentation n (s ^ (S.cartanDatum n).index) π) (hS : S ≠ A)
    (hn : S.minParam ≤ n) (ht : ∀ m : ℕ, m ≠ 0 → (s ^ (S.cartanDatum n).index) ^ m ≠ 1)
    {w₀ : List (Fin (S.rank n))} (hw₀ : (S.cartanDatum n).IsLongestWord w₀) {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) :
    QuantumInvariant.wordTrace (S.cartanDatum n) s π w₀ w.reverse =
      YangBaxter.vectorFramedInvariant S.formParity (S.dim n)
        (((s ^ (S.cartanDatum n).index) ^ S.scale : Kˣ) : K) m w := by
  have hsc : S.scale ≠ 0 := by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.scale]
  obtain ⟨d, hd⟩ := ClassicalSeries.exists_isVector (n := n) (t := s ^ (S.cartanDatum n).index) hS
    (by rw [← pow_mul]; exact ht _ (mul_ne_zero hsc two_ne_zero))
  obtain ⟨g, hg⟩ : ∃ g, g = S.gauge n (s ^ (S.cartanDatum n).index) := ⟨_, rfl⟩
  have hg0 : ∀ a, g a ≠ 0 := hg ▸ S.gauge_ne_zero n _
  obtain ⟨q, hq⟩ : ∃ q : K, q = (((s ^ (S.cartanDatum n).index) ^ S.scale : Kˣ) : K) := ⟨_, rfl⟩
  let T : Matrix (Fin (S.dim n)) (Fin (S.dim n)) K :=
    Matrix.of fun x b => if x = b.rev then (g b)⁻¹ else 0
  let T' : Matrix (Fin (S.dim n)) (Fin (S.dim n)) K :=
    Matrix.of fun b x => if x = b.rev then g b else 0
  have hT : T' * T = 1 := by
    ext a b
    simp only [T, T', Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.one_apply, Fin.rev_inj]
    rcases eq_or_ne a b with rfl | h
    · simp [hg0]
    · simp [h]
  have hG : T * π (Uq.K K (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n))
      (-(S.cartanDatum n).twoRho)) =
      Matrix.diagonal (fun a => q ^ (-YangBaxter.vectorRho S.formParity (S.dim n) a)) * T := by
    rw [hπ.map_K]
    ext x a
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases eq_or_ne x a.rev with rfl | h
    · rw [mul_comm]
      congr 1
      have e₁ := sum_twoRho_mul_rootWeightPairing hS hn hw₀.isFiniteType a
      have e₂ := ClassicalSeries.scale_mul_vectorRho hS n a.rev
      rw [ClassicalSeries.rhoExponent_rev hS] at e₂
      rw [hq, ← Units.val_zpow_eq_zpow_val]
      generalize s ^ (S.cartanDatum n).index = t
      rw [← zpow_natCast t, ← zpow_mul]
      congr 2
      simp only [Finsupp.neg_apply, neg_mul, Finset.sum_neg_distrib, e₁]
      linarith
    · simp [T, h]
  have hc : (T ⊗ₖ T) * braiding (S.cartanDatum n) s π π w₀ =
      YangBaxter.vectorBraiding S.formParity (S.dim n) q * (T ⊗ₖ T) := by
    rw [braiding_eq_rMatrix hπ hn hS ht hw₀]
    ext ⟨x, y⟩ ⟨a, b⟩
    have hr : ∀ u v : Fin (S.dim n), u = v.rev ↔ v = u.rev := fun u v => by
      rw [eq_comm, Fin.rev_eq_iff]
    have h₁ := hd.X_rev x y a.rev b.rev
    rw [hd.X_eq, hd.X_eq, Fin.rev_rev, Fin.rev_rev, ← hq] at h₁
    have hl : ∀ M : Matrix (Fin (S.dim n) × Fin (S.dim n)) (Fin (S.dim n) × Fin (S.dim n)) K,
        ((T ⊗ₖ T) * M) (x, y) (a, b) =
          (g x.rev)⁻¹ * (g y.rev)⁻¹ * M (x.rev, y.rev) (a, b) := fun M => by
      have hT' : ∀ u v, T u v = if v = u.rev then (g v)⁻¹ else 0 := fun u v => by
        simp only [T, Matrix.of_apply, hr u v]
      simp [Matrix.mul_apply, Fintype.sum_prod_type, hT']
    have hr' : ∀ M : Matrix (Fin (S.dim n) × Fin (S.dim n)) (Fin (S.dim n) × Fin (S.dim n)) K,
        (M * (T ⊗ₖ T)) (x, y) (a, b) =
          M (x, y) (a.rev, b.rev) * ((g a)⁻¹ * (g b)⁻¹) := fun M => by
      simp [Matrix.mul_apply, Fintype.sum_prod_type, T]
    rw [hl, hr', ← h₁, Matrix.submatrix_apply, id, Prod.swap_prod_mk,
      ClassicalSeries.rMatrix_eq_gauge hS, ← hg, ← hq]
    have := hg0 x.rev
    have := hg0 y.rev
    have := hg0 a
    have := hg0 b
    field_simp
  have hu : IsUnit (braiding (S.cartanDatum n) s π π w₀).det := by
    rw [braiding_of_isLongestWord hw₀]
    exact isUnit_det_submatrix_rMatrix _ s π ht (iSup_weightVectors_eq_top hπ hn) w₀
  rw [QuantumInvariant.wordTrace, QuantumInvariant.trace_powOp_mul_wordOp_conj hT hG hc hu,
    ← wordMatrix_eq_wordOp, Matrix.trace_mul_comm, ← hq]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single f (fun f' _ hf => ?_) (by simp)]
  · rw [QuantumInvariant.powOp_apply]
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
    rw [QuantumInvariant.powOp_apply, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    exact Matrix.diagonal_apply_ne _ hj

end SharedLemmasB
