/-
Formal codegrees of matrix representations of a fusion rule.
-/
import Canon.Lemmas.ModularData.FormalCodegree
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The formal codegree of a matrix representation of a fusion rule

Let `N` be a fusion rule, possibly not commutative, on a finite set of labels and `ρ` a
representation of it by square matrices whose commutant is the scalars. The number `f` with
`∑ x, ρ x * ρ (dual x) = n f`, `n` the size of the matrices, is the formal codegree of `ρ`. The
entries of `ρ` are orthogonal with weight `f`; and, for numerical data of a centre with a
multiplicity matrix `Fm` whose rows are central in the fusion ring, the scalars by which `ρ` acts
on the rows form a row `j` of the `S`-matrix with `f ^ 2 * dJ j ^ 2 = ∑ z, dJ z ^ 2`.

This is Ostrik's argument for the formal codegrees of a fusion category, in numerical language.

## Main results

* `FarTopology.Subfactor.sum_apply_mul_apply_dual`: orthogonality of the entries.
* `FarTopology.Subfactor.exists_sq_mul_sq_eq_sum_sq`: the row of the centre of a representation.
-/

namespace FarTopology.Subfactor

open Finset Matrix

section Rule

variable {I : Type*} [Fintype I] {N : I → I → I → ℕ} {dual : I → I}

omit [Fintype I] in
/-- Frobenius reciprocity on both sides gives the rotation of the structure constants used in the
orthogonality relations. -/
theorem fusion_rotate
    (hright : ∀ x y z, N x y z = N z (dual y) x) (hleft : ∀ x y z, N x y z = N (dual x) z y)
    (x y z : I) : N x y z = N (dual z) x (dual y) := by
  rw [hright x y z, hleft z (dual y) x]

variable {k : Type*} [Field k] {m : Type*} [Fintype m] [DecidableEq m]
  {ρ : I → Matrix m m k}

omit [DecidableEq m] in
/-- The twisted averages of a representation commute with it. -/
theorem commute_sum_mul_mul_dual (hdual : Function.Involutive dual)
    (hright : ∀ x y z, N x y z = N z (dual y) x) (hleft : ∀ x y z, N x y z = N (dual x) z y)
    (hρ : ∀ x y, ρ x * ρ y = ∑ z, (N x y z : k) • ρ z) (A : Matrix m m k) (a : I) :
    ρ a * ∑ x, ρ x * A * ρ (dual x) = (∑ x, ρ x * A * ρ (dual x)) * ρ a := by
  calc ρ a * ∑ x, ρ x * A * ρ (dual x)
      = ∑ x, ∑ y, (N a x y : k) • (ρ y * A * ρ (dual x)) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, ← mul_assoc, hρ, sum_mul, sum_mul]
        exact sum_congr rfl fun y _ => by rw [smul_mul, smul_mul]
    _ = ∑ y, ∑ w, (N (dual y) a w : k) • (ρ y * A * ρ w) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        conv_rhs => rw [← Equiv.sum_comp hdual.toPerm]
        exact sum_congr rfl fun x _ => by
          rw [Function.Involutive.coe_toPerm, fusion_rotate hright hleft a x y]
    _ = (∑ x, ρ x * A * ρ (dual x)) * ρ a := by
        rw [sum_mul]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_assoc, hρ, mul_sum]
        exact sum_congr rfl fun w _ => (Matrix.mul_smul _ _ _).symm

variable [CharZero k] [Nonempty m]

/-- **Orthogonality of matrix coefficients.** If only scalars commute with a representation `ρ`
and `∑ x, ρ x * ρ (dual x) = n f`, then `∑ x, (ρ x) i j * (ρ (dual x)) l p` is `f` when `i = p`
and `j = l`, and zero otherwise. -/
theorem sum_apply_mul_apply_dual (hdual : Function.Involutive dual)
    (hright : ∀ x y z, N x y z = N z (dual y) x) (hleft : ∀ x y z, N x y z = N (dual x) z y)
    (hρ : ∀ x y, ρ x * ρ y = ∑ z, (N x y z : k) • ρ z)
    (hirr : ∀ A : Matrix m m k, (∀ a, ρ a * A = A * ρ a) → ∃ c : k, A = c • 1)
    {f : k} (hf : ∑ x, ρ x * ρ (dual x) = ((Fintype.card m : k) * f) • 1) (i j l p : m) :
    ∑ x, ρ x i j * ρ (dual x) l p = if j = l ∧ i = p then f else 0 := by
  set E : Matrix m m k := Matrix.single j l 1
  obtain ⟨c, hc⟩ := hirr _ (commute_sum_mul_mul_dual hdual hright hleft hρ E)
  have hf' : ∑ x, ρ (dual x) * ρ x = ((Fintype.card m : k) * f) • 1 := by
    rw [← hf, ← Equiv.sum_comp hdual.toPerm]
    exact sum_congr rfl fun x _ => by rw [Function.Involutive.coe_toPerm, hdual x]
  have hn : (Fintype.card m : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcE : c = f * Matrix.trace E := by
    have h1 := congrArg Matrix.trace hc
    rw [Matrix.trace_sum, sum_congr rfl fun x _ => Matrix.trace_mul_cycle (ρ x) E (ρ (dual x)),
      ← Matrix.trace_sum, ← sum_mul, hf', smul_mul, one_mul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul] at h1
    rw [← mul_right_inj' hn, ← mul_assoc, h1, mul_comm]
  have h2 : (∑ x, ρ x * E * ρ (dual x)) i p = (c • (1 : Matrix m m k)) i p := by rw [hc]
  rw [hcE] at h2
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2
  calc ∑ x, ρ x i j * ρ (dual x) l p = ∑ x, (ρ x * E * ρ (dual x)) i p := by
        refine sum_congr rfl fun x _ => ?_
        simp [E, Matrix.mul_apply, Matrix.single, ite_and]
    _ = _ := by
        rw [h2]
        by_cases hj : j = l
        · subst hj
          simp [E]
        · simp [E, hj]

/-- The sum of the products of the character with the character at the dual label. -/
theorem sum_trace_mul_trace_dual (hdual : Function.Involutive dual)
    (hright : ∀ x y z, N x y z = N z (dual y) x) (hleft : ∀ x y z, N x y z = N (dual x) z y)
    (hρ : ∀ x y, ρ x * ρ y = ∑ z, (N x y z : k) • ρ z)
    (hirr : ∀ A : Matrix m m k, (∀ a, ρ a * A = A * ρ a) → ∃ c : k, A = c • 1)
    {f : k} (hf : ∑ x, ρ x * ρ (dual x) = ((Fintype.card m : k) * f) • 1) :
    ∑ x, Matrix.trace (ρ x) * Matrix.trace (ρ (dual x)) = (Fintype.card m : k) * f := by
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (γ := I)]
  simp [sum_apply_mul_apply_dual hdual hright hleft hρ hirr hf]

end Rule

section Centre

variable {I J k : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Field k] [CharZero k]
  {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I}
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {S : Matrix J J k} {dJ : J → k}
variable {Fm : J → I → ℕ} {ρ : I → Matrix m m k}

/-- **The row of a representation.** Let `ρ` be a representation with scalar commutant and
formal codegree `f` of the fusion rule `N`, let `M`, `S`, `dJ` be modular data and `Fm` the
multiplicities of a forgetful functor with central rows and the induction identity. Then there
is a class `j` with `f ^ 2 * dJ j ^ 2 = ∑ z, dJ z ^ 2`. -/
theorem exists_sq_mul_sq_eq_sum_sq (hdual : Function.Involutive dual)
    (hright : ∀ x y z, N x y z = N z (dual y) x) (hleft : ∀ x y z, N x y z = N (dual x) z y)
    (hρ : ∀ x y, ρ x * ρ y = ∑ z, (N x y z : k) • ρ z) (hρ1 : ρ one = 1)
    (hirr : ∀ A : Matrix m m k, (∀ a, ρ a * A = A * ρ a) → ∃ c : k, A = c • 1)
    {f : k} (hf : ∑ x, ρ x * ρ (dual x) = ((Fintype.card m : k) * f) • 1)
    (hdet : IsUnit S.det)
    (hdualJ : Function.Involutive dualJ)
    (hM1 : ∀ y, M y (dualJ y) oneJ = 1)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x oneJ = dJ x)
    (hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y)
    (hdJ : ∀ x, dJ x ≠ 0) (hdJdual : ∀ x, dJ (dualJ x) = dJ x) (hdJ1 : dJ oneJ = 1)
    (hFone : Fm oneJ one = 1) (hFone' : ∀ x, x ≠ one → Fm oneJ x = 0)
    (hFdual : ∀ z x, Fm (dualJ z) (dual x) = Fm z x)
    (hFmul : ∀ z z' x, ∑ w, M z z' w * Fm w x = ∑ x₁, ∑ x₂, Fm z x₁ * Fm z' x₂ * N x₁ x₂ x)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y)
    (hFcent : ∀ z y w, ∑ x, Fm z x * N x y w = ∑ x, Fm z x * N y x w) :
    ∃ j, f ^ 2 * dJ j ^ 2 = ∑ z, dJ z ^ 2 := by
  -- the representation is scalar on the rows
  let Φ : J → Matrix m m k := fun z => ∑ x, (Fm z x : k) • ρ x
  have hcomm : ∀ z a, ρ a * Φ z = Φ z * ρ a := by
    intro z a
    simp only [Φ, mul_sum, sum_mul, Matrix.mul_smul, smul_mul, hρ, smul_sum, smul_smul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_smul, ← sum_smul]
    exact congrArg (· • ρ w) (mod_cast (hFcent z a w).symm)
  choose ψ hψ using fun z => hirr (Φ z) (hcomm z)
  have hn : (Fintype.card m : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hΦ1 : Φ oneJ = 1 := by
    simp only [Φ]
    rw [sum_eq_single one (fun x _ hx => by rw [hFone' x hx, Nat.cast_zero, zero_smul])
      (fun h => absurd (mem_univ one) h), hFone, Nat.cast_one, one_smul, hρ1]
  have hscal : ∀ c c' : k, c • (1 : Matrix m m k) = c' • 1 → c = c' := fun c c' h => by
    obtain ⟨i⟩ := ‹Nonempty m›
    simpa using congrFun (congrFun h i) i
  -- so these scalars are multiplicative
  have hψmul : ∀ z z', ψ z * ψ z' = ∑ w, (M z z' w : k) * ψ w := by
    intro z z'
    refine hscal _ _ ?_
    have h1 : Φ z * Φ z' = ∑ w, (M z z' w : k) • Φ w := by
      simp only [Φ, sum_mul, mul_sum, Matrix.mul_smul, smul_mul, hρ, smul_sum, smul_smul]
      conv_rhs => rw [sum_comm]
      rw [sum_comm]
      conv_lhs => enter [2, x₁]; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_smul]
      simp_rw [← sum_smul]
      refine congrArg (· • ρ x) ?_
      have h2 := congrArg (Nat.cast : ℕ → k) (hFmul z z' x)
      push_cast at h2
      rw [h2]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hψ, hψ, smul_mul, one_mul, smul_smul] at h1
    rw [h1, sum_smul]
    exact sum_congr rfl fun w _ => by rw [hψ, smul_smul]
  have hψ0 : ψ ≠ 0 := fun h0 => by
    have h1 := hψ oneJ
    rw [hΦ1, h0, Pi.zero_apply] at h1
    exact one_ne_zero (hscal 1 0 (by rw [one_smul]; exact h1))
  obtain ⟨j, hj⟩ :=
    ModularData.exists_eq_S_div_of_mul_eq_sum hdet hdualJ hfrobJ hcommJ hS hdJ hψmul hψ0
  -- the codegree of the row, computed in two ways
  have horth := sum_apply_mul_apply_dual hdual hright hleft hρ hirr hf
  have htr := sum_trace_mul_trace_dual hdual hright hleft hρ hirr hf
  have hterm : ∀ t, ∑ x, Matrix.trace (ρ (dual t) * ρ x * ρ t * ρ (dual x)) =
      f * (Matrix.trace (ρ t) * Matrix.trace (ρ (dual t))) := by
    intro t
    obtain ⟨c, hc⟩ := hirr _ (commute_sum_mul_mul_dual hdual hright hleft hρ (ρ t))
    have hc' : c = f * Matrix.trace (ρ t) := by
      obtain ⟨i⟩ := ‹Nonempty m›
      have h1 := congrFun (congrFun hc i) i
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, sum_mul] at h1
      rw [← h1, sum_comm]
      simp_rw [sum_comm (γ := I), mul_comm (ρ _ i _) (ρ t _ _), mul_assoc, ← mul_sum, horth]
      simp [Matrix.trace, mul_sum, mul_comm]
    calc ∑ x, Matrix.trace (ρ (dual t) * ρ x * ρ t * ρ (dual x))
        = Matrix.trace (ρ (dual t) * ∑ x, ρ x * ρ t * ρ (dual x)) := by
          rw [mul_sum, Matrix.trace_sum]
          simp only [mul_assoc]
      _ = _ := by
          rw [hc, hc', Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]
          ring
  have hsum : (Fintype.card m : k) * ∑ z, ψ z * ψ (dualJ z) = (Fintype.card m : k) * f ^ 2 := by
    have hΦd : ∀ z, Φ (dualJ z) = ∑ x, (Fm z x : k) • ρ (dual x) := fun z => by
      simp only [Φ]
      rw [← Equiv.sum_comp hdual.toPerm]
      exact sum_congr rfl fun x _ => by rw [Function.Involutive.coe_toPerm, hFdual]
    calc (Fintype.card m : k) * ∑ z, ψ z * ψ (dualJ z)
        = ∑ z, Matrix.trace (Φ z * Φ (dualJ z)) := by
          rw [mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [hψ, hψ, smul_mul, one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one,
            smul_eq_mul, mul_comm]
      _ = ∑ y, ∑ x, ((∑ z, Fm z y * Fm z x : ℕ) : k) * Matrix.trace (ρ y * ρ (dual x)) := by
          simp only [hΦd, Φ, sum_mul, mul_sum, Matrix.trace_sum, Matrix.mul_smul, smul_mul,
            smul_smul, Matrix.trace_smul, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
          conv_lhs => enter [2, z]; rw [sum_comm]
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
      _ = ∑ x, ∑ y, ((∑ t, ∑ u, N (dual t) x u * N u t y : ℕ) : k) *
            Matrix.trace (ρ y * ρ (dual x)) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [← hFind, sum_congr rfl fun z _ => mul_comm (Fm z y) (Fm z x)]
      _ = ∑ t, ∑ x, Matrix.trace (ρ (dual t) * ρ x * ρ t * ρ (dual x)) := by
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          simp only [Nat.cast_sum, Nat.cast_mul, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [hρ]
          simp only [sum_mul, smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [hρ]
          simp only [sum_mul, smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_sum]
          exact sum_congr rfl fun y _ => mul_assoc _ _ _
      _ = (Fintype.card m : k) * f ^ 2 := by
          rw [sum_congr rfl fun t _ => hterm t, ← mul_sum, htr]
          ring
  have hrow := ModularData.sum_S_div_mul_S_dual_div hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone
    hSdual hdJ hdJdual hdJ1 j
  refine ⟨j, ?_⟩
  rw [← mul_left_cancel₀ hn hsum, ← eq_div_iff_mul_eq (pow_ne_zero 2 (hdJ j)), ← hrow]
  exact sum_congr rfl fun z _ => by rw [hj, hj]

end Centre

end FarTopology.Subfactor
