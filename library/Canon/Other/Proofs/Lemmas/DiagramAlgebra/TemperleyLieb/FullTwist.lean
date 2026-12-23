import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.BlockCrossing
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The full twist in an algebra with a shift

The full twist of a row, with the kink `-A ^ 3` of each strand, commutes with the elements built
from cups and caps, is the twist of the colour on an idempotent, and splits along two bundles as
their monodromy times the two full twists. As the idempotents of the colours below `n` factor the
identity of every row up to the ideal of the one on `n` strands, these values determine it.

## Main definitions

* `Canon.StrandShift.fullTwist`: the full twist of a row.

## Main results

* `Canon.StrandShift.fullTwist_add`: the splitting along two bundles.
* `Canon.StrandShift.IsTurn.fullTwist_mul`, `Canon.StrandShift.fullTwist_mul_projection`.
* `Canon.StrandShift.linearMap_apply_one_eq_zero`: factorisation of the identity.
* `Canon.StrandShift.aeval_apply_eq_fullTwist`: a polynomial in an operator that acts as a colour.
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  (A : Kˣ)

/-- The full twist of a row of strands, with a kink on each strand. -/
def fullTwist : ℕ → R
  | 0 => 1
  | n + 1 => (-(A : K) ^ 3) • (S.blockBack A 0 n 1 * S.blockOver A 0 n 1 * fullTwist n)

@[simp] theorem fullTwist_zero : S.fullTwist A 0 = 1 := rfl

theorem fullTwist_succ (n : ℕ) : S.fullTwist A (n + 1) =
    (-(A : K) ^ 3) • (S.blockBack A 0 n 1 * S.blockOver A 0 n 1 * S.fullTwist A n) := rfl

theorem isHom_fullTwist (n : ℕ) : S.IsHom n n (S.fullTwist A n) := by
  induction n with
  | zero => exact .one
  | succ n ih =>
    exact (((S.isHom_blockBack A (by omega)).mul (S.isHom_blockOver A (by omega))).mul
      (ih.stable 1)).smul _

/-- The monodromy of two bundles has a turned form. -/
theorem exists_isTurn_monodromy (m n : ℕ) :
    ∃ f', S.IsTurn (m + n) (m + n) (S.blockBack A 0 m n * S.blockOver A 0 m n) f' := by
  have h := S.isTurn_blockBack A n m
  rw [add_comm n m, ← S.blockOver_eq_blockBack] at h
  exact ⟨_, h.comp (S.isTurn_blockBack A m n)⟩

/-- The full twist has a turned form. -/
theorem exists_isTurn_fullTwist (n : ℕ) : ∃ f', S.IsTurn n n (S.fullTwist A n) f' := by
  induction n with
  | zero => exact ⟨1, .id 0⟩
  | succ n ih =>
    obtain ⟨g', hg⟩ := ih
    obtain ⟨f', hf⟩ := S.exists_isTurn_monodromy A n 1
    exact ⟨_, (hg.stable.comp hf).smul _⟩

variable {S A} (hδ : δ = -qInt (A ^ 2) 2)
include hδ

/-- The monodromy of a bundle with a block carries the elements of the bundle along. -/
theorem IsTurn.monodromy_mul {c d : ℕ} {f f' : R} (h : S.IsTurn c d f f') (m : ℕ) :
    S.blockBack A 0 d m * S.blockOver A 0 d m * f =
      f * (S.blockBack A 0 c m * S.blockOver A 0 c m) := by
  have h₁ := h.blockBack_mul_sh hδ 0 m 0 0
  have h₂ := h.blockOver_mul_sh hδ 0 m
  simp only [zero_add, add_zero, sh_zero] at h₁ h₂
  rw [S.blockOver_eq_blockBack A 0 d m, S.blockOver_eq_blockBack A 0 c m,
    ← S.blockOver_eq_blockBack A 0 m d, ← S.blockOver_eq_blockBack A 0 m c, mul_assoc, h₁,
    ← mul_assoc, h₂, mul_assoc]

variable (S)

/-- The monodromies of one more strand. -/
theorem monodromy_succ (j n : ℕ) :
    S.blockBack A 0 (j + n) 1 * S.blockOver A 0 (j + n) 1 *
        (S.blockBack A 0 j n * S.blockOver A 0 j n) =
      S.blockBack A 0 j (n + 1) * S.blockOver A 0 j (n + 1) *
        S.sh j (S.blockBack A 0 n 1 * S.blockOver A 0 n 1) := by
  have hk : ∀ k m, S.strandBack A k m = S.blockBack A k 1 m := fun k m => by
    rw [blockBack_succ, blockBack_zero_left, one_mul]
  obtain ⟨f', hf'⟩ := S.exists_isTurn_monodromy A j n
  rw [hf'.monodromy_mul hδ 1]
  obtain ⟨g', hg'⟩ := S.exists_isTurn_monodromy A j 1
  have hX := hg'.blockBack_mul_sh hδ 0 n 0 0
  simp only [zero_add, add_zero, sh_zero, map_mul, blockOver_eq_blockBack,
    blockBack_one_right, ← hk,
    S.sh_strandOver A (add_zero n), S.sh_strandBack A (add_zero n)] at hX
  simp only [map_mul, blockBack_one_right, blockOver_eq_blockBack, ← hk,
    S.sh_strandOver A (add_zero j), S.sh_strandBack A (add_zero j)]
  rw [strandOver_add, S.strandBack_add, zero_add, blockBack_add, zero_add, blockBack_one_right,
    show S.blockBack A 0 (n + 1) j = S.blockBack A n 1 j * S.blockBack A 0 n j by
      rw [blockBack_block_add, zero_add], ← hk]
  have hn : S.blockBack A 0 n (j + 1) = S.blockBack A 0 n j * S.strandOver A j n := by
    rw [blockBack_add, zero_add, blockBack_one_right]
  rw [hn] at hX
  simp only [mul_assoc] at hX ⊢
  refine congrArg (S.blockBack A 0 j n * ·) ?_
  simp only [← mul_assoc] at hX ⊢
  rw [hX]

/-- **Splitting.** The full twist of two bundles is their monodromy times their full twists. -/
theorem fullTwist_add (j n : ℕ) : S.fullTwist A (j + n) =
    S.blockBack A 0 j n * S.blockOver A 0 j n *
      (S.fullTwist A j * S.sh j (S.fullTwist A n)) := by
  induction n with
  | zero => simp [blockOver_eq_blockBack]
  | succ n ih =>
    rw [← add_assoc, fullTwist_succ, ih, fullTwist_succ, map_smul, mul_smul_comm, mul_smul_comm,
      map_mul (S.sh j) _ (S.fullTwist A n), ← mul_assoc, S.monodromy_succ hδ j n]
    refine congrArg _ ?_
    simp only [mul_assoc]
    refine congrArg _ (congrArg _ ?_)
    rw [← mul_assoc (S.sh j _), ← mul_assoc (S.fullTwist A j),
      (S.isHom_fullTwist A j).comm _ (j := 0) (i := j) (k := j) (add_zero j) (add_zero j)]

omit hδ in
/-- A full twist and the one with the opposite smoothings cancel. -/
theorem fullTwist_inv_mul (hδ : δ = -qInt (A ^ 2) 2) (n : ℕ) :
    S.fullTwist A⁻¹ n * S.fullTwist A n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hδ' : δ = -qInt (A⁻¹ ^ 2) 2 := by rwa [qInt_inv_sq_two]
    obtain ⟨g', hg⟩ := S.exists_isTurn_fullTwist A⁻¹ n
    rw [fullTwist_succ, fullTwist_succ, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h1 : (-((A⁻¹ : Kˣ) : K) ^ 3) * -(A : K) ^ 3 = 1 := by
      rw [neg_mul_neg, ← mul_pow, Units.inv_mul, one_pow]
    have h2 : S.blockBack A⁻¹ 0 n 1 * S.blockOver A⁻¹ 0 n 1 *
        (S.blockBack A 0 n 1 * S.blockOver A 0 n 1) = 1 := by
      have e := S.blockOver_mul_blockBack_inv hδ' 0 n 1
      rw [inv_inv] at e
      rw [mul_assoc, ← mul_assoc (S.blockOver A⁻¹ 0 n 1), e, one_mul,
        S.blockBack_inv_mul_blockOver hδ]
    rw [h1, one_smul, hg.monodromy_mul hδ' 1, mul_assoc,
      ← mul_assoc (S.blockBack A⁻¹ 0 n 1 * _), h2, one_mul, ih]

/-- The full twist of two strands fixes a cup. -/
theorem fullTwist_two_mul_cup : S.fullTwist A 2 * S.cup = S.cup := by
  have hc := S.crossing_mul_sh_cup hδ 0
  rw [sh_zero] at hc
  simp only [fullTwist_succ, fullTwist_zero, blockOver_eq_blockBack, blockBack_one_right,
    strandOver_zero, blockBack_zero_right, one_mul, mul_one, add_zero, smul_mul_assoc,
    mul_smul_comm, blockBack_succ, strandBack_succ, strandBack_zero, smul_smul]
  rw [mul_assoc, hc, mul_smul_comm, hc, smul_smul, smul_smul]
  convert one_smul K S.cup
  have he : (A : K) ^ 3 * ((A⁻¹ : Kˣ) : K) ^ 3 = 1 := by rw [← mul_pow, A.mul_inv, one_pow]
  linear_combination ((A : K) ^ 3 * ((A⁻¹ : Kˣ) : K) ^ 3 + 1) * he

/-- The full twist of two strands is absorbed by a cap. -/
theorem cap_mul_fullTwist_two : S.cap * S.fullTwist A 2 = S.cap := by
  have hc := congrArg MulOpposite.unop (S.op.crossing_mul_sh_cup hδ 0)
  simp only [op_crossing, sh_zero, MulOpposite.unop_smul, show S.op.cup = .op S.cap from rfl,
    MulOpposite.unop_mul, MulOpposite.unop_op] at hc
  simp only [fullTwist_succ, fullTwist_zero, blockOver_eq_blockBack, blockBack_one_right,
    strandOver_zero, blockBack_zero_right, one_mul, mul_one, add_zero, mul_smul_comm,
    blockBack_succ, strandBack_succ, strandBack_zero, smul_smul]
  rw [← mul_assoc, hc, smul_mul_assoc, hc, smul_smul, smul_smul]
  convert one_smul K S.cap
  have he : (A : K) ^ 3 * ((A⁻¹ : Kˣ) : K) ^ 3 = 1 := by rw [← mul_pow, A.mul_inv, one_pow]
  linear_combination ((A : K) ^ 3 * ((A⁻¹ : Kˣ) : K) ^ 3 + 1) * he

variable {S}

/-- **Naturality.** The full twist passes through the elements built from cups and caps. -/
theorem IsTurn.fullTwist_mul {c d : ℕ} {f f' : R} (h : S.IsTurn c d f f') :
    S.fullTwist A d * f = f * S.fullTwist A c := by
  induction h with
  | id c => rw [mul_one, one_mul]
  | @cup c k h =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    induction l with
    | zero =>
      have hm : S.blockBack A 0 k 2 * S.blockOver A 0 k 2 * S.sh k S.cup = S.sh k S.cup := by
        have hcup := IsTurn.cup (S := S) (Nat.zero_le 0)
        have h₁ := hcup.blockBack_mul_sh hδ 0 k 0 0
        have h₂ := hcup.blockOver_mul_sh hδ 0 k
        simp only [zero_add, add_zero, sh_zero, blockBack_zero_right, mul_one] at h₁ h₂
        rw [mul_assoc, h₂, blockOver_eq_blockBack, blockBack_zero_left, mul_one, h₁]
      rw [add_zero, S.fullTwist_add hδ k 2, mul_assoc, mul_assoc (S.fullTwist A k), ← map_mul,
        S.fullTwist_two_mul_cup hδ, (S.isHom_fullTwist A k).comm S.cup (j := 0) (i := k) (k := k)
          (add_zero k) (add_zero k),
        ← mul_assoc, hm]
    | succ l ih =>
      have hcup := IsTurn.cup (S := S) (show k ≤ k + l by omega)
      rw [show k + (l + 1) + 2 = k + l + 2 + 1 by omega, fullTwist_succ, smul_mul_assoc,
        mul_assoc, ih (by omega), ← mul_assoc, hcup.monodromy_mul hδ 1,
        show k + (l + 1) = k + l + 1 by omega, fullTwist_succ, mul_smul_comm]
      simp only [mul_assoc]
  | @cap c k h =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    induction l with
    | zero =>
      have hm : S.sh k S.cap * (S.blockBack A 0 k 2 * S.blockOver A 0 k 2) = S.sh k S.cap := by
        have hcap := IsTurn.cap (S := S) (Nat.zero_le 0)
        have h₁ := hcap.blockBack_mul_sh hδ 0 k 0 0
        have h₂ := hcap.blockOver_mul_sh hδ 0 k
        simp only [zero_add, add_zero, sh_zero, blockBack_zero_right, one_mul] at h₁ h₂
        rw [← mul_assoc, ← h₁, ← h₂, blockOver_eq_blockBack, blockBack_zero_left, one_mul]
      rw [add_zero, S.fullTwist_add hδ k 2, ← mul_assoc, hm, ← mul_assoc,
        ← (S.isHom_fullTwist A k).comm S.cap (j := 0) (i := k) (k := k)
            (add_zero k) (add_zero k), mul_assoc, ← map_mul,
        S.cap_mul_fullTwist_two hδ]
    | succ l ih =>
      have hcap := IsTurn.cap (S := S) (show k ≤ k + l by omega)
      rw [show k + (l + 1) + 2 = k + l + 2 + 1 by omega, show k + (l + 1) = k + l + 1 by omega,
        fullTwist_succ, fullTwist_succ, smul_mul_assoc, mul_smul_comm, mul_assoc, ih (by omega),
        ← mul_assoc, hcap.monodromy_mul hδ 1]
      simp only [mul_assoc]
  | comp _ _ hf hg => rw [← mul_assoc, hg, mul_assoc, hf, mul_assoc]
  | add _ _ hf hg => rw [mul_add, hf, hg, add_mul]
  | smul a _ hf => rw [mul_smul_comm, hf, smul_mul_assoc]

variable (S) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0)
include hq

/-- **The twist of a colour.** -/
theorem fullTwist_mul_projection {c : ℕ} (hc : c < r) :
    S.fullTwist A c * S.projection (A ^ 2) c =
      ((-1) ^ c * (A : K) ^ (c ^ 2 + 2 * c)) • S.projection (A ^ 2) c := by
  induction c with
  | zero => simp
  | succ c ih =>
    set P := S.projection (A ^ 2) (c + 1)
    have habs : ∀ (n m : ℕ), m + n ≤ c →
        S.strandOver A m n * P = ((A : K) ^ n) • P ∧
          S.strandBack A m n * P = ((A : K) ^ n) • P := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        intro m hm
        have hx := S.crossing_mul_of_cap A
          (S.sh_cap_mul_projection hδ hq hc (k := m + n) (by omega))
        constructor
        · rw [strandOver_succ, mul_assoc, (ihn m (by omega)).1, mul_smul_comm, hx, smul_smul,
            ← pow_succ]
        · rw [strandBack_succ, mul_assoc, hx, mul_smul_comm, (ihn m (by omega)).2, smul_smul,
            ← pow_succ']
    have hP : S.projection (A ^ 2) c * P = P := by
      have := congrArg MulOpposite.unop
        (S.op.sh_projection_mul_sh hδ hq hc (i := 0) (j := 0) (m := c) le_rfl (by omega))
      simpa [op_projection] using this
    rw [fullTwist_succ, ← hP, smul_mul_assoc, ← mul_assoc, mul_assoc _ (S.fullTwist A c),
      ih (by omega), mul_smul_comm, smul_mul_assoc, mul_assoc, hP, blockBack_one_right,
      blockOver_eq_blockBack, blockBack_succ, blockBack_zero_left, one_mul, mul_assoc,
      (habs c 0 (by omega)).2, mul_smul_comm, (habs c 0 (by omega)).1, smul_smul, smul_smul,
      smul_smul]
    congr 1
    rw [show (c + 1) ^ 2 + 2 * (c + 1) = c ^ 2 + 2 * c + (c + c + 3) by ring, pow_add, pow_add,
      pow_add, pow_succ]
    ring

/-- The monodromy of a coloured bundle with a second one, through their full twists. -/
theorem monodromy_mul_projection {j : ℕ} (hj : j < r) (n : ℕ) :
    S.blockBack A 0 j n * S.blockOver A 0 j n * S.projection (A ^ 2) j =
      ((-1) ^ j * ((A⁻¹ : Kˣ) : K) ^ (j ^ 2 + 2 * j)) •
        (S.fullTwist A (j + n) * S.sh j (S.fullTwist A⁻¹ n) * S.projection (A ^ 2) j) := by
  have hδ' : δ = -qInt (A⁻¹ ^ 2) 2 := by rwa [qInt_inv_sq_two]
  have h := S.fullTwist_inv_mul hδ' n
  rw [inv_inv] at h
  conv_rhs => rw [S.fullTwist_add hδ j n, mul_assoc _ (_ * _), mul_assoc (S.fullTwist A j),
    ← map_mul, h, map_one, mul_one, mul_assoc _ (S.fullTwist A j),
    S.fullTwist_mul_projection hδ hq hj, mul_smul_comm, smul_smul]
  convert (one_smul K _).symm
  rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, Units.inv_mul, one_pow, mul_one, neg_one_mul,
    neg_neg, one_pow]

/-- A linear map that vanishes on what factors through the idempotent of a colour below `n` and
on the ideal of the one on `n` strands vanishes on the identity of every row. -/
theorem linearMap_apply_one_eq_zero {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
    (hn : n < r) : ∀ (N : ℕ) (L : R →ₗ[K] V),
      (∀ c < n, ∀ g g' h h' : R, S.IsTurn c N g g' → S.IsTurn N c h h' →
        L (g * S.projection (A ^ 2) c * h) = 0) →
      (∀ x y : R, L (x * S.projection (A ^ 2) n * y) = 0) → L 1 = 0
  | 0, L, h₁, h₂ => by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simpa using h₂ 1 1
    · simpa using h₁ 0 h0 1 1 1 1 (.id 0) (.id 0)
  | N + 1, L, h₁, h₂ => by
    refine linearMap_apply_one_eq_zero hn N L (fun c hc g g' h h' hg hh => ?_) h₂
    set P := S.projection (A ^ 2) with hP
    have hc' : c < r := hc.trans hn
    have hrec : P (c + 1) = P c + (qInt (A ^ 2) c / qInt (A ^ 2) (c + 1 : ℕ)) •
        (P c * S.sh (c - 1) S.cup * (S.sh (c - 1) S.cap * P c)) := S.projection_succ' _ c
    have htop : L (g * P (c + 1) * h) = 0 := by
      rcases (show c + 1 < n ∨ c + 1 = n by omega) with hlt | heq
      · exact h₁ _ hlt _ _ _ _ hg.stable hh.stable
      · rw [heq]; exact h₂ g h
    rw [show g * P c * h = g * P (c + 1) * h - (qInt (A ^ 2) c / qInt (A ^ 2) (c + 1 : ℕ)) •
      (g * (P c * S.sh (c - 1) S.cup * (S.sh (c - 1) S.cap * P c)) * h) by
        rw [hrec, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_sub_cancel_right],
      map_sub, map_smul, htop, zero_sub, neg_eq_zero]
    rcases c with - | d
    · simp [qInt, qNat]
    refine smul_eq_zero_of_right _ ?_
    simp only [Nat.add_sub_cancel]
    have hsub : P (d + 1) * P d = P (d + 1) := by
      simpa using S.sh_projection_mul_sh hδ hq hc' (i := 0) (j := 0) (m := d) le_rfl (by omega)
    have hmid : P (d + 1) * S.sh d S.cup = P (d + 1) * S.sh d S.cup * P d := by
      conv_lhs => rw [← hsub]
      rw [mul_assoc, S.projection_comm (A ^ 2) S.cup le_rfl, ← mul_assoc]
    rw [show g * (P (d + 1) * S.sh d S.cup * (S.sh d S.cap * P (d + 1))) * h =
        g * (P (d + 1) * S.sh d S.cup) * P d * (S.sh d S.cap * P (d + 1) * h) by
      conv_lhs => rw [hmid]
      simp only [mul_assoc]]
    exact h₁ d (by omega) _ _ _ _ (((IsTurn.cup (S := S) (le_refl d)).comp
      (isTurn_projection hδ hq hc').stable).comp hg.stable)
      (hh.stable.comp ((isTurn_projection hδ hq hc').stable.comp (.cap (S := S) (le_refl d))))

/-- **An operator that acts as a colour.** If `T` has the eigenvalue `ev c` on the vectors of what
factors through the idempotent of each colour `c` below `n`, and the ideal of the one on `n`
strands has no vectors, then a polynomial that takes the twists as values at these eigenvalues
acts on the vector of the identity as the full twist. -/
theorem aeval_apply_eq_fullTwist {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} (hn : n < r)
    (N : ℕ) (W : R →ₗ[K] V) (T : Module.End K V) (ev : ℕ → K) (Q : Polynomial K)
    (hQ : ∀ c < n, Q.eval (ev c) = (-1) ^ c * (A : K) ^ (c ^ 2 + 2 * c))
    (hW : ∀ x y : R, W (x * S.projection (A ^ 2) n * y) = 0)
    (hT : ∀ c < n, ∀ g g' h h' : R, S.IsTurn c N g g' → S.IsTurn N c h h' →
      T (W (g * S.projection (A ^ 2) c * h)) = ev c • W (g * S.projection (A ^ 2) c * h)) :
    Polynomial.aeval T Q (W 1) = W (S.fullTwist A N) := by
  have key := S.linearMap_apply_one_eq_zero hδ hq hn N
    ((Polynomial.aeval T Q).comp W - W.comp (LinearMap.mulLeft K (S.fullTwist A N)))
    (fun c hc g g' h h' hg hh => ?_) fun x y => ?_
  · simpa [sub_eq_zero] using key
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      ← mul_assoc, ← mul_assoc, hg.fullTwist_mul hδ, mul_assoc g (S.fullTwist A c),
      S.fullTwist_mul_projection hδ hq (hc.trans hn), mul_smul_comm, smul_mul_assoc, map_smul,
      ← hQ c hc, sub_eq_zero]
    by_cases h0 : W (g * S.projection (A ^ 2) c * h) = 0
    · rw [h0, map_zero, smul_zero]
    · exact Module.End.aeval_apply_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (hT c hc g g' h h' hg hh), h0⟩
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      hW, ← mul_assoc, ← mul_assoc, hW, map_zero, sub_zero]

end Canon.StrandShift

end
