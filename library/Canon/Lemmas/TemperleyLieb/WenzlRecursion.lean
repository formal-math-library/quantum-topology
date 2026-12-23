import Mathlib.Algebra.Algebra.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.Bilinear

section

/-!
# Wenzl's recursion in a tower of algebras

A model-independent form of the inductive argument behind the Jones–Wenzl idempotents. The tower
is a sequence of `R`-algebras `A n` with unital maps `ι n : A n →ₐ[R] A (n + 1)` and one new
element `u n : A (n + 2)` at each step, subject to the three Temperley–Lieb relations that the
argument uses. The main results are `TemperleyLiebB.WenzlRecursion.idempotent_and_annihilated` and
`TemperleyLiebB.WenzlRecursion.sub_one_mem_span`.
-/

namespace TemperleyLiebB
namespace WenzlRecursion

variable {R : Type*} [CommRing R] {A : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, Algebra R (A n)]
variable (ι : ∀ n, A n →ₐ[R] A (n + 1)) (u : ∀ n, A (n + 2)) (δ : R) (Δ : ℕ → R)
variable (f : ∀ n, A n) (c : ℕ → R)

/-- The generators of the `n`-th algebra of the tower: none for `n ≤ 1`; those of the previous
algebra, transported, and the new element `u n` for `n + 2`. -/
def gens : ∀ n, Set (A n)
  | 0 => ∅
  | 1 => ∅
  | (n + 2) => (ι (n + 1)) '' (gens (n + 1)) ∪ {u n}

/-- There are no generators on no strands. -/
theorem gens_zero : gens ι u 0 = ∅ := rfl

/-- There are no generators on one strand. -/
theorem gens_one : gens ι u 1 = ∅ := rfl

/-- The generators on `n + 2` strands: those on `n + 1` strands, included, and `u n`. -/
theorem gens_add_two (n : ℕ) : gens ι u (n + 2) = (ι (n + 1)) '' (gens ι u (n + 1)) ∪ {u n} := rfl

/-- One step of the idempotent computation: in a ring, if `J` is idempotent, `J * K = J` and
`c • (U * J * U) = K * U`, then `J - c • (J * U * J)` is idempotent. -/
theorem step_idem {B : Type*} [Ring B] [Algebra R B] (J U K : B) (c : R)
    (hJ : J * J = J) (hJK : J * K = J) (hpt : c • (U * J * U) = K * U) :
    (J - c • (J * U * J)) * (J - c • (J * U * J)) = J - c • (J * U * J) := by
  have h1 : J * U * J * (J * U * J) = J * (U * J * U) * J := by
    calc J * U * J * (J * U * J) = J * U * (J * J) * U * J := by noncomm_ring
      _ = J * (U * J * U) * J := by rw [hJ]; noncomm_ring
  have h2 : c • (J * U * J * (J * U * J)) = J * U * J := by
    rw [h1, ← smul_mul_assoc, ← mul_smul_comm, hpt, ← mul_assoc, hJK]
  have h3 : J * (J * U * J) = J * U * J := by
    calc J * (J * U * J) = (J * J) * U * J := by noncomm_ring
      _ = J * U * J := by rw [hJ]
  have h4 : (J * U * J) * J = J * U * J := by
    calc (J * U * J) * J = J * U * (J * J) := by noncomm_ring
      _ = J * U * J := by rw [hJ]
  calc (J - c • (J * U * J)) * (J - c • (J * U * J))
      = J * J - c • (J * (J * U * J)) - c • ((J * U * J) * J)
          + c • (c • (J * U * J * (J * U * J))) := by
        simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    _ = J - c • (J * U * J) := by rw [hJ, h2, h3, h4]; abel

/-- The new generator is killed on the right: if `J * K = J` and `c • (U * J * U) = K * U`
then `(J - c • (J * U * J)) * U = 0`. -/
theorem step_mul_gen {B : Type*} [Ring B] [Algebra R B] (J U K : B) (c : R)
    (hJK : J * K = J) (hpt : c • (U * J * U) = K * U) :
    (J - c • (J * U * J)) * U = 0 := by
  have h : c • (J * U * J * U) = J * U := by
    calc c • (J * U * J * U) = J * (c • (U * J * U)) := by
          rw [mul_smul_comm]; congr 1; noncomm_ring
      _ = J * U := by rw [hpt, ← mul_assoc, hJK]
  rw [sub_mul, smul_mul_assoc, h, sub_self]

/-- The new generator is killed on the left: if `K * J = J`, `U * K = K * U` and
`c • (U * J * U) = K * U` then `U * (J - c • (J * U * J)) = 0`. -/
theorem step_gen_mul {B : Type*} [Ring B] [Algebra R B] (J U K : B) (c : R)
    (hKJ : K * J = J) (hUK : U * K = K * U) (hpt : c • (U * J * U) = K * U) :
    U * (J - c • (J * U * J)) = 0 := by
  have h : c • (U * (J * U * J)) = U * J := by
    calc c • (U * (J * U * J)) = (c • (U * J * U)) * J := by
          rw [smul_mul_assoc]; congr 1; noncomm_ring
      _ = U * J := by rw [hpt, ← hUK, mul_assoc, hKJ]
  rw [mul_sub, mul_smul_comm, h, sub_self]

/-- The partial-trace step: if `L` is idempotent and commutes with `V`, `V * V = δ • V` and
`V * W * V = V`, then `V * (L - c • (L * W * L)) * V = (δ - c) • (L * V)`. -/
theorem step_ptrace {B : Type*} [Ring B] [Algebra R B] (L V W : B) (δ c : R)
    (hL : L * L = L) (hVL : V * L = L * V) (hV : V * V = δ • V) (hVWV : V * W * V = V) :
    V * (L - c • (L * W * L)) * V = (δ - c) • (L * V) := by
  have h1 : V * L * V = δ • (L * V) := by
    rw [hVL, mul_assoc, hV, mul_smul_comm]
  have h2 : V * (L * W * L) * V = L * V := by
    calc V * (L * W * L) * V = (V * L) * W * (L * V) := by noncomm_ring
      _ = (L * V) * W * (V * L) := by rw [hVL]
      _ = L * (V * W * V) * L := by noncomm_ring
      _ = L * V := by rw [hVWV, mul_assoc, hVL, ← mul_assoc, hL]
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2, sub_smul]

/-- The induction behind Wenzl's recursion in a tower of algebras. -/
theorem main_aux
    (h_sq : ∀ n, u n * u n = δ • u n)
    (h_braid : ∀ n, u (n + 1) * ι (n + 2) (u n) * u (n + 1) = u (n + 1))
    (h_comm : ∀ n (x : A n), u n * ι (n + 1) (ι n x) = ι (n + 1) (ι n x) * u n)
    (hΔ0 : Δ 0 = 1) (hΔ1 : Δ 1 = δ) (hΔ : ∀ n, Δ (n + 2) = δ * Δ (n + 1) - Δ n)
    (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = ι (n + 1) (f (n + 1)) -
      c n • (ι (n + 1) (f (n + 1)) * u n * ι (n + 1) (f (n + 1))))
    (n : ℕ) :
    ((∀ j, j < n → IsUnit (Δ (j + 1)) ∧ c j * Δ (j + 1) = Δ j) →
      f (n + 1) * f (n + 1) = f (n + 1) ∧ f (n + 1) * ι n (f n) = f (n + 1) ∧
      ι n (f n) * f (n + 1) = f (n + 1) ∧
      ∀ x ∈ gens ι u (n + 1), f (n + 1) * x = 0 ∧ x * f (n + 1) = 0) ∧
    ((∀ j, j < n + 1 → IsUnit (Δ (j + 1)) ∧ c j * Δ (j + 1) = Δ j) →
      c n • (u n * ι (n + 1) (f (n + 1)) * u n) = ι (n + 1) (ι n (f n)) * u n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · simp [hf1, hf0, gens_one]
    · have h0 := (h 0 (by norm_num)).2
      simp only [zero_add, hΔ0, hΔ1] at h0
      simp only [hf1, hf0, map_one, mul_one, one_mul, h_sq, smul_smul, h0, one_smul]
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have stepA : (∀ j, j < n + 1 → IsUnit (Δ (j + 1)) ∧ c j * Δ (j + 1) = Δ j) →
        f (n + 1 + 1) * f (n + 1 + 1) = f (n + 1 + 1) ∧
        f (n + 1 + 1) * ι (n + 1) (f (n + 1)) = f (n + 1 + 1) ∧
        ι (n + 1) (f (n + 1)) * f (n + 1 + 1) = f (n + 1 + 1) ∧
        ∀ x ∈ gens ι u (n + 1 + 1), f (n + 1 + 1) * x = 0 ∧ x * f (n + 1 + 1) = 0 := by
      intro h
      obtain ⟨hid, habs, habs', hkill⟩ := ihA (fun j hj => h j (by omega))
      have hpt := ihB h
      have hJ : ι (n + 1) (f (n + 1)) * ι (n + 1) (f (n + 1)) = ι (n + 1) (f (n + 1)) := by
        rw [← map_mul, hid]
      have hJK : ι (n + 1) (f (n + 1)) * ι (n + 1) (ι n (f n)) = ι (n + 1) (f (n + 1)) := by
        rw [← map_mul, habs]
      have hKJ : ι (n + 1) (ι n (f n)) * ι (n + 1) (f (n + 1)) = ι (n + 1) (f (n + 1)) := by
        rw [← map_mul, habs']
      have hrec : f (n + 1 + 1) = ι (n + 1) (f (n + 1)) -
          c n • (ι (n + 1) (f (n + 1)) * u n * ι (n + 1) (f (n + 1))) := hf n
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrec]; exact step_idem _ _ _ _ hJ hJK hpt
      · rw [hrec, sub_mul, smul_mul_assoc, mul_assoc _ _ (ι (n + 1) (f (n + 1))), hJ]
      · rw [hrec, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, hJ]
      · intro x hx
        rw [gens_add_two] at hx
        rcases hx with ⟨y, hy, rfl⟩ | hx
        · obtain ⟨h1, h2⟩ := hkill y hy
          have e1 : ι (n + 1) (f (n + 1)) * ι (n + 1) y = 0 := by rw [← map_mul, h1, map_zero]
          have e2 : ι (n + 1) y * ι (n + 1) (f (n + 1)) = 0 := by rw [← map_mul, h2, map_zero]
          constructor
          · rw [hrec, sub_mul, smul_mul_assoc, mul_assoc _ _ (ι (n + 1) y), e1]; simp
          · rw [hrec, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, e2]; simp
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          constructor
          · rw [hrec]; exact step_mul_gen _ _ _ _ hJK hpt
          · rw [hrec]; exact step_gen_mul _ _ _ _ hKJ (h_comm n (f n)) hpt
    refine ⟨stepA, fun h => ?_⟩
    obtain ⟨hid, -, -, -⟩ := ihA (fun j hj => h j (by omega))
    have hL : ι (n + 2) (ι (n + 1) (f (n + 1))) * ι (n + 2) (ι (n + 1) (f (n + 1))) =
        ι (n + 2) (ι (n + 1) (f (n + 1))) := by
      rw [← map_mul, ← map_mul, hid]
    have hrec : ι (n + 1 + 1) (f (n + 1 + 1)) = ι (n + 2) (ι (n + 1) (f (n + 1))) -
        c n • (ι (n + 2) (ι (n + 1) (f (n + 1))) * ι (n + 2) (u n) *
          ι (n + 2) (ι (n + 1) (f (n + 1)))) := by
      rw [hf n, map_sub, map_smul, map_mul, map_mul]
    rw [hrec, step_ptrace _ _ _ δ (c n) hL (h_comm (n + 1) (f (n + 1))) (h_sq (n + 1))
      (h_braid n), smul_smul]
    obtain ⟨hu1, hc1⟩ := h n (by omega)
    obtain ⟨-, hc2⟩ := h (n + 1) (by omega)
    have key : c (n + 1) * (δ - c n) = 1 := by
      have e : c (n + 1) * (δ - c n) * Δ (n + 1) = Δ (n + 1) := by
        calc c (n + 1) * (δ - c n) * Δ (n + 1)
            = c (n + 1) * (δ * Δ (n + 1) - c n * Δ (n + 1)) := by ring
          _ = c (n + 1) * (δ * Δ (n + 1) - Δ n) := by rw [hc1]
          _ = c (n + 1) * Δ (n + 1 + 1) := by rw [hΔ n]
          _ = Δ (n + 1) := hc2
      obtain ⟨v, hv⟩ := hu1
      have := congrArg (fun t => t * (↑v⁻¹ : R)) e
      simp only [← hv, mul_assoc, Units.mul_inv, mul_one] at this
      exact this
    rw [key, one_smul]

/-- **Wenzl's recursion in a tower of algebras.** Let `A 0 → A 1 → A 2 → …` be a tower of
`R`-algebras with elements `u n : A (n + 2)` such that `u n * u n = δ • u n`,
`u (n + 1) * ι (u n) * u (n + 1) = u (n + 1)` and `u n` commutes with the image of `A n`.
Let `Δ 0 = 1`, `Δ 1 = δ`, `Δ (n + 2) = δ * Δ (n + 1) - Δ n`, and let `f` satisfy `f 0 = 1`,
`f 1 = 1`, `f (n + 2) = ι (f (n + 1)) - c n • (ι (f (n + 1)) * u n * ι (f (n + 1)))`.
If `Δ 1, …, Δ (m - 1)` are units and `c j * Δ (j + 1) = Δ j` for `j + 1 < m`, then `f m` is an
idempotent that every generator of `A m` annihilates on both sides. -/
theorem idempotent_and_annihilated
    (h_sq : ∀ n, u n * u n = δ • u n)
    (h_braid : ∀ n, u (n + 1) * ι (n + 2) (u n) * u (n + 1) = u (n + 1))
    (h_comm : ∀ n (x : A n), u n * ι (n + 1) (ι n x) = ι (n + 1) (ι n x) * u n)
    (hΔ0 : Δ 0 = 1) (hΔ1 : Δ 1 = δ) (hΔ : ∀ n, Δ (n + 2) = δ * Δ (n + 1) - Δ n)
    (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = ι (n + 1) (f (n + 1)) -
      c n • (ι (n + 1) (f (n + 1)) * u n * ι (n + 1) (f (n + 1))))
    (m : ℕ) (hc : ∀ j, j + 1 < m → IsUnit (Δ (j + 1)) ∧ c j * Δ (j + 1) = Δ j) :
    f m * f m = f m ∧ ∀ x ∈ gens ι u m, f m * x = 0 ∧ x * f m = 0 := by
  cases m with
  | zero => simp [hf0, gens_zero]
  | succ n =>
    obtain ⟨h1, -, -, h4⟩ := (main_aux ι u δ Δ f c h_sq h_braid h_comm hΔ0 hΔ1 hΔ hf0 hf1 hf n).1
      (fun j hj => hc j (by omega))
    exact ⟨h1, h4⟩

/-- The elements given by Wenzl's recursion differ from `1` by an element of the two-sided ideal
that the generators span. No invertibility is needed. -/
theorem sub_one_mem_span (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = ι (n + 1) (f (n + 1)) -
      c n • (ι (n + 1) (f (n + 1)) * u n * ι (n + 1) (f (n + 1))))
    (m : ℕ) : f m - 1 ∈ TwoSidedIdeal.span (gens ι u m) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [hf0, sub_self]; exact TwoSidedIdeal.zero_mem _
  | one => rw [hf1, sub_self]; exact TwoSidedIdeal.zero_mem _
  | more n _ ih =>
    have hle : TwoSidedIdeal.span (gens ι u (n + 1)) ≤
        (TwoSidedIdeal.span (gens ι u (n + 2))).comap (ι (n + 1)) := by
      rw [TwoSidedIdeal.span_le]
      intro y hy
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
      exact TwoSidedIdeal.subset_span (Or.inl ⟨y, hy, rfl⟩)
    have h1 : ι (n + 1) (f (n + 1)) - 1 ∈ TwoSidedIdeal.span (gens ι u (n + 2)) := by
      have := hle ih
      rwa [TwoSidedIdeal.mem_comap, map_sub, map_one] at this
    have h2 : u n ∈ TwoSidedIdeal.span (gens ι u (n + 2)) :=
      TwoSidedIdeal.subset_span (Or.inr rfl)
    have h3 : c n • (ι (n + 1) (f (n + 1)) * u n * ι (n + 1) (f (n + 1))) ∈
        TwoSidedIdeal.span (gens ι u (n + 2)) := by
      rw [← mul_smul_comm]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ h2)
    have : f (n + 2) - 1 = (ι (n + 1) (f (n + 1)) - 1) -
        c n • (ι (n + 1) (f (n + 1)) * u n * ι (n + 1) (f (n + 1))) := by
      rw [hf n]; abel
    rw [this]
    exact TwoSidedIdeal.sub_mem _ h1 h3

end WenzlRecursion
end TemperleyLiebB


end

section

/-!
# Absorbing elements of an algebra with a distinguished basis vector

Let `A` be an `R`-algebra with a basis `b` one of whose vectors, `b o`, is the unit, and write
`ε = b.coord o` for the coefficient of the unit. An element `P` with `ε P = 1` that is annihilated
on the right by every other basis vector absorbs right multiplication: `P * x = ε x • P`. If `A`
also has a linear anti-automorphism that permutes the basis and fixes the unit, then `P` is fixed
by it, absorbs left multiplication as well, is unique and is idempotent. This is the algebra
behind the uniqueness of Jones–Wenzl idempotents (internal clasps).
-/

namespace TemperleyLiebB
namespace Absorbing

open Module

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] (b : Basis ι R A) (o : ι)

/-- If `P` is annihilated on the right by every basis vector other than the unit `b o`, then
`P * x = ε x • P`, where `ε x` is the coefficient of the unit in `x`. -/
theorem mul_eq_coord_smul (h1 : b o = 1) (P : A) (hkill : ∀ i, i ≠ o → P * b i = 0) (x : A) :
    P * x = b.coord o x • P := by
  classical
  have h : LinearMap.mulLeft R P = (b.coord o).smulRight P := by
    refine b.ext fun i => ?_
    rw [LinearMap.mulLeft_apply, LinearMap.smulRight_apply, Basis.coord_apply, b.repr_self,
      Finsupp.single_apply]
    by_cases hi : i = o
    · rw [if_pos hi, one_smul, hi, h1, mul_one]
    · rw [if_neg hi, zero_smul, hkill i hi]
  exact congrArg (fun f => f x) h

/-- The left-handed form of `mul_eq_coord_smul`. -/
theorem mul_eq_coord_smul_left (h1 : b o = 1) (P : A) (hkill : ∀ i, i ≠ o → b i * P = 0) (x : A) :
    x * P = b.coord o x • P := by
  classical
  have h : LinearMap.mulRight R P = (b.coord o).smulRight P := by
    refine b.ext fun i => ?_
    rw [LinearMap.mulRight_apply, LinearMap.smulRight_apply, Basis.coord_apply, b.repr_self,
      Finsupp.single_apply]
    by_cases hi : i = o
    · rw [if_pos hi, one_smul, hi, h1, one_mul]
    · rw [if_neg hi, zero_smul, hkill i hi]
  exact congrArg (fun f => f x) h

/-- An element that absorbs on the right and one that absorbs on the left, both with unit
coefficient `1`, are equal. -/
theorem eq_of_right_of_left (h1 : b o = 1) (P Q : A) (hP : b.coord o P = 1)
    (hQ : b.coord o Q = 1) (hPkill : ∀ i, i ≠ o → P * b i = 0)
    (hQkill : ∀ i, i ≠ o → b i * Q = 0) : P = Q := by
  have e1 := mul_eq_coord_smul b o h1 P hPkill Q
  have e2 := mul_eq_coord_smul_left b o h1 Q hQkill P
  rw [hQ, one_smul] at e1
  rw [hP, one_smul] at e2
  exact e1.symm.trans e2

variable (φ : A →ₗ[R] A) (σ : ι → ι)

/-- An anti-multiplicative linear map that permutes the basis by an involution fixing the unit
preserves the coefficient of the unit. -/
theorem coord_anti (hφb : ∀ i, φ (b i) = b (σ i)) (hσo : σ o = o) (hσ : ∀ i, σ (σ i) = i)
    (x : A) : b.coord o (φ x) = b.coord o x := by
  classical
  have h : (b.coord o).comp φ = b.coord o := by
    refine b.ext fun i => ?_
    have hiff : (σ i = o) ↔ (i = o) := by
      constructor
      · intro h; rw [← hσ i, h, hσo]
      · intro h; rw [h, hσo]
    rw [LinearMap.comp_apply, hφb, Basis.coord_apply, Basis.coord_apply, b.repr_self,
      b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hi : i = o
    · rw [if_pos hi, if_pos (hiff.2 hi)]
    · rw [if_neg hi, if_neg (fun h => hi (hiff.1 h))]
  exact congrArg (fun f => f x) h

/-- The image under the anti-automorphism of a right-absorbing element is left-absorbing. -/
theorem anti_kill (hφmul : ∀ x y, φ (x * y) = φ y * φ x) (hφb : ∀ i, φ (b i) = b (σ i))
    (hσo : σ o = o) (hσ : ∀ i, σ (σ i) = i) (P : A) (hkill : ∀ i, i ≠ o → P * b i = 0)
    (i : ι) (hi : i ≠ o) : b i * φ P = 0 := by
  have hne : σ i ≠ o := fun h => hi (by rw [← hσ i, h, hσo])
  have : b i = φ (b (σ i)) := by rw [hφb, hσ]
  rw [this, ← hφmul, hkill _ hne, map_zero]

/-- A right-absorbing element with unit coefficient `1` is fixed by the anti-automorphism. -/
theorem anti_eq_self (h1 : b o = 1) (hφmul : ∀ x y, φ (x * y) = φ y * φ x)
    (hφb : ∀ i, φ (b i) = b (σ i)) (hσo : σ o = o) (hσ : ∀ i, σ (σ i) = i) (P : A)
    (hP : b.coord o P = 1) (hkill : ∀ i, i ≠ o → P * b i = 0) : φ P = P :=
  (eq_of_right_of_left b o h1 P (φ P) hP
    ((coord_anti b o φ σ hφb hσo hσ P).trans hP) hkill
    (anti_kill b o φ σ hφmul hφb hσo hσ P hkill)).symm

/-- A right-absorbing element with unit coefficient `1` is annihilated on the left by every basis
vector other than the unit. -/
theorem left_kill (h1 : b o = 1) (hφmul : ∀ x y, φ (x * y) = φ y * φ x)
    (hφb : ∀ i, φ (b i) = b (σ i)) (hσo : σ o = o) (hσ : ∀ i, σ (σ i) = i) (P : A)
    (hP : b.coord o P = 1) (hkill : ∀ i, i ≠ o → P * b i = 0) (i : ι) (hi : i ≠ o) :
    b i * P = 0 := by
  have h := anti_kill b o φ σ hφmul hφb hσo hσ P hkill i hi
  rwa [anti_eq_self b o φ σ h1 hφmul hφb hσo hσ P hP hkill] at h

/-- Two right-absorbing elements with unit coefficient `1` are equal. -/
theorem unique (h1 : b o = 1) (hφmul : ∀ x y, φ (x * y) = φ y * φ x)
    (hφb : ∀ i, φ (b i) = b (σ i)) (hσo : σ o = o) (hσ : ∀ i, σ (σ i) = i) (P Q : A)
    (hP : b.coord o P = 1) (hPkill : ∀ i, i ≠ o → P * b i = 0)
    (hQ : b.coord o Q = 1) (hQkill : ∀ i, i ≠ o → Q * b i = 0) : Q = P :=
  (eq_of_right_of_left b o h1 P Q hP hQ hPkill
    (left_kill b o φ σ h1 hφmul hφb hσo hσ Q hQ hQkill)).symm

/-- A right-absorbing element with unit coefficient `1` is idempotent. -/
theorem idempotent (h1 : b o = 1) (P : A) (hP : b.coord o P = 1)
    (hkill : ∀ i, i ≠ o → P * b i = 0) : P * P = P := by
  rw [mul_eq_coord_smul b o h1 P hkill P, hP, one_smul]

end Absorbing
end TemperleyLiebB


end
