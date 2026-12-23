import Canon.Lemmas.SmallIndexSubfactors.TwistedCorner.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The bimodules twisted by the powers of the endomorphism of a twisted corner

For a twisted corner with endomorphism `θ`, a nonzero vector `ξ` of an `N`-`N` bimodule has
degree `n ≥ 0` when `ξ a = θ^n a ξ` and `θ^n 1 ξ = ξ`, and degree `-n < 0` when `a ξ = ξ θ^n a`
and `ξ θ^n 1 = ξ`. Such a vector generates a simple bimodule, which is determined up to
isomorphism by the degree, has scalar endomorphisms, and contains vectors of no other degree.

## Main results

* `SmallIndexSubfactors.TwistedCorner.isSimpleModule_span`
* `SmallIndexSubfactors.TwistedCorner.degree_unique`
* `SmallIndexSubfactors.TwistedCorner.finrank_linearMap_eq`
-/

open scoped TensorProduct
open MulOpposite

namespace SmallIndexSubfactors

namespace TwistedCorner

universe u v w

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {X : Type v} [AddCommGroup X] [Module (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X]
  {Y : Type w} [AddCommGroup Y] [Module (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y]

/-- Left multiplication by an element of `N`. -/
noncomputable def lAct (a : N) (x : X) : X := (a ⊗ₜ[ℂ] op (1 : N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x

/-- Right multiplication by an element of `N`. -/
noncomputable def rAct (x : X) (a : N) : X := ((1 : N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x

theorem tmul_op_smul (a b : N) (x : X) :
    (a ⊗ₜ[ℂ] op b : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x = lAct a (rAct x b) := by
  rw [lAct, rAct, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← op_mul, mul_one]

@[simp] theorem lAct_one (x : X) : lAct (1 : N) x = x :=
  one_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) x

@[simp] theorem rAct_one (x : X) : rAct x (1 : N) = x :=
  one_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) x

theorem lAct_lAct (a b : N) (x : X) : lAct a (lAct b x) = lAct (a * b) x := by
  rw [lAct, lAct, lAct, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, one_mul]

theorem rAct_rAct (x : X) (a b : N) : rAct (rAct x a) b = rAct x (a * b) := by
  rw [rAct, rAct, rAct, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, one_mul]

theorem rAct_lAct (a b : N) (x : X) : rAct (lAct a x) b = lAct a (rAct x b) := by
  rw [← tmul_op_smul a b x, rAct, lAct, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← op_mul, one_mul]

theorem lAct_add (a b : N) (x : X) : lAct (a + b) x = lAct a x + lAct b x := by
  rw [lAct, lAct, lAct, ← add_smul, TensorProduct.add_tmul]

theorem rAct_add (x : X) (a b : N) : rAct x (a + b) = rAct x a + rAct x b := by
  rw [rAct, rAct, rAct, ← add_smul, op_add, TensorProduct.tmul_add]

@[simp] theorem lAct_zero_left (x : X) : lAct (0 : N) x = 0 := by
  rw [lAct, TensorProduct.zero_tmul]; exact zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) x

@[simp] theorem rAct_zero_right (x : X) : rAct x (0 : N) = 0 := by
  rw [rAct, op_zero, TensorProduct.tmul_zero]; exact zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) x

@[simp] theorem lAct_zero (a : N) : lAct a (0 : X) = 0 := smul_zero _

@[simp] theorem rAct_zero (a : N) : rAct (0 : X) a = 0 := smul_zero _

theorem map_lAct (f : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) (a : N) (x : X) :
    f (lAct a x) = lAct a (f x) :=
  map_smul f _ x

theorem map_rAct (f : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) (x : X) (a : N) :
    f (rAct x a) = rAct (f x) a :=
  map_smul f _ x

/-- Vectors of the two sides: a property of a vector that is kept by both actions and by sums is
kept by the action of the enveloping algebra. -/
theorem smul_mem_of_lAct_of_rAct {C : X → Prop} (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y)) (hl : ∀ a x, C x → C (lAct (N := N) a x))
    (hr : ∀ a x, C x → C (rAct (N := N) x a)) (z : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {x : X} (hx : C x) :
    C (z • x) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    have h : (0 : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x = 0 := zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) x
    rw [h]; exact h0
  | tmul a b =>
    obtain ⟨b, rfl⟩ := op_surjective b
    rw [tmul_op_smul]
    exact hl a _ (hr b x hx)
  | add z w hz hw => rw [add_smul]; exact hadd _ _ hz hw

/-- A map compatible with sums and with both actions is a map of bimodules. -/
noncomputable def ofActs (f : X →+ Y) (hl : ∀ a x, f (lAct (N := N) a x) = lAct a (f x))
    (hr : ∀ a x, f (rAct (N := N) x a) = rAct (f x) a) : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y where
  toFun := f
  map_add' := map_add f
  map_smul' z x := by
    induction z using TensorProduct.induction_on with
    | zero =>
      have hx : (0 : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x = 0 := zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) x
      have hy : (0 : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • f x = 0 := zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (f x)
      rw [hx, map_zero, RingHom.id_apply, hy]
    | tmul a b =>
      obtain ⟨b, rfl⟩ := op_surjective b
      rw [RingHom.id_apply, tmul_op_smul, tmul_op_smul, hl, hr]
    | add z w hz hw =>
      rw [RingHom.id_apply] at hz hw ⊢
      rw [add_smul, map_add, hz, hw, add_smul]

variable (D : TwistedCorner N)

theorem e_mul_e_mul (n : ℕ) (a : N) : D.e n * (D.e n * a) = D.e n * a := by
  rw [← mul_assoc, D.e_mul_e]

/-- A vector of degree `n` for `n ≥ 0`. -/
def IsPos (n : ℕ) (ξ : X) : Prop :=
  ξ ≠ 0 ∧ lAct (D.e n) ξ = ξ ∧ ∀ a, rAct ξ a = lAct (D.pow n a) ξ

/-- A vector of degree `-n` for `n ≥ 0`. -/
def IsNeg (n : ℕ) (ξ : X) : Prop :=
  ξ ≠ 0 ∧ rAct ξ (D.e n) = ξ ∧ ∀ a, lAct a ξ = rAct ξ (D.pow n a)

/-- A vector of degree `n`. -/
def HasDegree : ℤ → X → Prop
  | Int.ofNat n, ξ => D.IsPos n ξ
  | Int.negSucc n, ξ => D.IsNeg (n + 1) ξ

variable {D}

theorem hasDegree_natCast {n : ℕ} {ξ : X} : D.HasDegree n ξ ↔ D.IsPos n ξ := Iff.rfl

theorem isPos_zero_iff {ξ : X} : D.IsPos 0 ξ ↔ D.IsNeg 0 ξ := by
  simp only [IsPos, IsNeg, e_zero, pow_zero_apply, lAct_one, rAct_one]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => eq_comm

theorem hasDegree_neg_natCast {n : ℕ} {ξ : X} : D.HasDegree (-n : ℤ) ξ ↔ D.IsNeg n ξ := by
  cases n with
  | zero => exact isPos_zero_iff
  | succ n => exact Iff.rfl

theorem HasDegree.ne_zero {n : ℤ} {ξ : X} (h : D.HasDegree n ξ) : ξ ≠ 0 := by
  cases n <;> exact h.1

/-- The orbit map of a vector of degree `n`. -/
noncomputable def orbit : ℤ → X → N → X
  | Int.ofNat _, ξ, a => lAct a ξ
  | Int.negSucc _, ξ, a => rAct ξ a

/-- The action of `N` on the orbit parameter from the left. -/
noncomputable def actL (D : TwistedCorner N) : ℤ → N → N → N
  | Int.ofNat _, b, a => b * a
  | Int.negSucc n, b, a => D.pow (n + 1) b * a

/-- The action of `N` on the orbit parameter from the right. -/
noncomputable def actR (D : TwistedCorner N) : ℤ → N → N → N
  | Int.ofNat n, a, b => a * D.pow n b
  | Int.negSucc _, a, b => a * b

theorem orbit_add (n : ℤ) (ξ : X) (a b : N) : orbit n ξ (a + b) = orbit n ξ a + orbit n ξ b := by
  cases n
  · exact lAct_add a b ξ
  · exact rAct_add ξ a b

theorem orbit_one (n : ℤ) (ξ : X) : orbit n ξ (1 : N) = ξ := by
  cases n
  · exact lAct_one ξ
  · exact rAct_one ξ

theorem HasDegree.lAct_orbit {n : ℤ} {ξ : X} (h : D.HasDegree n ξ) (b a : N) :
    lAct b (orbit n ξ a) = orbit n ξ (D.actL n b a) := by
  cases n with
  | ofNat n => exact lAct_lAct b a ξ
  | negSucc n =>
    simp only [orbit, actL]
    rw [← rAct_lAct, h.2.2 b, rAct_rAct]

theorem HasDegree.rAct_orbit {n : ℤ} {ξ : X} (h : D.HasDegree n ξ) (a b : N) :
    rAct (orbit n ξ a) b = orbit n ξ (D.actR n a b) := by
  cases n with
  | ofNat n =>
    simp only [orbit, actR]
    rw [rAct_lAct, h.2.2 b, lAct_lAct]
  | negSucc n => exact rAct_rAct ξ a b

/-- The range projection on the side of the degree. -/
noncomputable def cut (D : TwistedCorner N) : ℤ → N → N
  | Int.ofNat n, a => a * D.e n
  | Int.negSucc n, a => D.e (n + 1) * a

/-- The orbit of a vector of degree `n` vanishes exactly on the elements cut to zero. -/
theorem HasDegree.orbit_eq_zero_iff {n : ℤ} {ξ : X} (h : D.HasDegree n ξ) (a : N) :
    orbit n ξ a = 0 ↔ D.cut n a = 0 := by
  have := D.simple
  cases n with
  | ofNat n =>
    simp only [orbit, cut]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · by_contra hne
      obtain ⟨k, x, y, hxy⟩ := exists_sum_mul_mul_eq_one hne
      have hz : ∀ i, lAct (D.e n * x i * (a * D.e n)) ξ = 0 := fun i => by
        rw [← mul_assoc, ← lAct_lAct, h.2.1, ← lAct_lAct, ha, lAct_zero]
      have hzero : ∀ i, D.e n * x i * (a * D.e n) = 0 := by
        intro i
        obtain ⟨c, hc⟩ := D.exists_pow_eq (n := n) (a := D.e n * x i * (a * D.e n)) (by
          simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul])
        have h0 : rAct ξ c = 0 := by rw [h.2.2 c, hc, hz i]
        by_contra hne'
        have hc0 : c ≠ 0 := fun hc0 => hne' (by rw [← hc, hc0, map_zero])
        obtain ⟨l, x', y', hxy'⟩ := exists_sum_mul_mul_eq_one hc0
        have h1 : ∀ j, rAct ξ (x' j * c) = 0 := fun j => by
          rw [← rAct_rAct, h.2.2 (x' j), rAct_lAct, h0, lAct_zero]
        apply h.1
        have h2 : ∀ s : Finset (Fin l), rAct ξ (∑ j ∈ s, x' j * c * y' j) = 0 := fun s => by
          induction s using Finset.induction_on with
          | empty => exact rAct_zero_right ξ
          | insert j s hj ih =>
            rw [Finset.sum_insert hj, rAct_add, ih, add_zero, ← rAct_rAct, h1 j, rAct_zero]
        rw [← rAct_one (N := N) ξ, ← hxy']
        exact h2 _
      apply D.e_ne_zero n
      rw [← mul_one (D.e n), ← hxy, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, ← mul_assoc, hzero i, zero_mul]
    · rw [← h.2.1, lAct_lAct, ha, lAct_zero_left]
  | negSucc n =>
    simp only [orbit, cut]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · by_contra hne
      obtain ⟨k, x, y, hxy⟩ := exists_sum_mul_mul_eq_one hne
      have hz : ∀ i, rAct ξ (D.e (n + 1) * a * y i * D.e (n + 1)) = 0 := fun i => by
        rw [← rAct_rAct, ← rAct_rAct, ← rAct_rAct, h.2.1, ha, rAct_zero, rAct_zero]
      have hzero : ∀ i, D.e (n + 1) * a * y i * D.e (n + 1) = 0 := by
        intro i
        obtain ⟨c, hc⟩ := D.exists_pow_eq (n := n + 1)
          (a := D.e (n + 1) * a * y i * D.e (n + 1)) (by
          simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul])
        have h0 : lAct c ξ = 0 := by rw [h.2.2 c, hc, hz i]
        by_contra hne'
        have hc0 : c ≠ 0 := fun hc0 => hne' (by rw [← hc, hc0, map_zero])
        obtain ⟨l, x', y', hxy'⟩ := exists_sum_mul_mul_eq_one hc0
        have h1 : ∀ j, lAct (c * y' j) ξ = 0 := fun j => by
          rw [← lAct_lAct, h.2.2 (y' j), ← rAct_lAct, h0, rAct_zero]
        apply h.1
        have h2 : ∀ s : Finset (Fin l), lAct (∑ j ∈ s, x' j * c * y' j) ξ = 0 := fun s => by
          induction s using Finset.induction_on with
          | empty => exact lAct_zero_left ξ
          | insert j s hj ih =>
            rw [Finset.sum_insert hj, lAct_add, ih, add_zero, mul_assoc, ← lAct_lAct, h1 j,
              lAct_zero]
        rw [← lAct_one (N := N) ξ, ← hxy']
        exact h2 _
      apply D.e_ne_zero (n + 1)
      rw [← one_mul (D.e (n + 1)), ← hxy, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_assoc (x i), mul_assoc (x i), hzero i, mul_zero]
    · rw [← h.2.1, rAct_rAct, ha, rAct_zero_right]

theorem HasDegree.orbit_eq_orbit {n : ℤ} {ξ : X} (h : D.HasDegree n ξ) {a b : N}
    (hab : orbit n ξ a = orbit n ξ b) : D.cut n a = D.cut n b := by
  have h1 : orbit n ξ (a - b) = 0 := by
    have := orbit_add n ξ (a - b) b
    rw [sub_add_cancel, hab] at this
    simpa using this
  have h2 := (h.orbit_eq_zero_iff _).1 h1
  cases n with
  | ofNat n => simpa [cut, sub_mul, sub_eq_zero] using h2
  | negSucc n => simpa [cut, mul_sub, sub_eq_zero] using h2

/-- The bimodule generated by a vector of degree `n` is its orbit. -/
theorem HasDegree.mem_span_iff {n : ℤ} {ξ : X} (h : D.HasDegree n ξ) {x : X} :
    x ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {ξ} ↔ ∃ a, orbit (N := N) n ξ a = x := by
  constructor
  · rw [Submodule.mem_span_singleton]
    rintro ⟨z, rfl⟩
    refine smul_mem_of_lAct_of_rAct (C := fun x => ∃ a : N, orbit n ξ a = x) ⟨0, ?_⟩ ?_ ?_ ?_ z
      ⟨1, orbit_one n ξ⟩
    · cases n
      · exact lAct_zero_left ξ
      · exact rAct_zero_right ξ
    · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, orbit_add n ξ a b⟩
    · rintro b x ⟨a, rfl⟩
      exact ⟨_, (h.lAct_orbit b a).symm⟩
    · rintro b x ⟨a, rfl⟩
      exact ⟨_, (h.rAct_orbit a b).symm⟩
  · rintro ⟨a, rfl⟩
    cases n
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ)
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ)

/-- **The bimodule generated by a vector of a degree is simple.** -/
theorem isSimpleModule_span {n : ℤ} {ξ : X} (h : D.HasDegree n ξ) :
    IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {ξ}) := by
  have := D.simple
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h0 => h.ne_zero (Submodule.span_singleton_eq_bot.1 h0), fun U hU => ?_⟩
  by_contra hU0
  obtain ⟨x, hx, hx0⟩ := U.exists_mem_ne_zero_of_ne_bot hU0
  obtain ⟨a, rfl⟩ := h.mem_span_iff.1 (hU.le hx)
  refine hU.not_ge ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  cases n with
  | ofNat n =>
    have ha : a * D.e n ≠ 0 := fun h0 => hx0 ((h.orbit_eq_zero_iff a).2 h0)
    obtain ⟨k, x, y, hxy⟩ := exists_sum_mul_mul_eq_one ha
    have hmem : ∀ i, lAct (D.e n * x i * (a * D.e n) * y i * D.e n) ξ ∈ U := by
      intro i
      obtain ⟨c, hc⟩ := D.exists_pow_eq (n := n) (a := D.e n * y i * D.e n) (by
        simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul])
      have hs := U.smul_mem ((D.e n * x i) ⊗ₜ[ℂ] op c) hx
      have hrw : D.e n * x i * (a * D.e n) * y i * D.e n = D.e n * x i * a * D.pow n c := by
        rw [hc]; simp only [mul_assoc]
      rwa [tmul_op_smul, h.rAct_orbit, h.lAct_orbit, orbit, actL, actR, ← mul_assoc, ← hrw] at hs
    rw [← h.2.1]
    have he : D.e n = ∑ i, D.e n * x i * (a * D.e n) * y i * D.e n := by
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun i _ => (by
        simp only [mul_assoc] : D.e n * x i * (a * D.e n) * y i =
          D.e n * (x i * (a * D.e n) * y i)), ← Finset.mul_sum, hxy, mul_one, D.e_mul_e]
    rw [he]
    have hs : ∀ s : Finset (Fin k),
        lAct (∑ i ∈ s, D.e n * x i * (a * D.e n) * y i * D.e n) ξ ∈ U := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, lAct_zero_left]; exact U.zero_mem
      | insert j s hj ih => rw [Finset.sum_insert hj, lAct_add]; exact U.add_mem (hmem j) ih
    exact hs _
  | negSucc n =>
    have ha : D.e (n + 1) * a ≠ 0 := fun h0 => hx0 ((h.orbit_eq_zero_iff a).2 h0)
    obtain ⟨k, x, y, hxy⟩ := exists_sum_mul_mul_eq_one ha
    have hmem : ∀ i, rAct ξ (D.e (n + 1) * x i * (D.e (n + 1) * a) * y i * D.e (n + 1)) ∈ U := by
      intro i
      obtain ⟨c, hc⟩ := D.exists_pow_eq (n := n + 1) (a := D.e (n + 1) * x i * D.e (n + 1)) (by
        simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul])
      have hs := U.smul_mem (c ⊗ₜ[ℂ] op (y i * D.e (n + 1))) hx
      have hrw : D.e (n + 1) * x i * (D.e (n + 1) * a) * y i * D.e (n + 1) =
          D.pow (n + 1) c * (a * (y i * D.e (n + 1))) := by
        rw [hc]; simp only [mul_assoc]
      rwa [tmul_op_smul, h.rAct_orbit, h.lAct_orbit, orbit, actL, actR, ← hrw] at hs
    rw [← h.2.1]
    have he : D.e (n + 1) =
        ∑ i, D.e (n + 1) * x i * (D.e (n + 1) * a) * y i * D.e (n + 1) := by
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun i _ => (by
        simp only [mul_assoc] : D.e (n + 1) * x i * (D.e (n + 1) * a) * y i =
          D.e (n + 1) * (x i * (D.e (n + 1) * a) * y i)), ← Finset.mul_sum, hxy, mul_one,
        D.e_mul_e]
    rw [he]
    have hs : ∀ s : Finset (Fin k), rAct ξ
        (∑ i ∈ s, D.e (n + 1) * x i * (D.e (n + 1) * a) * y i * D.e (n + 1)) ∈ U := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, rAct_zero_right]; exact U.zero_mem
      | insert j s hj ih => rw [Finset.sum_insert hj, rAct_add]; exact U.add_mem (hmem j) ih
    exact hs _

/-- In a simple bimodule a vector of a degree generates everything. -/
theorem HasDegree.exists_orbit_eq [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] {n : ℤ} {ξ : X}
    (h : D.HasDegree n ξ) (x : X) : ∃ a : N, orbit n ξ a = x := by
  refine h.mem_span_iff.1 ?_
  rw [(eq_bot_or_eq_top _).resolve_left fun h0 => h.ne_zero (Submodule.span_singleton_eq_bot.1 h0)]
  exact Submodule.mem_top

/-- An injective map keeps degrees. -/
theorem HasDegree.map {n : ℤ} {ξ : X} (h : D.HasDegree n ξ)
    {f : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y} (hf : f ξ ≠ 0) : D.HasDegree n (f ξ) := by
  cases n with
  | ofNat n =>
    exact ⟨hf, by rw [← map_lAct, h.2.1], fun a => by rw [← map_rAct, h.2.2 a, map_lAct]⟩
  | negSucc n =>
    exact ⟨hf, by rw [← map_rAct, h.2.1], fun a => by rw [← map_lAct, h.2.2 a, map_rAct]⟩

/-- A vector with a degree in a sub-bimodule has it in the sub-bimodule. -/
theorem hasDegree_coe {n : ℤ} {U : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X} {ξ : U} :
    D.HasDegree n (ξ : X) ↔ D.HasDegree n ξ := by
  cases n with
  | ofNat n =>
    simp only [HasDegree, IsPos, ne_eq, ← ZeroMemClass.coe_eq_zero (x := ξ), Subtype.ext_iff]
    rfl
  | negSucc n =>
    simp only [HasDegree, IsNeg, ne_eq, ← ZeroMemClass.coe_eq_zero (x := ξ), Subtype.ext_iff]
    rfl

/-- **A simple bimodule has vectors of at most one degree.** -/
theorem degree_unique [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] {i j : ℤ} {ξ ζ : X}
    (hi : D.HasDegree i ξ) (hj : D.HasDegree j ζ) : i = j := by
  have key : ∀ {n m : ℕ} {ξ ζ : X}, D.IsPos n ξ → D.IsNeg (m + 1) ζ → False := by
    intro n m ξ ζ h h'
    obtain ⟨b₀, hb₀⟩ := HasDegree.exists_orbit_eq (hasDegree_natCast.2 h) ζ
    set k := n + (m + 1) with hk
    have hζ : lAct (b₀ * D.e k) ξ = ζ := by
      rw [← D.pow_e n (m + 1), ← lAct_lAct, ← h.2.2, ← rAct_lAct]
      exact (congrArg (fun x => rAct x (D.e (m + 1))) hb₀).trans h'.2.1
    have hne : b₀ * D.e k ≠ 0 := fun h0 => h'.1 (by rw [← hζ, h0, lAct_zero_left])
    have hcut : ∀ a, a * (b₀ * D.e k) * D.e n = b₀ * D.e k * D.pow k a * D.e n := by
      intro a
      refine HasDegree.orbit_eq_orbit (hasDegree_natCast.2 h) (n := (n : ℤ)) ?_
      show lAct (a * (b₀ * D.e k)) ξ = lAct (b₀ * D.e k * D.pow k a) ξ
      rw [← lAct_lAct, hζ, h'.2.2 a, ← hζ, rAct_lAct, h.2.2, lAct_lAct, ← D.pow_add_apply]
    have hkn : D.e k * D.e n = D.e k := by
      rw [hk, ← D.pow_e, D.pow_mul_e]
    have hk' : ∀ a, D.pow k a * D.e n = D.pow k a := fun a => by
      rw [← D.pow_mul_e k a, mul_assoc, hkn]
    have := D.eq_of_intertwines (j := 0) (k := k) hne (by rw [e_zero, one_mul])
      (by rw [mul_assoc, D.e_mul_e]) fun a => by
        have h1 := hcut a
        rwa [mul_assoc a, mul_assoc b₀, hkn, mul_assoc (b₀ * D.e k), hk'] at h1
    omega
  rcases i with n | n <;> rcases j with m | m
  · obtain ⟨b₀, hb₀⟩ := HasDegree.exists_orbit_eq hi ζ
    have hζ : lAct (D.e m * b₀ * D.e n) ξ = ζ := by
      rw [← lAct_lAct, hi.2.1, ← lAct_lAct]
      exact (congrArg (lAct (D.e m)) hb₀).trans hj.2.1
    congr 1
    refine (D.eq_of_intertwines (j := m) (k := n) (b := D.e m * b₀ * D.e n)
      (fun h0 => hj.1 (by rw [← hζ, h0, lAct_zero_left])) (by
        rw [← mul_assoc, ← mul_assoc, D.e_mul_e])
      (by rw [mul_assoc, D.e_mul_e]) fun a => ?_).symm
    have h1 : D.pow m a * (D.e m * b₀ * D.e n) * D.e n =
        D.e m * b₀ * D.e n * D.pow n a * D.e n := by
      refine hi.orbit_eq_orbit (n := Int.ofNat n) ?_
      show lAct (D.pow m a * (D.e m * b₀ * D.e n)) ξ = lAct (D.e m * b₀ * D.e n * D.pow n a) ξ
      rw [← lAct_lAct, hζ, ← hj.2.2 a, ← hζ, rAct_lAct, hi.2.2, lAct_lAct]
    rwa [mul_assoc (D.pow m a), mul_assoc (D.e m * b₀), D.e_mul_e,
      mul_assoc (D.e m * b₀ * D.e n), D.pow_mul_e] at h1
  · exact (key hi hj).elim
  · exact (key hj hi).elim
  · obtain ⟨b₀, hb₀⟩ := HasDegree.exists_orbit_eq hi ζ
    have hζ : rAct ξ (D.e (n + 1) * b₀ * D.e (m + 1)) = ζ := by
      rw [← rAct_rAct, ← rAct_rAct, hi.2.1]
      exact (congrArg (fun x => rAct x (D.e (m + 1))) hb₀).trans hj.2.1
    have := D.eq_of_intertwines (j := n + 1) (k := m + 1) (b := D.e (n + 1) * b₀ * D.e (m + 1))
      (fun h0 => hj.1 (by rw [← hζ, h0, rAct_zero_right])) (by
        rw [← mul_assoc, ← mul_assoc, D.e_mul_e])
      (by rw [mul_assoc, D.e_mul_e]) fun a => by
        have h1 : D.e (n + 1) * (D.pow (n + 1) a * (D.e (n + 1) * b₀ * D.e (m + 1))) =
            D.e (n + 1) * (D.e (n + 1) * b₀ * D.e (m + 1) * D.pow (m + 1) a) := by
          refine hi.orbit_eq_orbit (n := Int.negSucc n) ?_
          show rAct ξ (D.pow (n + 1) a * (D.e (n + 1) * b₀ * D.e (m + 1))) =
            rAct ξ (D.e (n + 1) * b₀ * D.e (m + 1) * D.pow (m + 1) a)
          rw [← rAct_rAct, ← hi.2.2 a, rAct_lAct, hζ, hj.2.2 a, ← hζ, rAct_rAct]
        rwa [← mul_assoc (D.e (n + 1)) (D.pow (n + 1) a), D.e_mul_pow,
          ← mul_assoc (D.e (n + 1)) (D.e (n + 1) * b₀ * D.e (m + 1)),
          ← mul_assoc (D.e (n + 1)) (D.e (n + 1) * b₀), ← mul_assoc (D.e (n + 1)) (D.e (n + 1)),
          D.e_mul_e] at h1
    rw [Int.negSucc_inj]
    omega

/-- Simple bimodules with vectors of the same degree are isomorphic. -/
theorem nonempty_linearEquiv [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X]
    [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y] {n : ℤ} {ξ : X} {ζ : Y}
    (h : D.HasDegree n ξ) (h' : D.HasDegree n ζ) :
    Nonempty (X ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) := by
  choose g hg using h.exists_orbit_eq
  have hwell : ∀ a, orbit n ζ (g (orbit n ξ a)) = orbit n ζ a := fun a => by
    have hc : D.cut n (g (orbit n ξ a) - a) = 0 := (h.orbit_eq_zero_iff _).1 (by
      have := orbit_add n ξ (g (orbit n ξ a) - a) a
      rw [sub_add_cancel, hg] at this
      simpa using this)
    have h2 := orbit_add n ζ (g (orbit n ξ a) - a) a
    rw [sub_add_cancel, (h'.orbit_eq_zero_iff _).2 hc, zero_add] at h2
    exact h2
  let f : X →+ Y :=
    AddMonoidHom.mk' (fun x => orbit n ζ (g x)) fun x y => by
      have h1 : orbit n ξ (g x + g y) = x + y := by rw [orbit_add, hg, hg]
      rw [← orbit_add]
      conv_lhs => rw [← h1]
      exact hwell _
  have hl : ∀ a x, f (lAct (N := N) a x) = lAct a (f x) := fun a x => by
    show orbit n ζ (g (lAct a x)) = lAct a (orbit n ζ (g x))
    conv_lhs => rw [← hg x, h.lAct_orbit]
    rw [hwell, h'.lAct_orbit]
  have hr : ∀ a x, f (rAct (N := N) x a) = rAct (f x) a := fun a x => by
    show orbit n ζ (g (rAct x a)) = rAct (orbit n ζ (g x)) a
    conv_lhs => rw [← hg x, h.rAct_orbit]
    rw [hwell, h'.rAct_orbit]
  refine ⟨LinearEquiv.ofBijective (ofActs f hl hr) ?_⟩
  refine ((ofActs f hl hr).bijective_or_eq_zero).resolve_right fun h0 => h'.ne_zero ?_
  have h1 := LinearMap.congr_fun h0 (orbit n ξ (1 : N))
  rw [← orbit_one (N := N) n ζ]
  exact (hwell 1).symm.trans h1

/-- The endomorphisms of a simple bimodule with a degree are the scalars. -/
theorem exists_smul_eq [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] [Module ℂ X]
    [IsScalarTower ℂ (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] {n : ℤ} {ξ : X} (h : D.HasDegree n ξ)
    (f : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X) : ∃ z : ℂ, f ξ = z • ξ := by
  have hsmul : ∀ (z : ℂ) (x : X), z • x = lAct (z • (1 : N)) x := fun z x => by
    rw [lAct, ← TensorProduct.smul_tmul', smul_assoc]
    exact congrArg (z • ·) (one_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) x).symm
  obtain ⟨a, ha⟩ := h.exists_orbit_eq (f ξ)
  cases n with
  | ofNat n =>
    have hb : lAct (D.e n * a * D.e n) ξ = f ξ := by
      rw [← lAct_lAct, h.2.1, ← lAct_lAct]
      conv_rhs => rw [← h.2.1, map_lAct]
      exact congrArg _ ha
    obtain ⟨c, hc⟩ := D.exists_pow_eq (n := n) (a := D.e n * a * D.e n) (by
      simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul])
    obtain ⟨z, hz⟩ := D.central c fun b => by
      apply D.pow_injective n
      have h1 : D.pow n b * D.pow n c * D.e n = D.pow n c * D.pow n b * D.e n := by
        refine h.orbit_eq_orbit (n := Int.ofNat n) ?_
        show lAct (D.pow n b * D.pow n c) ξ = lAct (D.pow n c * D.pow n b) ξ
        rw [hc, ← lAct_lAct, hb, ← map_lAct, ← h.2.2 b, map_rAct, ← hb, rAct_lAct, h.2.2 b,
          lAct_lAct]
      rw [mul_assoc, D.pow_mul_e, mul_assoc, D.pow_mul_e] at h1
      rw [D.pow_mul, D.pow_mul, h1]
    refine ⟨z, ?_⟩
    rw [← hb, ← hc, hz, map_smul, ← e, hsmul]
    conv_rhs => rw [← h.2.1, lAct_lAct, smul_mul_assoc, one_mul]
  | negSucc n =>
    have hb : rAct ξ (D.e (n + 1) * a * D.e (n + 1)) = f ξ := by
      rw [← rAct_rAct, ← rAct_rAct, h.2.1]
      conv_rhs => rw [← h.2.1, map_rAct]
      exact congrArg (fun x => rAct x (D.e (n + 1))) ha
    obtain ⟨c, hc⟩ := D.exists_pow_eq (n := n + 1) (a := D.e (n + 1) * a * D.e (n + 1)) (by
      simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul])
    obtain ⟨z, hz⟩ := D.central c fun b => by
      apply D.pow_injective (n + 1)
      have h1 : D.e (n + 1) * (D.pow (n + 1) c * D.pow (n + 1) b) =
          D.e (n + 1) * (D.pow (n + 1) b * D.pow (n + 1) c) := by
        refine h.orbit_eq_orbit (n := Int.negSucc n) ?_
        show rAct ξ (D.pow (n + 1) c * D.pow (n + 1) b) = rAct ξ (D.pow (n + 1) b * D.pow (n + 1) c)
        rw [hc, ← rAct_rAct, hb, ← map_rAct, ← h.2.2 b, map_lAct, ← hb, ← rAct_lAct, h.2.2 b,
          rAct_rAct]
      rw [← mul_assoc, D.e_mul_pow, ← mul_assoc, D.e_mul_pow] at h1
      rw [D.pow_mul, D.pow_mul, h1]
    refine ⟨z, ?_⟩
    rw [← hb, ← hc, hz, map_smul, ← e, hsmul]
    conv_rhs => rw [← h.2.1, ← rAct_lAct]
    rw [lAct, rAct, rAct, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul,
      one_mul, ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, op_smul]

open Classical in
/-- **The maps between simple bimodules with degrees**: one-dimensional for equal degrees, zero
otherwise. -/
theorem finrank_linearMap_eq [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X]
    [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y] [Module ℂ X] [Module ℂ Y]
    [IsScalarTower ℂ (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] [IsScalarTower ℂ (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y]
    [SMulCommClass (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ℂ Y]
    {i j : ℤ} {ξ : X} {ζ : Y} (h : D.HasDegree i ξ) (h' : D.HasDegree j ζ) :
    Module.finrank ℂ (X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) = if i = j then 1 else 0 := by
  have hne : ∀ f : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y, f ≠ 0 → f ξ ≠ 0 := fun f hf h0 => hf (by
    ext x
    obtain ⟨a, rfl⟩ := h.exists_orbit_eq x
    cases i with
    | ofNat i => rw [orbit, map_lAct, h0, lAct_zero, LinearMap.zero_apply]
    | negSucc i => rw [orbit, map_rAct, h0, rAct_zero, LinearMap.zero_apply])
  split_ifs with hij
  · subst hij
    obtain ⟨g⟩ := nonempty_linearEquiv h h'
    have hg : (g : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) ≠ 0 := fun h0 =>
      h.ne_zero (g.injective (by rw [map_zero]; exact LinearMap.congr_fun h0 ξ))
    refine finrank_eq_one (g : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) hg fun f => ?_
    obtain ⟨z, hz⟩ := exists_smul_eq h ((g.symm : Y →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X).comp f)
    refine ⟨z, ?_⟩
    by_contra hne'
    refine hne (z • (g : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) - f) (sub_ne_zero.2 hne') ?_
    have h1 := congrArg g hz
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, h1]
    rw [← LinearEquiv.coe_coe, LinearMap.map_smul_of_tower, sub_self]
  · have : Subsingleton (X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) := by
      refine subsingleton_of_forall_eq 0 fun f => ?_
      by_contra hf
      exact hij (degree_unique (h.map (hne f hf)) h')
    exact Module.finrank_zero_of_subsingleton

/-- The maps between simple bimodules with degrees form a finite-dimensional space. -/
theorem finite_linearMap [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X]
    [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y] [Module ℂ X] [Module ℂ Y]
    [IsScalarTower ℂ (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] [IsScalarTower ℂ (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y]
    [SMulCommClass (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ℂ Y]
    {i j : ℤ} {ξ : X} {ζ : Y} (h : D.HasDegree i ξ) (h' : D.HasDegree j ζ) :
    Module.Finite ℂ (X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) := by
  by_cases hij : i = j
  · refine Module.finite_of_finrank_pos ?_
    rw [finrank_linearMap_eq h h', if_pos hij]
    exact zero_lt_one
  · have : Subsingleton (X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y) := by
      refine subsingleton_of_forall_eq 0 fun f => ?_
      rcases f.injective_or_eq_zero with hf | hf
      · exact absurd (degree_unique (h.map ((map_ne_zero_iff f hf).2 h.ne_zero)) h') hij
      · exact hf
    infer_instance

end TwistedCorner

end SmallIndexSubfactors
