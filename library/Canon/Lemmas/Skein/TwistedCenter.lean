import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic

/-!
# Centralizer of the symmetric elements of a twisted group algebra

Let `T` be an algebra over a commutative domain `R` with a basis `e` indexed by an additive
commutative group `Λ` such that `e a * e b = q ^ ω a b • e (a + b)` for a skew biadditive form
`ω : Λ → Λ → ℤ` and a unit `q` of `R` none of whose positive powers is `1`.  If `ω` is
non-degenerate, every element of `T` commuting with all symmetric elements `e b + e (-b)` is a
scalar multiple of `e 0`.  This is the algebraic half of Bullock–Przytycki, Theorem 5.2, for the
skein algebra of the torus (the `σ`-fixed quantum torus).
-/

namespace Skein

namespace TwistedCenter

variable {R T Λ : Type*} [CommRing R] [Ring T] [Algebra R T] [AddCommGroup Λ]

/-- A unit none of whose positive powers is `1` has no non-zero integer power equal to `1`. -/
theorem zpow_ne_one_of_pow_ne_one (q : Rˣ) (hq : ∀ n : ℕ, 0 < n → (q : R) ^ n ≠ 1)
    (k : ℤ) (hk : k ≠ 0) : q ^ k ≠ 1 := by
  intro h
  rcases Int.lt_or_gt_of_ne hk with hneg | hpos
  · have h' : q ^ (-k) = 1 := by rw [zpow_neg, h, inv_one]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    rw [hn, zpow_natCast] at h'
    exact hq n (by omega) (by simpa using congrArg Units.val h')
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
    rw [hn, zpow_natCast] at h
    exact hq n (by omega) (by simpa using congrArg Units.val h)

variable (e : Module.Basis Λ R T) (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)

/-- Coordinates of a right multiple `x * e b` in a twisted group algebra. -/
theorem repr_mul_basis (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (x : T) (b d : Λ) :
    e.repr (x * e b) d = ((q ^ ω (d - b) b : Rˣ) : R) * e.repr x (d - b) := by
  have key : (Finsupp.lapply d ∘ₗ e.repr.toLinearMap) ∘ₗ LinearMap.mulRight R (e b) =
      ((q ^ ω (d - b) b : Rˣ) : R) • (Finsupp.lapply (d - b) ∘ₗ e.repr.toLinearMap) := by
    apply e.ext
    intro a
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.mulRight_apply, Finsupp.lapply_apply, LinearMap.smul_apply, hmul, map_smul,
      Module.Basis.repr_self, smul_eq_mul]
    by_cases h : a = d - b
    · subst h
      simp
    · have h' : a + b ≠ d := fun h'' => h (by rw [← h'']; abel)
      simp [h, h']
  simpa using congrArg (fun f => f x) key

/-- Coordinates of a left multiple `e b * x` in a twisted group algebra. -/
theorem repr_basis_mul (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (x : T) (b d : Λ) :
    e.repr (e b * x) d = ((q ^ ω b (d - b) : Rˣ) : R) * e.repr x (d - b) := by
  have key : (Finsupp.lapply d ∘ₗ e.repr.toLinearMap) ∘ₗ LinearMap.mulLeft R (e b) =
      ((q ^ ω b (d - b) : Rˣ) : R) • (Finsupp.lapply (d - b) ∘ₗ e.repr.toLinearMap) := by
    apply e.ext
    intro a
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.mulLeft_apply, Finsupp.lapply_apply, LinearMap.smul_apply, hmul, map_smul,
      Module.Basis.repr_self, smul_eq_mul]
    by_cases h : a = d - b
    · subst h
      simp
    · have h' : b + a ≠ d := fun h'' => h (by rw [← h'']; abel)
      simp [h, h']
  simpa using congrArg (fun f => f x) key

variable [IsDomain R]

/-- If `x` commutes with the symmetric element `e b + e (-b)` and `ω d b ≠ 0`, the coordinates of
`x` at `d - b` and `d + b` agree. -/
theorem repr_sub_eq_repr_add (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (hskew : ∀ a b, ω a b = -ω b a) (hq : ∀ n : ℕ, 0 < n → (q : R) ^ n ≠ 1)
    (x : T) (b d : Λ) (hx : x * (e b + e (-b)) = (e b + e (-b)) * x) (hd : ω d b ≠ 0) :
    e.repr x (d - b) = e.repr x (d + b) := by
  have hbb : ω b b = 0 := by have := hskew b b; omega
  have e1 : ω (d - b) b = ω d b := by simp [hbb]
  have e2 : ω (d + b) (-b) = -ω d b := by simp [hbb]
  have e3 : ω b (d - b) = -ω d b := by rw [hskew b (d - b), e1]
  have e4 : ω (-b) (d + b) = ω d b := by rw [hskew (-b) (d + b), e2, neg_neg]
  have hL : e.repr (x * (e b + e (-b))) d = ((q ^ ω d b : Rˣ) : R) * e.repr x (d - b) +
      ((q ^ (-ω d b) : Rˣ) : R) * e.repr x (d + b) := by
    rw [mul_add, map_add, Finsupp.add_apply, repr_mul_basis e q ω hmul,
      repr_mul_basis e q ω hmul, sub_neg_eq_add, e1, e2]
  have hR : e.repr ((e b + e (-b)) * x) d = ((q ^ (-ω d b) : Rˣ) : R) * e.repr x (d - b) +
      ((q ^ ω d b : Rˣ) : R) * e.repr x (d + b) := by
    rw [add_mul, map_add, Finsupp.add_apply, repr_basis_mul e q ω hmul,
      repr_basis_mul e q ω hmul, sub_neg_eq_add, e3, e4]
  have h : ((q ^ ω d b : Rˣ) : R) * e.repr x (d - b) +
      ((q ^ (-ω d b) : Rˣ) : R) * e.repr x (d + b) =
      ((q ^ (-ω d b) : Rˣ) : R) * e.repr x (d - b) +
      ((q ^ ω d b : Rˣ) : R) * e.repr x (d + b) := by
    rw [← hL, ← hR, hx]
  have hne : ((q ^ ω d b : Rˣ) : R) - ((q ^ (-ω d b) : Rˣ) : R) ≠ 0 := by
    intro h0
    have h1 : q ^ ω d b = q ^ (-ω d b) := Units.ext (sub_eq_zero.mp h0)
    have h2 : q ^ (2 * ω d b) = 1 := by
      rw [two_mul, zpow_add]
      nth_rewrite 2 [h1]
      rw [← zpow_add, add_neg_cancel, zpow_zero]
    exact zpow_ne_one_of_pow_ne_one q hq _ (by omega) h2
  have h3 : (((q ^ ω d b : Rˣ) : R) - ((q ^ (-ω d b) : Rˣ) : R)) *
      (e.repr x (d - b) - e.repr x (d + b)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hne
  · exact sub_eq_zero.mp h4

/-- In a twisted group algebra over a domain, with `q` not a root of unity and `ω` skew and
non-degenerate, an element commuting with every symmetric element `e b + e (-b)` is a scalar
multiple of `e 0`. -/
theorem eq_smul_of_commute_symmetric
    (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (hskew : ∀ a b, ω a b = -ω b a) (hq : ∀ n : ℕ, 0 < n → (q : R) ^ n ≠ 1)
    (hω : ∀ a, a ≠ 0 → ∃ b, ω a b ≠ 0)
    (x : T) (hx : ∀ b, x * (e b + e (-b)) = (e b + e (-b)) * x) :
    x = e.repr x 0 • e 0 := by
  have hzero : ∀ a, a ≠ 0 → e.repr x a = 0 := by
    intro a ha
    obtain ⟨b, hb⟩ := hω a ha
    have hstep : ∀ n : ℕ, e.repr x a = e.repr x (a + (2 * n : ℕ) • b) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih]
        have hd : ω (a + (2 * n + 1 : ℕ) • b) b ≠ 0 := by
          have hbb : ω b b = 0 := by have := hskew b b; omega
          simp [hbb, hb]
        have := repr_sub_eq_repr_add e q ω hmul hskew hq x b (a + (2 * n + 1 : ℕ) • b)
          (hx b) hd
        have e1 : a + (2 * n + 1 : ℕ) • b - b = a + (2 * n : ℕ) • b := by
          rw [add_smul, one_smul]; abel
        have e2 : a + (2 * n + 1 : ℕ) • b + b = a + (2 * (n + 1) : ℕ) • b := by
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, add_smul (2 * n + 1) 1 b, one_smul]
          abel
        rw [e1, e2] at this
        exact this
    by_contra hne
    have hinj : Function.Injective (fun n : ℕ => a + (2 * n : ℕ) • b) := by
      intro m n hmn
      simp only [add_right_inj] at hmn
      by_contra hmn'
      have h1 : ((2 * m : ℕ) : ℤ) • b = ((2 * n : ℕ) : ℤ) • b := by
        rw [natCast_zsmul, natCast_zsmul]; exact hmn
      have h2 : (((2 * m : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)) • b = 0 := by
        rw [sub_smul, h1, sub_self]
      have h3 : ω a ((((2 * m : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ)) • b) = 0 := by rw [h2, map_zero]
      rw [map_zsmul, smul_eq_mul] at h3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · push_cast at h4; omega
      · exact hb h4
    have hmem : ∀ n : ℕ, (fun n : ℕ => a + (2 * n : ℕ) • b) n ∈ ((e.repr x).support : Set Λ) := by
      intro n
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      rw [← hstep n]
      exact hne
    exact (Set.infinite_of_injective_forall_mem hinj hmem) (Finset.finite_toSet _)
  apply e.repr.injective
  ext a
  by_cases ha : a = 0
  · subst ha; simp
  · simp [hzero a ha, Ne.symm ha]

/-- Bullock–Przytycki, Theorem 5.2, algebraic half: in a twisted group algebra with unit `e 0`
over a domain, with `q` not a root of unity and `ω` skew and non-degenerate, a subalgebra
containing all symmetric elements `e b + e (-b)` has trivial centre. -/
theorem center_eq_bot_of_symmetric_mem
    (hmul : ∀ a b, e a * e b = ((q ^ ω a b : Rˣ) : R) • e (a + b))
    (hskew : ∀ a b, ω a b = -ω b a) (hq : ∀ n : ℕ, 0 < n → (q : R) ^ n ≠ 1)
    (hω : ∀ a, a ≠ 0 → ∃ b, ω a b ≠ 0) (h1 : e 0 = 1)
    (S : Subalgebra R T) (hS : ∀ b, e b + e (-b) ∈ S) :
    Subalgebra.center R S = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [Subalgebra.mem_center_iff] at hx
  have hcomm : ∀ b, (x : T) * (e b + e (-b)) = (e b + e (-b)) * (x : T) := by
    intro b
    have := hx ⟨e b + e (-b), hS b⟩
    exact (congrArg Subtype.val this).symm
  have hxe := eq_smul_of_commute_symmetric e q ω hmul hskew hq hω (x : T) hcomm
  rw [h1] at hxe
  rw [Algebra.mem_bot]
  refine ⟨e.repr (x : T) 0, ?_⟩
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]
  exact hxe.symm

end TwistedCenter

end Skein
