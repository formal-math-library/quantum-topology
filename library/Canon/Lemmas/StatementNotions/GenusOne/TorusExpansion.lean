/-
The expansion of the functions on a torus at a point.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusGerm
import Mathlib.Algebra.CharZero.Defs
import Mathlib.RingTheory.Ideal.Operations

/-!
# Expansions at the points of a torus

The functions on the torus with characters `Λ` have at each point `c` and for each `m ≠ 0` an
expansion `u ^ x ↦ c(x) u ^ (m x)` in the germs at the unit.  In characteristic zero this is an
isomorphism on the completions: every germ is an expansion up to a power of the maximal ideal
(`StatementNotions.GenusOne.torusGerm.exists_sub_expand_mem`), and a function with a small expansion
is small at `c` (`StatementNotions.GenusOne.torusGerm.mem_ker_pow_of_expand_mem`).

## Main definitions

* `StatementNotions.GenusOne.torusValue`: the value of a function at a point.
* `StatementNotions.GenusOne.torusGerm.expand`: the expansion.
* `StatementNotions.GenusOne.torusGerm.translate`: translation by a point of the torus.
-/

noncomputable section

open AddMonoidAlgebra Multiplicative IsLocalRing

namespace StatementNotions.GenusOne

section Graded

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {φ : R →ₐ[k] R} {I : Ideal R} {m : k}

/-- An endomorphism that is a scalar `m` on `I / I ^ 2` is `m ^ n` on `I ^ n / I ^ (n + 1)`. -/
theorem sub_pow_smul_mem_pow (hI : ∀ y : R, ∃ a : k, y - algebraMap k R a ∈ I)
    (hφ : ∀ y ∈ I, φ y - m • y ∈ I ^ 2) (n : ℕ) {y : R} (hy : y ∈ I ^ n) :
    φ y - m ^ n • y ∈ I ^ (n + 1) := by
  have hφI (y) (hy : y ∈ I) : φ y ∈ I := by
    rw [← sub_add_cancel (φ y) (m • y)]
    exact I.add_mem (Ideal.pow_le_self two_ne_zero (hφ y hy)) (I.smul_of_tower_mem m hy)
  induction n generalizing y with
  | zero =>
    obtain ⟨a, ha⟩ := hI y
    have := I.sub_mem (hφI _ ha) ha
    simpa using this
  | succ n ih =>
    rw [pow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have h1 : φ (a * b) - m ^ (n + 1) • (a * b) =
          (φ a - m ^ n • a) * φ b + (m ^ n • a) * (φ b - m • b) := by
        rw [map_mul, pow_succ', mul_smul]
        simp only [Algebra.smul_def]
        ring
      rw [h1]
      refine add_mem ?_ ?_
      · rw [pow_succ I (n + 1)]
        exact Ideal.mul_mem_mul (ih ha) (hφI b hb)
      · rw [show n + 1 + 1 = n + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul ((I ^ n).smul_of_tower_mem _ ha) (hφ b hb)
    | add a _ b _ ha hb =>
      rw [map_add, smul_add, add_sub_add_comm]
      exact add_mem ha hb

variable (hI : ∀ y : R, ∃ a : k, y - algebraMap k R a ∈ I) (hφ : ∀ y ∈ I, φ y - m • y ∈ I ^ 2)
  (hm : m ≠ 0)

include hI hφ hm

/-- Such an endomorphism is injective modulo the powers of `I`. -/
theorem mem_pow_of_apply_mem_pow {n : ℕ} {y : R} (hy : φ y ∈ I ^ n) : y ∈ I ^ n := by
  suffices ∀ j ≤ n, y ∈ I ^ j from this n le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have h1 := (I ^ (j + 1)).sub_mem (Ideal.pow_le_pow_right hj hy)
      (sub_pow_smul_mem_pow hI hφ j (ih (Nat.le_of_succ_le hj)))
    rw [sub_sub_cancel] at h1
    exact (Submodule.smul_mem_iff' (I ^ (j + 1)) (Units.mk0 m hm ^ j)).1
      (by simpa [Units.smul_def] using h1)

/-- Such an endomorphism is surjective modulo the powers of `I`. -/
theorem exists_sub_apply_mem_pow (n : ℕ) (y : R) : ∃ f, y - φ f ∈ I ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f + (m ^ n)⁻¹ • (y - φ f), ?_⟩
    have h1 := (I ^ (n + 1)).smul_of_tower_mem (m ^ n)⁻¹ (sub_pow_smul_mem_pow hI hφ n hf)
    rw [smul_sub, inv_smul_smul₀ (pow_ne_zero n hm)] at h1
    rw [map_add, map_smul, ← sub_sub, ← neg_mem_iff, neg_sub]
    exact h1

end Graded

variable {k Λ : Type*} [Field k] [AddCommGroup Λ]

/-- The value of a function on the torus at a point. -/
def torusValue (c : Multiplicative Λ →* kˣ) : AddMonoidAlgebra k Λ →ₐ[k] k :=
  AddMonoidAlgebra.lift k k Λ ((Units.coeHom k).comp c)

theorem torusValue_single (c : Multiplicative Λ →* kˣ) (x : Λ) (a : k) :
    torusValue c (single x a) = a * c (ofAdd x) :=
  AddMonoidAlgebra.lift_single _ _ _

namespace torusGerm

/-- The expansion of the functions on the torus at the point `c`, in coordinates whose `m`-th
powers are those of the torus. -/
def expand (c : Multiplicative Λ →* kˣ) (m : ℕ) : AddMonoidAlgebra k Λ →ₐ[k] torusGerm k Λ :=
  AddMonoidAlgebra.lift k _ Λ
    (((algebraMap k (torusGerm k Λ) : k →* _).comp ((Units.coeHom k).comp c)) *
      (powMonoidHom m).comp (char k Λ))

theorem expand_single (c : Multiplicative Λ →* kˣ) (m : ℕ) (x : Λ) (a : k) :
    expand c m (single x a) =
      algebraMap k _ (a * c (ofAdd x)) * char k Λ (ofAdd x) ^ m := by
  refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
  rw [Algebra.smul_def, map_mul, mul_assoc]
  rfl

/-- Translation by a point of the torus. -/
def translate (c : Multiplicative Λ →* kˣ) :
    AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k Λ :=
  AddMonoidAlgebra.lift k _ Λ
    (((algebraMap k (AddMonoidAlgebra k Λ) : k →* _).comp ((Units.coeHom k).comp c)) *
      AddMonoidAlgebra.of k Λ)

theorem translate_single (c : Multiplicative Λ →* kˣ) (x : Λ) (a : k) :
    translate c (single x a) = single x (a * c (ofAdd x)) := by
  refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
  simp [AddMonoidAlgebra.single_mul_single, mul_comm]

private theorem translate_inv_translate (c : Multiplicative Λ →* kˣ) (f : AddMonoidAlgebra k Λ) :
    translate c⁻¹ (translate c f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single x a => simp [translate_single]

private theorem translate_translate_inv (c : Multiplicative Λ →* kˣ) (f : AddMonoidAlgebra k Λ) :
    translate c (translate c⁻¹ f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single x a => simp [translate_single]

private theorem counit_translate (c : Multiplicative Λ →* kˣ) (f : AddMonoidAlgebra k Λ) :
    Bialgebra.counitAlgHom k _ (translate c f) = torusValue c f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x a => simp [translate_single, torusValue_single]

private theorem expand_eq (c : Multiplicative Λ →* kˣ) (m : ℕ) (f : AddMonoidAlgebra k Λ) :
    expand c m f = algebraMap _ _ (AddMonoidAlgebra.mapDomainAlgHom k k
      (nsmulAddMonoidHom m : Λ →+ Λ) (translate c f)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single x a =>
    rw [expand_single, translate_single]
    rw [← map_pow, ← ofAdd_nsmul, char_apply,
      IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k Λ) (torusGerm k Λ), ← map_mul]
    congr 1
    simp

instance : (unitIdeal k Λ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k _ a, AlgHom.commutes _ a⟩

/-- The powers of the maximal ideal, in the functions on the torus. -/
theorem algebraMap_mem_maximalIdeal_pow {n : ℕ} {f : AddMonoidAlgebra k Λ} :
    algebraMap _ (torusGerm k Λ) f ∈ maximalIdeal (torusGerm k Λ) ^ n ↔ f ∈ unitIdeal k Λ ^ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    ← IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk (unitIdeal k Λ), map_eq_zero_iff]
  exact (IsLocalization.AtPrime.equivQuotMaximalIdealPow _ _ n).injective

/-- Germs are functions up to the powers of the maximal ideal. -/
theorem exists_sub_algebraMap_mem_pow (n : ℕ) (y : torusGerm k Λ) :
    ∃ f : AddMonoidAlgebra k Λ, y - algebraMap _ _ f ∈ maximalIdeal (torusGerm k Λ) ^ n := by
  obtain ⟨z, hz⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow (unitIdeal k Λ)
    (torusGerm k Λ) n).surjective (Ideal.Quotient.mk _ y)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨f, Ideal.Quotient.eq.1 (hz.symm.trans
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk _ _ n f))⟩

private theorem power_sub_mem (m : ℕ) (f : AddMonoidAlgebra k Λ) (hf : f ∈ unitIdeal k Λ) :
    AddMonoidAlgebra.mapDomainAlgHom k k (nsmulAddMonoidHom m : Λ →+ Λ) f - (m : k) • f ∈
      unitIdeal k Λ ^ 2 := by
  suffices H : ∀ f : AddMonoidAlgebra k Λ,
      AddMonoidAlgebra.mapDomainAlgHom k k (nsmulAddMonoidHom m : Λ →+ Λ) f - (m : k) • f +
        algebraMap k _ ((m - 1) * Bialgebra.counitAlgHom k _ f) ∈ unitIdeal k Λ ^ 2 by
    have := H f
    rwa [RingHom.mem_ker.1 hf, mul_zero, map_zero, add_zero] at this
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have := add_mem hf hg
    rw [map_add, map_add, smul_add, mul_add, map_add]
    convert this using 1
    ring
  | single x a =>
    have hX : (single x 1 : AddMonoidAlgebra k Λ) - 1 ∈ unitIdeal k Λ := by simp [RingHom.mem_ker]
    have h1 (m : ℕ) : (single x 1 : AddMonoidAlgebra k Λ) ^ m - (m : AddMonoidAlgebra k Λ) *
        single x 1 + ((m : AddMonoidAlgebra k Λ) - 1) ∈ unitIdeal k Λ ^ 2 := by
      induction m with
      | zero => simp
      | succ m ih =>
        have h2 : (single x 1 : AddMonoidAlgebra k Λ) ^ (m + 1) -
            ((m + 1 : ℕ) : AddMonoidAlgebra k Λ) * single x 1 +
              (((m + 1 : ℕ) : AddMonoidAlgebra k Λ) - 1) =
            single x 1 * (single x 1 ^ m - (m : AddMonoidAlgebra k Λ) * single x 1 +
              ((m : AddMonoidAlgebra k Λ) - 1)) +
                (m : AddMonoidAlgebra k Λ) * (single x 1 - 1) ^ 2 := by
          push_cast
          ring
        rw [h2]
        exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hX 2))
    have h2 := Submodule.smul_of_tower_mem (unitIdeal k Λ ^ 2) a (h1 m)
    have h3 : (single x a : AddMonoidAlgebra k Λ) = algebraMap k _ a * single x 1 := by simp
    have h4 : AddMonoidAlgebra.mapDomainAlgHom k k (nsmulAddMonoidHom m : Λ →+ Λ) (single x a) =
        algebraMap k _ a * single x 1 ^ m := by simp [AddMonoidAlgebra.single_pow]
    have h5 : Bialgebra.counitAlgHom k _ (single x a : AddMonoidAlgebra k Λ) = a := by simp
    rw [h4, h5, h3]
    simp only [Algebra.smul_def, map_mul, map_sub, map_natCast, map_one] at h2 ⊢
    convert h2 using 1
    ring

variable [CharZero k] {m : ℕ} (hm : m ≠ 0) (c : Multiplicative Λ →* kˣ)

include hm

/-- A function whose expansion is small is small at the point. -/
theorem mem_ker_pow_of_expand_mem {n : ℕ} {f : AddMonoidAlgebra k Λ}
    (hf : expand c m f ∈ maximalIdeal (torusGerm k Λ) ^ n) :
    f ∈ RingHom.ker (torusValue c) ^ n := by
  rw [expand_eq, algebraMap_mem_maximalIdeal_pow] at hf
  have h1 := mem_pow_of_apply_mem_pow (fun y => ⟨Bialgebra.counitAlgHom k _ y, by
    simp [RingHom.mem_ker]⟩) (power_sub_mem m) (Nat.cast_ne_zero.2 hm) hf
  have h2 : unitIdeal k Λ ≤ (RingHom.ker (torusValue c)).comap (translate c⁻¹) := fun g hg => by
    rw [Ideal.mem_comap, RingHom.mem_ker, ← counit_translate, translate_translate_inv]
    exact hg
  have h3 := Ideal.le_comap_pow (translate c⁻¹) n (Ideal.pow_right_mono h2 n h1)
  rw [Ideal.mem_comap, translate_inv_translate] at h3
  exact h3

/-- Every germ is the expansion of a function up to the powers of the maximal ideal. -/
theorem exists_sub_expand_mem (n : ℕ) (y : torusGerm k Λ) :
    ∃ f, y - expand c m f ∈ maximalIdeal (torusGerm k Λ) ^ n := by
  obtain ⟨f, hf⟩ := exists_sub_algebraMap_mem_pow n y
  obtain ⟨g, hg⟩ := exists_sub_apply_mem_pow (fun y => ⟨Bialgebra.counitAlgHom k _ y, by
    simp [RingHom.mem_ker]⟩) (power_sub_mem m) (Nat.cast_ne_zero.2 hm) n f
  refine ⟨translate c⁻¹ g, ?_⟩
  rw [expand_eq, translate_translate_inv, ← sub_add_sub_cancel y (algebraMap _ _ f), ← map_sub]
  exact add_mem hf (algebraMap_mem_maximalIdeal_pow.2 hg)

end torusGerm

end StatementNotions.GenusOne
