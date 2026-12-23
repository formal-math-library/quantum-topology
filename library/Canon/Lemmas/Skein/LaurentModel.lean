import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The rank-two quantum torus: its Laurent model and maps of the lattice

Two tools for the skein modules of the solid torus and of lens spaces.  The first is the action of
the rank-two quantum torus on the Laurent polynomials in one variable, in which the skein module
of the solid torus is realised.  The second is the linear map of a quantum torus induced by an
arbitrary map of its lattice, which for a matrix of determinant `-1` is the map induced on the
skein algebra of the torus by an orientation-reversing homeomorphism.
-/

/-!
### The Laurent model of the skein module of the solid torus

The rank-two quantum torus acts on the Laurent polynomials in one variable `l`, written here as
finitely supported functions `ℤ →₀ R` with `lⁿ = single n 1`: the generator `e (p, q)` sends `lⁿ`
to `(-1) ^ q * A ^ (-(p q) - 2 n q) • l ^ (n + p)`, so that `e (1, 0)` is multiplication by `l`
and `e (0, 1)` is the diagonal operator `lⁿ ↦ -A ^ (-2 n) • lⁿ`.  The symmetric elements
`(p, q)_T = e (p, q) + e (-p, -q)` preserve the antisymmetric Laurent polynomials, spanned by
`aₙ = lⁿ - l⁻ⁿ`, and `a₁` satisfies the two relations that the empty link satisfies in the solid
torus: `(0, 1)_T a₁ = -(A² + A⁻²) a₁` and `(1, 1)_T a₁ = -A⁻³ (1, 0)_T a₁`.

Main definitions:

* `Skein.LaurentModel.rep A`: the action of the quantum torus on `ℤ →₀ R`.
* `Skein.LaurentModel.anti n`: the antisymmetric vector `lⁿ - l⁻ⁿ`.
* `Skein.LaurentModel.toLaurent A`: the map `k ↦ k a₁` from the symmetric part of the quantum
  torus.

Main results:

* `Skein.LaurentModel.rep_threaded_anti`: the action of `(p, q)_T` on `aₖ`.
* `Skein.LaurentModel.toLaurent_meridian`, `Skein.LaurentModel.toLaurent_twist`: the two relations.
* `Skein.LaurentModel.linearIndependent_toLaurent_pow`: the vectors `(1, 0)_T ^ n a₁` are linearly
  independent.
-/

namespace Skein

namespace LaurentModel

open QuantumTorus

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The coefficient `(-1) ^ q * A ^ (-(p q) - 2 n q)` with which `e (p, q)` sends `lⁿ` to
`l ^ (n + p)` in the Laurent model. -/
def weight (a : ℤ × ℤ) (n : ℤ) : Rˣ :=
  (-1) ^ a.2 * A ^ (-(a.1 * a.2) - 2 * n * a.2)

/-- The weights multiply like the generators of the rank-two quantum torus. -/
theorem weight_mul (a b : ℤ × ℤ) (n : ℤ) :
    weight A a (n + b.1) * weight A b n = A ^ detForm a b * weight A (a + b) n := by
  have hd : detForm a b = a.1 * b.2 - a.2 * b.1 := rfl
  have hA : A ^ (-(a.1 * a.2) - 2 * (n + b.1) * a.2) * A ^ (-(b.1 * b.2) - 2 * n * b.2)
      = A ^ (a.1 * b.2 - a.2 * b.1)
        * A ^ (-((a.1 + b.1) * (a.2 + b.2)) - 2 * n * (a.2 + b.2)) := by
    rw [← zpow_add, ← zpow_add]
    congr 1
    ring
  simp only [weight, hd, Prod.fst_add, Prod.snd_add, zpow_add]
  rw [mul_mul_mul_comm, hA]
  exact mul_left_comm _ _ _

/-- The operator by which `e (p, q)` acts in the Laurent model:
`lⁿ ↦ (-1) ^ q * A ^ (-(p q) - 2 n q) • l ^ (n + p)`. -/
noncomputable def op (a : ℤ × ℤ) : Module.End R (ℤ →₀ R) :=
  Finsupp.linearCombination R fun n =>
    ((weight A a n : Rˣ) : R) • Finsupp.single (n + a.1) (1 : R)

/-- The value of `op` on a monomial. -/
theorem op_single (a : ℤ × ℤ) (n : ℤ) (r : R) :
    op A a (Finsupp.single n r)
      = Finsupp.single (n + a.1) (((weight A a n : Rˣ) : R) * r) := by
  simp only [op, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  ring

/-- The operators `op a` multiply like the generators of the rank-two quantum torus. -/
theorem op_mul (a b : ℤ × ℤ) :
    op A a * op A b = ((A ^ detForm a b : Rˣ) : R) • op A (a + b) := by
  apply Finsupp.lhom_ext
  intro n r
  have h := congrArg (fun u : Rˣ => (u : R)) (weight_mul A a b n)
  simp only [Units.val_mul] at h
  simp only [Module.End.mul_apply, LinearMap.smul_apply, op_single, Finsupp.smul_single,
    smul_eq_mul, Prod.fst_add]
  rw [← mul_assoc, h, mul_assoc]
  congr 1
  ring

/-- `op 0` is the identity. -/
theorem op_zero : op A (0 : ℤ × ℤ) = 1 := by
  apply Finsupp.lhom_ext
  intro n r
  simp [op_single, weight]

/-- The action of the rank-two quantum torus on the Laurent model `ℤ →₀ R`. -/
noncomputable def rep : QuantumTorus R A detForm →ₐ[R] Module.End R (ℤ →₀ R) :=
  lift (op A) (op_mul A) (op_zero A)

/-- The generator `e a` acts by `op a`. -/
theorem rep_e (a : ℤ × ℤ) : rep A (e A detForm a) = op A a :=
  lift_e _ _ _ a

/-- The antisymmetric vector `aₙ = lⁿ - l⁻ⁿ` of the Laurent model. -/
noncomputable def anti (n : ℤ) : ℤ →₀ R :=
  Finsupp.single n 1 - Finsupp.single (-n) 1

/-- `a₀ = 0`. -/
theorem anti_zero : (anti 0 : ℤ →₀ R) = 0 := by
  simp [anti]

/-- `a₋ₙ = -aₙ`. -/
theorem anti_neg (n : ℤ) : (anti (-n) : ℤ →₀ R) = -anti n := by
  simp [anti]

/-- The sign `(-1) ^ q` does not depend on the sign of `q`. -/
theorem neg_one_zpow_neg (q : ℤ) : ((-1 : Rˣ)) ^ (-q) = (-1) ^ q := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- The action of the symmetric element `(p, q)_T` on the antisymmetric vectors:
`(p, q)_T aₖ = (-1) ^ q A ^ (-(p q)) (A ^ (-2 k q) a_(k + p) + A ^ (2 k q) a_(k - p))`. -/
theorem rep_threaded_anti (p q k : ℤ) :
    rep A (threaded A detForm (p, q) : QuantumTorus R A detForm) (anti k)
      = (((-1) ^ q * A ^ (-(p * q)) : Rˣ) : R) •
          (((A ^ (-(2 * k * q)) : Rˣ) : R) • anti (k + p)
            + ((A ^ (2 * k * q) : Rˣ) : R) • anti (k - p)) := by
  have h1 : weight A (p, q) k = (-1) ^ q * A ^ (-(p * q)) * A ^ (-(2 * k * q)) := by
    have hx : -(p * q) - 2 * k * q = -(p * q) + -(2 * k * q) := by ring
    simp only [weight]
    rw [hx, zpow_add]
    exact (mul_assoc _ _ _).symm
  have h2 : weight A (p, q) (-k) = (-1) ^ q * A ^ (-(p * q)) * A ^ (2 * k * q) := by
    have hx : -(p * q) - 2 * -k * q = -(p * q) + 2 * k * q := by ring
    simp only [weight]
    rw [hx, zpow_add]
    exact (mul_assoc _ _ _).symm
  have h3 : weight A (-p, -q) k = (-1) ^ q * A ^ (-(p * q)) * A ^ (2 * k * q) := by
    have hx : -(-p * -q) - 2 * k * -q = -(p * q) + 2 * k * q := by ring
    simp only [weight]
    rw [hx, zpow_add, neg_one_zpow_neg]
    exact (mul_assoc _ _ _).symm
  have h4 : weight A (-p, -q) (-k) = (-1) ^ q * A ^ (-(p * q)) * A ^ (-(2 * k * q)) := by
    have hx : -(-p * -q) - 2 * -k * -q = -(p * q) + -(2 * k * q) := by ring
    simp only [weight]
    rw [hx, zpow_add, neg_one_zpow_neg]
    exact (mul_assoc _ _ _).symm
  have e1 : -k + p = -(k - p) := by ring
  have e2 : k + -p = k - p := by ring
  have e3 : -k + -p = -(k + p) := by ring
  rw [coe_threaded, map_add, LinearMap.add_apply, rep_e, rep_e, anti, map_sub, map_sub, op_single,
    op_single, op_single, op_single, Prod.neg_mk, h1, h2, h3, h4, e1, e2, e3]
  simp only [anti, smul_add, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Units.val_mul]
  abel

/-- The map `k ↦ k a₁` from the symmetric part of the rank-two quantum torus to the Laurent
model. -/
noncomputable def toLaurent : symmetricSubalgebra A detForm →ₗ[R] (ℤ →₀ R) :=
  (LinearMap.applyₗ (anti 1 : ℤ →₀ R)) ∘ₗ (rep A).toLinearMap ∘ₗ
    (symmetricSubalgebra A detForm).val.toLinearMap

/-- `toLaurent k` is `k` acting on `a₁`. -/
theorem toLaurent_apply (k : symmetricSubalgebra A detForm) :
    toLaurent A k = rep A (k : QuantumTorus R A detForm) (anti 1) := rfl

/-- `toLaurent` turns products into the action. -/
theorem toLaurent_mul (k k' : symmetricSubalgebra A detForm) :
    toLaurent A (k * k') = rep A (k : QuantumTorus R A detForm) (toLaurent A k') := by
  rw [toLaurent_apply, toLaurent_apply, Subalgebra.coe_mul, map_mul, Module.End.mul_apply]

/-- The unit goes to `a₁`. -/
theorem toLaurent_one : toLaurent A 1 = anti 1 := by
  rw [toLaurent_apply, Subalgebra.coe_one, map_one, Module.End.one_apply]

/-- The image of `(p, q)_T` in the Laurent model. -/
theorem toLaurent_threaded (p q : ℤ) :
    toLaurent A (threaded A detForm (p, q))
      = (((-1) ^ q * A ^ (-(p * q)) : Rˣ) : R) •
          (((A ^ (-(2 * q)) : Rˣ) : R) • anti (1 + p)
            + ((A ^ (2 * q) : Rˣ) : R) • anti (1 - p)) := by
  rw [toLaurent_apply, rep_threaded_anti]
  simp only [mul_one]

/-- The scalars go to multiples of `a₁`. -/
theorem toLaurent_algebraMap (r : R) :
    toLaurent A (algebraMap R (symmetricSubalgebra A detForm) r) = r • anti 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, toLaurent_one]

/-- In the Laurent model `a₁` satisfies the relation of a meridian of the solid torus:
`(0, 1)_T a₁ = -(A² + A⁻²) a₁`. -/
theorem toLaurent_meridian :
    toLaurent A (threaded A detForm (0, 1)
      + algebraMap R (symmetricSubalgebra A detForm) ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) = 0 := by
  rw [map_add, toLaurent_algebraMap, toLaurent_threaded]
  have h1 : ((-1 : Rˣ) ^ (1 : ℤ) * A ^ (-((0 : ℤ) * 1)) : Rˣ) = -1 := by simp
  have h2 : (A ^ (-((2 : ℤ) * 1)) : Rˣ) = A⁻¹ ^ 2 := by
    rw [mul_one, zpow_neg, zpow_ofNat, inv_pow]
  have h3 : (A ^ ((2 : ℤ) * 1) : Rˣ) = A ^ 2 := by
    rw [mul_one, zpow_ofNat]
  rw [h1, h2, h3, add_zero, sub_zero]
  simp only [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val]
  module

/-- In the Laurent model `a₁` satisfies the relation of the twisted longitude of the solid torus:
`(1, 1)_T a₁ = -A⁻³ (1, 0)_T a₁`. -/
theorem toLaurent_twist :
    toLaurent A (threaded A detForm (1, 1)
      + (((A⁻¹ : Rˣ) : R) ^ 3) • threaded A detForm (1, 0)) = 0 := by
  rw [map_add, map_smul, toLaurent_threaded, toLaurent_threaded]
  have h1 : ((-1 : Rˣ) ^ (1 : ℤ) * A ^ (-((1 : ℤ) * 1)) : Rˣ) = -A⁻¹ := by simp
  have h2 : (A ^ (-((2 : ℤ) * 1)) : Rˣ) = A⁻¹ ^ 2 := by
    rw [mul_one, zpow_neg, zpow_ofNat, inv_pow]
  have h3 : ((-1 : Rˣ) ^ (0 : ℤ) * A ^ (-((1 : ℤ) * 0)) : Rˣ) = 1 := by simp
  have h4 : (A ^ (-((2 : ℤ) * 0)) : Rˣ) = 1 := by simp
  have h5 : (A ^ ((2 : ℤ) * 0) : Rˣ) = 1 := by simp
  rw [h1, h2, h3, h4, h5, sub_self, anti_zero]
  simp only [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val, smul_zero, add_zero, one_smul]
  module

/-- Integer powers of the negative of a unit. -/
theorem neg_unit_zpow (u : Rˣ) (q : ℤ) : (-u) ^ q = (-1) ^ q * u ^ q := by
  rw [← neg_one_mul, mul_zpow]

/-- The image of `(0, q)_T` in the Laurent model: `((-A²) ^ q + (-A⁻²) ^ q) a₁`. -/
theorem toLaurent_threaded_zero (q : ℤ) :
    toLaurent A (threaded A detForm (0, q))
      = ((((-A ^ 2) ^ q : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ q : Rˣ) : R)) • anti 1 := by
  have h1 : (-A ^ 2) ^ q = (-1) ^ q * A ^ (-(0 * q)) * A ^ (2 * q) := by
    rw [neg_unit_zpow, zero_mul, neg_zero, zpow_zero, mul_one, ← zpow_natCast, ← zpow_mul]
    rfl
  have h2 : (-A⁻¹ ^ 2) ^ q = (-1) ^ q * A ^ (-(0 * q)) * A ^ (-(2 * q)) := by
    rw [neg_unit_zpow, zero_mul, neg_zero, zpow_zero, mul_one, inv_pow, inv_zpow, ← zpow_natCast,
      ← zpow_mul, zpow_neg]
    rfl
  rw [toLaurent_threaded, h1, h2, add_zero, sub_zero]
  simp only [Units.val_mul, smul_smul, ← add_smul]
  congr 1
  ring

/-- The image of `(1, q)_T` in the Laurent model: `(-A⁻³) ^ q a₂`. -/
theorem toLaurent_threaded_one (q : ℤ) :
    toLaurent A (threaded A detForm (1, q)) = (((-A⁻¹ ^ 3) ^ q : Rˣ) : R) • anti 2 := by
  have h1 : (-A⁻¹ ^ 3) ^ q = (-1) ^ q * A ^ (-(1 * q)) * A ^ (-(2 * q)) := by
    rw [neg_unit_zpow, inv_pow, inv_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_neg, mul_assoc,
      ← zpow_add]
    congr 2
    push_cast
    ring
  rw [toLaurent_threaded, h1, sub_self, anti_zero, smul_zero, add_zero, smul_smul,
    ← Units.val_mul]
  rfl

/-- The image of the longitude `(1, 0)_T` in the Laurent model is `a₂`. -/
theorem toLaurent_longitude : toLaurent A (threaded A detForm (1, 0)) = anti 2 := by
  rw [toLaurent_threaded_one, zpow_zero, Units.val_one, one_smul]

/-- `(1, 0)_T` acts on the Laurent model by `f ↦ (m ↦ f (m - 1) + f (m + 1))`. -/
theorem rep_longitude_apply (f : ℤ →₀ R) (m : ℤ) :
    rep A (threaded A detForm (1, 0) : QuantumTorus R A detForm) f m = f (m - 1) + f (m + 1) := by
  have h : (Finsupp.lapply m : (ℤ →₀ R) →ₗ[R] R) ∘ₗ
        rep A (threaded A detForm (1, 0) : QuantumTorus R A detForm)
      = Finsupp.lapply (m - 1) + Finsupp.lapply (m + 1) := by
    apply Finsupp.lhom_ext
    intro n r
    have e1 : (n + 1 = m) = (n = m - 1) := by
      apply propext; constructor <;> intro h <;> linarith
    have e2 : (n + -1 = m) = (n = m + 1) := by
      apply propext; constructor <;> intro h <;> linarith
    have w1 : weight A ((1 : ℤ), (0 : ℤ)) n = 1 := by simp [weight]
    have w2 : weight A (-(1 : ℤ), -(0 : ℤ)) n = 1 := by simp [weight]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lapply_apply, coe_threaded,
      map_add, rep_e, op_single, Finsupp.single_apply, Prod.neg_mk, w1, w2,
      Units.val_one, one_mul, e1, e2]
  exact congrArg (fun g => g f) h

/-- A family of Laurent polynomials indexed by `ℕ` whose `n`-th member has leading term
`l ^ (n + 1)` is linearly independent. -/
theorem linearIndependent_of_leading (v : ℕ → ℤ →₀ R) (h1 : ∀ n : ℕ, v n ((n : ℤ) + 1) = 1)
    (h0 : ∀ (n : ℕ) (m : ℤ), (n : ℤ) + 1 < m → v n m = 0) : LinearIndependent R v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hne
  obtain ⟨i₀, hi₀, hgi₀⟩ : ∃ i ∈ s, g i ≠ 0 := by
    by_contra hall
    exact hne fun i hi => by_contra fun hgi => hall ⟨i, hi, hgi⟩
  have htne : (s.filter fun i => g i ≠ 0).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hgi₀⟩⟩
  have hN := Finset.max'_mem _ htne
  have hNs := (Finset.mem_filter.mp hN).1
  have hgN := (Finset.mem_filter.mp hN).2
  have h := congrArg
    (fun f : ℤ →₀ R => f ((((s.filter fun i => g i ≠ 0).max' htne : ℕ) : ℤ) + 1)) hg
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single ((s.filter fun i => g i ≠ 0).max' htne)] at h
  · rw [h1, mul_one] at h
    exact hgN h
  · intro i his hiN
    by_cases hgi : g i = 0
    · rw [hgi, zero_mul]
    · have hit : i ∈ s.filter fun i => g i ≠ 0 := Finset.mem_filter.mpr ⟨his, hgi⟩
      have hle := Finset.le_max' _ i hit
      have hlt : i < (s.filter fun i => g i ≠ 0).max' htne := lt_of_le_of_ne hle hiN
      rw [h0 i _ (by exact_mod_cast Nat.succ_lt_succ hlt), mul_zero]
  · intro h'
    exact absurd hNs h'

/-- The vectors `(1, 0)_T ^ n a₁` of the Laurent model are linearly independent. -/
theorem linearIndependent_toLaurent_pow :
    LinearIndependent R fun n : ℕ => toLaurent A (threaded A detForm (1, 0) ^ n) := by
  have key : ∀ n : ℕ, toLaurent A (threaded A detForm (1, 0) ^ n) ((n : ℤ) + 1) = 1 ∧
      ∀ m : ℤ, (n : ℤ) + 1 < m → toLaurent A (threaded A detForm (1, 0) ^ n) m = 0 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, toLaurent_one]
      constructor
      · simp [anti]
      · intro m hm
        have h1 : (1 : ℤ) ≠ m := by omega
        have h2 : (-1 : ℤ) ≠ m := by omega
        simp [anti, h1, h2]
    | succ n ih =>
      rw [pow_succ', toLaurent_mul]
      constructor
      · rw [rep_longitude_apply]
        have e1 : ((n + 1 : ℕ) : ℤ) + 1 - 1 = (n : ℤ) + 1 := by push_cast; ring
        rw [e1, ih.1, ih.2 _ (by push_cast; omega), add_zero]
      · intro m hm
        rw [rep_longitude_apply, ih.2 _ (by push_cast at hm; omega),
          ih.2 _ (by push_cast at hm; omega), add_zero]
  exact linearIndependent_of_leading _ (fun n => (key n).1) (fun n => (key n).2)

end LaurentModel

end Skein

/-!
### Pushing the quantum torus forward along a map of lattices

For a map `φ : Λ → Λ` the `R`-linear map `e a ↦ e (φ a)` of the quantum torus.  If `φ` is odd it
commutes with the involution `σ` and so preserves the `σ`-fixed subalgebra; if `φ` is additive and
reverses the form `ω` it reverses products.

Main definitions:

* `Skein.QuantumTorus.mapLattice q ω φ`: the linear map `e a ↦ e (φ a)`.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] (q : Rˣ) {Λ : Type*} [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ)

/-- The `R`-linear map of the quantum torus that sends the basis vector `e a` to `e (φ a)`, for
an arbitrary map `φ` of the lattice. -/
noncomputable def mapLattice (φ : Λ → Λ) : QuantumTorus R q ω →ₗ[R] QuantumTorus R q ω :=
  (basis q ω).constr R fun a => e q ω (φ a)

/-- `mapLattice φ` sends `e a` to `e (φ a)`. -/
theorem mapLattice_e (φ : Λ → Λ) (a : Λ) : mapLattice q ω φ (e q ω a) = e q ω (φ a) := by
  rw [mapLattice, ← basis_apply, Module.Basis.constr_basis]

/-- `mapLattice φ` fixes the unit when `φ 0 = 0`. -/
theorem mapLattice_one (φ : Λ → Λ) (h0 : φ 0 = 0) : mapLattice q ω φ 1 = 1 := by
  rw [← e_zero (q := q) (ω := ω), mapLattice_e, h0]

/-- For an odd map `φ`, `mapLattice φ` commutes with the involution `σ`. -/
theorem sigma_mapLattice (φ : Λ → Λ) (hφ : ∀ a, φ (-a) = -φ a) (x : QuantumTorus R q ω) :
    sigma q ω (mapLattice q ω φ x) = mapLattice q ω φ (sigma q ω x) := by
  have h : (sigma q ω).toLinearMap ∘ₗ mapLattice q ω φ
      = mapLattice q ω φ ∘ₗ (sigma q ω).toLinearMap := by
    apply linearMap_ext
    intro a
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, mapLattice_e, sigma_e, hφ]
  exact congrArg (fun f => f x) h

/-- For an odd map `φ`, `mapLattice φ` preserves the `σ`-fixed subalgebra. -/
theorem mapLattice_mem_symmetricSubalgebra (φ : Λ → Λ) (hφ : ∀ a, φ (-a) = -φ a)
    {x : QuantumTorus R q ω} (hx : x ∈ symmetricSubalgebra q ω) :
    mapLattice q ω φ x ∈ symmetricSubalgebra q ω := by
  rw [mem_symmetricSubalgebra] at hx ⊢
  rw [sigma_mapLattice q ω φ hφ, hx]

/-- `mapLattice φ` sends the symmetric element `e a + e (-a)` to `e (φ a) + e (-φ a)`, for odd
`φ`. -/
theorem mapLattice_threaded (φ : Λ → Λ) (hφ : ∀ a, φ (-a) = -φ a) (a : Λ) :
    mapLattice q ω φ (threaded q ω a) = threaded q ω (φ a) := by
  rw [coe_threaded, map_add, mapLattice_e, mapLattice_e, hφ, coe_threaded]

/-- If `φ` is additive and reverses the form, `mapLattice φ` reverses products. -/
theorem mapLattice_mul_rev (φ : Λ →+ Λ) (hφ : ∀ a b, ω (φ b) (φ a) = ω a b)
    (x y : QuantumTorus R q ω) :
    mapLattice q ω φ (x * y) = mapLattice q ω φ y * mapLattice q ω φ x := by
  have h : mapLattice q ω φ
      = (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (mapOp (q := q) φ hφ).toLinearMap := by
    apply linearMap_ext
    intro a
    simp [mapLattice_e, mapOp_e]
  simp only [h, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, LinearEquiv.coe_coe,
    MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_mul]

end QuantumTorus

end Skein
