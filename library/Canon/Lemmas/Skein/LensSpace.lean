import Canon.Skein.LensSpace
import Canon.Lemmas.Skein.SolidTorus
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Lemmas on the skein module of a lens space

The tensor product presentation of the skein module of the lens space `L(p, q)` glued by a matrix
`(a p; b q)`: the gluing map of the skein algebra of the torus and the relations it carries over,
the spanning theorem of Hoste and Przytycki in the form of Frohman and Gelca, the case `p = 1`
of the three-sphere, where the module has dimension one, the theorem of Hoste and Przytycki for
a generic parameter (dimension `p / 2 + 1`), and the projective space `L(2, 1)`.
-/

/-!
### Lemmas on the tensor product presentation of the skein module of a lens space

The relations identify `(m, n)_T` acting on the first factor with `(a m + p n, b m + q n)_T`
acting on the second; by linearity a general element `k` of the skein algebra of the torus acting
on the first factor is identified with `g k` acting on the second, where `g` is the linear map
`(m, n)_T ↦ (a m + p n, b m + q n)_T`, which reverses products when the determinant is `-1`.
Every class is of the form `1 ⊗ k`; the relations of the first solid torus, carried over by `g`,
say that `(p, q)_T` acts on these classes as `-(A² + A⁻²)` and that `(a + p, b + q)_T` acts as
`-A⁻³` times `(a, b)_T`.

Main definitions:

* `Skein.torusGluing R A a b p q`: the linear map `(m, n)_T ↦ (a m + p n, b m + q n)_T`.
* `Skein.lensClass R A a b p q`: the linear map `k ↦ 1 ⊗ k`.
-/

namespace Skein

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ) (a b p q : ℤ)

/-- The map of the lattice `ℤ × ℤ` given by the matrix `(a p; b q)` acting on columns:
`(m, n) ↦ (a m + p n, b m + q n)`. -/
def gluingLattice (x : ℤ × ℤ) : ℤ × ℤ :=
  (a * x.1 + p * x.2, b * x.1 + q * x.2)

/-- The linear map of the `σ`-fixed subalgebra of the rank-two quantum torus induced by the matrix
`(a p; b q)`: it sends `(m, n)_T` to `(a m + p n, b m + q n)_T`. -/
noncomputable def torusGluing :
    symmetricSubalgebra A detForm →ₗ[R] symmetricSubalgebra A detForm :=
  (mapLattice A detForm (gluingLattice a b p q)).restrict
    (p := Subalgebra.toSubmodule (symmetricSubalgebra A detForm))
    (q := Subalgebra.toSubmodule (symmetricSubalgebra A detForm))
    (fun _ hx => mapLattice_mem_symmetricSubalgebra A detForm _
      (fun x => by simp only [gluingLattice, Prod.fst_neg, Prod.snd_neg, mul_neg, Prod.neg_mk,
        neg_add]) hx)

/-- The gluing map sends `(m, n)_T` to `(a m + p n, b m + q n)_T`. -/
theorem torusGluing_threaded (m n : ℤ) :
    torusGluing R A a b p q (threaded A detForm (m, n))
      = threaded A detForm (a * m + p * n, b * m + q * n) := by
  apply Subtype.ext
  exact mapLattice_threaded A detForm (gluingLattice a b p q)
    (fun x => by simp only [gluingLattice, Prod.fst_neg, Prod.snd_neg, mul_neg, Prod.neg_mk,
      neg_add]) (m, n)

/-- The gluing map fixes the unit. -/
theorem torusGluing_one : torusGluing R A a b p q 1 = 1 := by
  apply Subtype.ext
  exact mapLattice_one A detForm (gluingLattice a b p q) (by simp [gluingLattice])

/-- The gluing map fixes the scalars. -/
theorem torusGluing_algebraMap (r : R) :
    torusGluing R A a b p q (algebraMap R _ r) = algebraMap R _ r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, torusGluing_one]

/-- The class `1 ⊗ k` in the skein module of the lens space of an element `k` of the skein algebra
of the torus, pushed into the second solid torus; an `R`-linear map. -/
noncomputable def lensClass : symmetricSubalgebra A detForm →ₗ[R] LensSkein R A a b p q :=
  (LensSkein.mk R A a b p q).comp
    ((TensorProduct.mk R (SolidTorusSkein R A) (SolidTorusSkein R A) (solidTorusClass R A 1)).comp
      (solidTorusClass R A))

/-- `lensClass k` is the class of the tensor `1 ⊗ k`. -/
theorem lensClass_apply (k : symmetricSubalgebra A detForm) :
    lensClass R A a b p q k
      = LensSkein.mk R A a b p q (solidTorusClass R A 1 ⊗ₜ[R] solidTorusClass R A k) := rfl

/-- `corePow k` is the class `1 ⊗ (1, 0)_T ^ k`. -/
theorem corePow_eq_lensClass (k : ℕ) :
    LensSkein.corePow R A a b p q k = lensClass R A a b p q (threaded A detForm (1, 0) ^ k) := rfl

/-- Two tensors have the same class in the skein module of the lens space exactly when their
difference lies in the span of the relations. -/
theorem lensMk_eq_iff {t t' : SolidTorusSkein R A ⊗[R] SolidTorusSkein R A} :
    LensSkein.mk R A a b p q t = LensSkein.mk R A a b p q t' ↔
      t - t' ∈ lensRelations R A a b p q :=
  Submodule.Quotient.eq (lensRelations R A a b p q)

/-- Every element of the skein module of the lens space is the class of a tensor. -/
theorem lensMk_surjective : Function.Surjective (LensSkein.mk R A a b p q) :=
  Submodule.Quotient.mk_surjective (lensRelations R A a b p q)

/-- The defining relation of the tensor product:
`((m, n)_T • x) ⊗ y = x ⊗ ((a m + p n, b m + q n)_T • y)`. -/
theorem lens_balanced_threaded (m n : ℤ) (x y : SolidTorusSkein R A) :
    LensSkein.mk R A a b p q ((threaded A detForm (m, n) • x) ⊗ₜ[R] y)
      = LensSkein.mk R A a b p q
          (x ⊗ₜ[R] (threaded A detForm (a * m + p * n, b * m + q * n) • y)) :=
  (lensMk_eq_iff R A a b p q).mpr (Submodule.subset_span ⟨m, n, x, y, rfl⟩)

/-- The tensor product is balanced over the skein algebra of the torus:
`(k • x) ⊗ y = x ⊗ (g k • y)` for every `k`, where `g` is the gluing map. -/
theorem lens_balanced (k : symmetricSubalgebra A detForm) (x y : SolidTorusSkein R A) :
    LensSkein.mk R A a b p q ((k • x) ⊗ₜ[R] y)
      = LensSkein.mk R A a b p q (x ⊗ₜ[R] (torusGluing R A a b p q k • y)) := by
  have h : LensSkein.mk R A a b p q ∘ₗ
        (TensorProduct.mk R (SolidTorusSkein R A) (SolidTorusSkein R A)).flip y ∘ₗ
        (LinearMap.toSpanSingleton (symmetricSubalgebra A detForm) (SolidTorusSkein R A)
          x).restrictScalars R
      = LensSkein.mk R A a b p q ∘ₗ
        TensorProduct.mk R (SolidTorusSkein R A) (SolidTorusSkein R A) x ∘ₗ
        (LinearMap.toSpanSingleton (symmetricSubalgebra A detForm) (SolidTorusSkein R A)
          y).restrictScalars R ∘ₗ torusGluing R A a b p q := by
    apply LinearMap.ext_on (span_threaded_pair R A)
    rintro k (rfl | ⟨z, rfl⟩)
    · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        torusGluing_one, one_smul]
    · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      rw [show z = (z.1, z.2) from rfl, torusGluing_threaded]
      exact lens_balanced_threaded R A a b p q z.1 z.2 x y
  exact congrArg (fun f => f k) h

/-- A pure tensor of two classes is the class `1 ⊗ (g k * k')`. -/
theorem mk_tmul_eq_lensClass (k k' : symmetricSubalgebra A detForm) :
    LensSkein.mk R A a b p q (solidTorusClass R A k ⊗ₜ[R] solidTorusClass R A k')
      = lensClass R A a b p q (torusGluing R A a b p q k * k') := by
  have h : solidTorusClass R A k = k • solidTorusClass R A 1 := by
    rw [← solidTorusClass_mul, mul_one]
  rw [h, lens_balanced, ← solidTorusClass_mul, lensClass_apply]

/-- Every element of the skein module of the lens space is of the form `1 ⊗ k`. -/
theorem lensClass_surjective : Function.Surjective (lensClass R A a b p q) := by
  intro w
  obtain ⟨t, rfl⟩ := lensMk_surjective R A a b p q w
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul x y =>
    obtain ⟨k, rfl⟩ := solidTorusClass_surjective R A x
    obtain ⟨k', rfl⟩ := solidTorusClass_surjective R A y
    exact ⟨torusGluing R A a b p q k * k', (mk_tmul_eq_lensClass R A a b p q k k').symm⟩
  | add x y hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨k', hk'⟩ := hy
    exact ⟨k + k', by rw [map_add, hk, hk', map_add]⟩

/-- The relations of the first solid torus, seen from the second: for `j` in the left ideal of
the solid torus, `1 ⊗ (g j * k) = 0`. -/
theorem lensClass_gluing_mul_eq_zero {j : symmetricSubalgebra A detForm}
    (hj : j ∈ solidTorusIdeal R A) (k : symmetricSubalgebra A detForm) :
    lensClass R A a b p q (torusGluing R A a b p q j * k) = 0 := by
  rw [← mk_tmul_eq_lensClass]
  have : solidTorusClass R A j = 0 := by
    have := solidTorusClass_mul_mem R A 1 hj
    rwa [one_mul] at this
  rw [this, zero_tmul, map_zero]

/-- In the lens space the curve `(p, q)_T` bounds a disc: `1 ⊗ ((p, q)_T * k)` is `-(A² + A⁻²)`
times `1 ⊗ k`. -/
theorem lensClass_meridian_mul (k : symmetricSubalgebra A detForm) :
    lensClass R A a b p q (threaded A detForm (p, q) * k)
      = (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • lensClass R A a b p q k := by
  have h := lensClass_gluing_mul_eq_zero R A a b p q (j := threaded A detForm (0, 1)
    + algebraMap R (symmetricSubalgebra A detForm) ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))
    (Submodule.subset_span (by simp)) k
  rw [map_add, torusGluing_threaded, torusGluing_algebraMap, add_mul, map_add,
    ← Algebra.smul_def, map_smul] at h
  rw [neg_smul, ← add_eq_zero_iff_eq_neg]
  simpa using h

/-- In the lens space the curve `(a + p, b + q)_T` is the curve `(a, b)_T` with one twist:
`1 ⊗ ((a + p, b + q)_T * k)` is `-A⁻³` times `1 ⊗ ((a, b)_T * k)`. -/
theorem lensClass_twist_mul (k : symmetricSubalgebra A detForm) :
    lensClass R A a b p q (threaded A detForm (a + p, b + q) * k)
      = (-(((A⁻¹ : Rˣ) : R) ^ 3)) • lensClass R A a b p q (threaded A detForm (a, b) * k) := by
  have h := lensClass_gluing_mul_eq_zero R A a b p q (j := threaded A detForm (1, 1)
    + (((A⁻¹ : Rˣ) : R) ^ 3) • threaded A detForm (1, 0))
    (Submodule.subset_span (by simp)) k
  rw [map_add, map_smul, torusGluing_threaded, torusGluing_threaded, add_mul,
    smul_mul_assoc, map_add, map_smul] at h
  rw [neg_smul, ← add_eq_zero_iff_eq_neg]
  simpa using h

/-- The gluing map of the lattice is additive. -/
def gluingLatticeHom : ℤ × ℤ →+ ℤ × ℤ where
  toFun := gluingLattice a b p q
  map_zero' := by simp [gluingLattice]
  map_add' x y := by
    simp only [gluingLattice, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    congr 1 <;> ring

/-- A gluing matrix of determinant `-1` reverses the determinant form. -/
theorem detForm_gluingLattice (hdet : a * q - b * p = -1) (x y : ℤ × ℤ) :
    detForm (gluingLattice a b p q y) (gluingLattice a b p q x) = detForm x y := by
  show (a * y.1 + p * y.2) * (b * x.1 + q * x.2) - (b * y.1 + q * y.2) * (a * x.1 + p * x.2)
    = x.1 * y.2 - x.2 * y.1
  linear_combination (y.1 * x.2 - y.2 * x.1) * hdet

/-- For a gluing matrix of determinant `-1` the gluing map reverses products: it makes a left
module over the skein algebra of the torus into a right module. -/
theorem torusGluing_mul (hdet : a * q - b * p = -1) (k k' : symmetricSubalgebra A detForm) :
    torusGluing R A a b p q (k * k')
      = torusGluing R A a b p q k' * torusGluing R A a b p q k := by
  apply Subtype.ext
  exact mapLattice_mul_rev A detForm (gluingLatticeHom a b p q)
    (detForm_gluingLattice a b p q hdet) k k'

/-- The universal property of the skein module of the lens space: a bilinear map on the two
solid torus modules that is balanced on the curves `(m, n)_T` factors through exactly one linear
map. -/
theorem existsUnique_lens_lift {N : Type*} [AddCommGroup N] [Module R N]
    (β : SolidTorusSkein R A →ₗ[R] SolidTorusSkein R A →ₗ[R] N)
    (hβ : ∀ (m n : ℤ) (x y : SolidTorusSkein R A),
      β (threaded A detForm (m, n) • x) y
        = β x (threaded A detForm (a * m + p * n, b * m + q * n) • y)) :
    ∃! f : LensSkein R A a b p q →ₗ[R] N,
      ∀ x y, f (LensSkein.mk R A a b p q (x ⊗ₜ[R] y)) = β x y := by
  have hle : lensRelations R A a b p q ≤ LinearMap.ker (TensorProduct.lift β) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, n, x, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, hβ, sub_self]
  let F : LensSkein R A a b p q →ₗ[R] N := (lensRelations R A a b p q).liftQ _ hle
  have hF : ∀ t, F (LensSkein.mk R A a b p q t) = TensorProduct.lift β t := fun t => rfl
  refine ⟨F, fun x y => by rw [hF, TensorProduct.lift.tmul], ?_⟩
  intro f hf
  apply LinearMap.ext
  intro w
  obtain ⟨t, rfl⟩ := lensMk_surjective R A a b p q w
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y => rw [hf, hF, TensorProduct.lift.tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The classes `1 ⊗ αᵏ`, `k : ℕ`, span the skein module of the lens space. -/
theorem span_range_corePow :
    Submodule.span R (Set.range (LensSkein.corePow R A a b p q)) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  obtain ⟨k, rfl⟩ := lensClass_surjective R A a b p q w
  have hk : solidTorusClass R A k ∈ Submodule.span R
      (Set.range fun n : ℕ => solidTorusClass R A (threaded A detForm (1, 0) ^ n)) := by
    rw [span_solidTorusClass_pow]
    trivial
  have hle : Submodule.span R
      (Set.range fun n : ℕ => solidTorusClass R A (threaded A detForm (1, 0) ^ n))
      ≤ (Submodule.span R (Set.range (LensSkein.corePow R A a b p q))).comap
          ((LensSkein.mk R A a b p q).comp
            (TensorProduct.mk R (SolidTorusSkein R A) (SolidTorusSkein R A)
              (solidTorusClass R A 1))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨n, rfl⟩
  exact hle hk

end Skein

/-!
### The classes `1 ⊗ αᵏ` with `k ≤ p / 2` span the skein module of a lens space

The argument of Frohman and Gelca, Section 6, for the tensor product presentation of the skein
module of the lens space `L(p, q)` glued by a matrix `(a p; b q)` of determinant `-1`, over any
commutative ring.

Main results:

* `Skein.lensClass_shift`: their Lemma 4, moving `(a + j p, b + j q)_T` to
  `(a + (j + 1) p, b + (j + 1) q)_T` multiplies a class by `-A⁻³`.
* `Skein.lensClass_mem_of_small`: their Lemma 5.
* `Skein.lens_span_corePow`: the classes `1 ⊗ αᵏ`, `k ≤ p / 2`, span.
-/

namespace Skein

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ) (a b p q : ℤ)

/-- Frohman–Gelca, Lemma 4, in the form of a ratio: in the lens space, moving from
`(a + j p, b + j q)_T` to `(a + (j + 1) p, b + (j + 1) q)_T` multiplies by `-A⁻³`. -/
theorem lensClass_shift (hdet : a * q - b * p = -1) (k : symmetricSubalgebra A detForm) (j : ℤ) :
    lensClass R A a b p q (threaded A detForm (a + (j + 1) * p, b + (j + 1) * q) * k)
      = ((-A⁻¹ ^ 3 : Rˣ) : R) •
        lensClass R A a b p q (threaded A detForm (a + j * p, b + j * q) * k) := by
  refine three_term_ratio
    (fun j => lensClass R A a b p q (threaded A detForm (a + j * p, b + j * q) * k))
    A A⁻¹ (-A⁻¹ ^ 3) (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ?_ ?_ ?_ j
  · intro j
    have h := lensClass_meridian_mul R A a b p q (threaded A detForm (a + j * p, b + j * q) * k)
    rw [← mul_assoc, threaded_pair_mul] at h
    have e0 : p * (b + j * q) - q * (a + j * p) = 1 := by linear_combination (-1 : ℤ) * hdet
    have e1 : threaded A detForm (p + (a + j * p), q + (b + j * q))
        = threaded A detForm (a + (j + 1) * p, b + (j + 1) * q) := by
      congr 2 <;> ring
    have e2 : threaded A detForm (p - (a + j * p), q - (b + j * q))
        = threaded A detForm (a + (j - 1) * p, b + (j - 1) * q) := by
      rw [← threaded_pair_neg]; congr 2 <;> ring
    rw [e0, e1, e2, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul] at h
    simpa using h
  · have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
    simp only [Units.val_neg, Units.val_pow_eq_pow_val]
    linear_combination
      (((A⁻¹ : Rˣ) : R) ^ 5 - ((A⁻¹ : Rˣ) : R) * ((A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * h
  · have h := lensClass_twist_mul R A a b p q k
    simp only [Units.val_neg, Units.val_pow_eq_pow_val, one_mul, zero_mul, add_zero]
    exact h

/-- For every integer `x` and every positive integer `p` some translate `x + k p` has absolute
value at most `p / 2`. -/
theorem exists_small_translate (x : ℤ) (hp : 0 < p) : ∃ k : ℤ, 2 * (x + k * p).natAbs ≤ p := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  refine ⟨-(Int.bdiv x n), ?_⟩
  have h1 := Int.bmod_add_bdiv x n
  have h2 : x + -(Int.bdiv x n) * n = Int.bmod x n := by linarith
  rw [h2]
  have hn : 0 < n := by exact_mod_cast hp
  have h3 := @Int.le_bmod x n hn
  have h4 := @Int.bmod_lt x n hn
  omega

/-- Frohman–Gelca, Lemma 5: if a submodule `V` of the skein module of the lens space contains
`1 ⊗ 1` and the classes `1 ⊗ (r, s)_T` with `2 |r| ≤ p`, then it contains all the classes
`1 ⊗ (m a + k p, m b + k q)_T`. -/
theorem lensClass_mem_of_small (hdet : a * q - b * p = -1) (hp : 0 < p)
    (V : Submodule R (LensSkein R A a b p q)) (h1 : lensClass R A a b p q 1 ∈ V)
    (hV : ∀ r s : ℤ, 2 * r.natAbs ≤ p → lensClass R A a b p q (threaded A detForm (r, s)) ∈ V)
    (m : ℕ) : ∀ k : ℤ,
      lensClass R A a b p q (threaded A detForm (m * a + k * p, m * b + k * q)) ∈ V := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro k
    refine mem_of_three_term V
      (fun k => lensClass R A a b p q
        (threaded A detForm ((0 : ℕ) * a + k * p, (0 : ℕ) * b + k * q)))
      1 1 (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ?_ ?_ ?_ k
    · intro j
      have h := lensClass_meridian_mul R A a b p q (threaded A detForm (j * p, j * q))
      rw [threaded_pair_mul] at h
      have e0 : p * (j * q) - q * (j * p) = 0 := by ring
      have e1 : threaded A detForm (p + j * p, q + j * q)
          = threaded A detForm ((0 : ℕ) * a + (j + 1) * p, (0 : ℕ) * b + (j + 1) * q) := by
        congr 2 <;> push_cast <;> ring
      have e2 : threaded A detForm (p - j * p, q - j * q)
          = threaded A detForm ((0 : ℕ) * a + (j - 1) * p, (0 : ℕ) * b + (j - 1) * q) := by
        rw [← threaded_pair_neg]; congr 2 <;> push_cast <;> ring
      have e3 : threaded A detForm (j * p, j * q)
          = threaded A detForm ((0 : ℕ) * a + j * p, (0 : ℕ) * b + j * q) := by
        congr 2 <;> push_cast <;> ring
      rw [e0, e1, e2, e3, map_add, map_smul, map_smul] at h
      simpa using h
    · have := hV 0 0 (by simp; exact hp.le)
      simpa using this
    · have h := lensClass_meridian_mul R A a b p q 1
      rw [mul_one] at h
      simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
      rw [h]
      exact V.smul_mem _ h1
  | one =>
    intro k
    obtain ⟨k₀, hk₀⟩ := exists_small_translate p a hp
    have hr := lensClass_shift R A a b p q hdet 1
    have h0 := hV (a + k₀ * p) (b + k₀ * q) hk₀
    have := mem_of_ratio V
      (fun j => lensClass R A a b p q (threaded A detForm (a + j * p, b + j * q) * 1))
      (-A⁻¹ ^ 3) hr k₀ (by simpa using h0) k
    simpa using this
  | more m ih _ =>
    intro k
    obtain ⟨k₀, hk₀⟩ := exists_small_translate p ((m + 2 : ℕ) * a) hp
    have hr := lensClass_shift R A a b p q hdet
      (threaded A detForm ((m + 1 : ℕ) * a + k₀ * p, (m + 1 : ℕ) * b + k₀ * q))
    -- the product of `(a + j p, b + j q)_T` with `((m + 1) a + k₀ p, (m + 1) b + k₀ q)_T`
    have prod : ∀ j : ℤ, ∃ u v : Rˣ,
        lensClass R A a b p q (threaded A detForm (a + j * p, b + j * q) *
          threaded A detForm ((m + 1 : ℕ) * a + k₀ * p, (m + 1 : ℕ) * b + k₀ * q))
        = (u : R) • lensClass R A a b p q
              (threaded A detForm ((m + 2 : ℕ) * a + (k₀ + j) * p, (m + 2 : ℕ) * b + (k₀ + j) * q))
          + (v : R) • lensClass R A a b p q
              (threaded A detForm ((m : ℕ) * a + (k₀ - j) * p, (m : ℕ) * b + (k₀ - j) * q)) := by
      intro j
      refine ⟨A ^ ((a + j * p) * ((m + 1 : ℕ) * b + k₀ * q)
          - (b + j * q) * ((m + 1 : ℕ) * a + k₀ * p)),
        A ^ (-((a + j * p) * ((m + 1 : ℕ) * b + k₀ * q)
          - (b + j * q) * ((m + 1 : ℕ) * a + k₀ * p))), ?_⟩
      rw [threaded_pair_mul, map_add, map_smul, map_smul]
      have e1 : threaded A detForm
            (a + j * p + ((m + 1 : ℕ) * a + k₀ * p), b + j * q + ((m + 1 : ℕ) * b + k₀ * q))
          = threaded A detForm
            ((m + 2 : ℕ) * a + (k₀ + j) * p, (m + 2 : ℕ) * b + (k₀ + j) * q) := by
        congr 2 <;> push_cast <;> ring
      have e2 : threaded A detForm
            (a + j * p - ((m + 1 : ℕ) * a + k₀ * p), b + j * q - ((m + 1 : ℕ) * b + k₀ * q))
          = threaded A detForm ((m : ℕ) * a + (k₀ - j) * p, (m : ℕ) * b + (k₀ - j) * q) := by
        rw [← threaded_pair_neg]; congr 2 <;> push_cast <;> ring
      rw [e1, e2]
    -- the base point `j = 0` lies in `V`
    have base : lensClass R A a b p q (threaded A detForm (a + (0 : ℤ) * p, b + (0 : ℤ) * q) *
        threaded A detForm ((m + 1 : ℕ) * a + k₀ * p, (m + 1 : ℕ) * b + k₀ * q)) ∈ V := by
      obtain ⟨u, v, huv⟩ := prod 0
      rw [huv]
      refine V.add_mem (V.smul_mem _ ?_) (V.smul_mem _ ?_)
      · have := hV ((m + 2 : ℕ) * a + k₀ * p) ((m + 2 : ℕ) * b + k₀ * q) hk₀
        simpa using this
      · have := ih k₀
        simpa using this
    have all := mem_of_ratio V
      (fun j => lensClass R A a b p q (threaded A detForm (a + j * p, b + j * q) *
        threaded A detForm ((m + 1 : ℕ) * a + k₀ * p, (m + 1 : ℕ) * b + k₀ * q)))
      (-A⁻¹ ^ 3) hr 0 base (k - k₀)
    obtain ⟨u, v, huv⟩ := prod (k - k₀)
    rw [huv] at all
    have hm := ih (k₀ - (k - k₀))
    have h3 := V.sub_mem all (V.smul_mem (v : R) hm)
    rw [add_sub_cancel_right] at h3
    have h4 := V.smul_mem ((u⁻¹ : Rˣ) : R) h3
    rw [smul_smul, Units.inv_mul, one_smul] at h4
    have e : k₀ + (k - k₀) = k := by ring
    rw [e] at h4
    exact h4

/-- If a submodule `V` of the skein module of the lens space contains `1 ⊗ 1` and the classes
`1 ⊗ (r, s)_T` with `2 |r| ≤ p`, then it is everything. -/
theorem lens_eq_top_of_small (hdet : a * q - b * p = -1) (hp : 0 < p)
    (V : Submodule R (LensSkein R A a b p q)) (h1 : lensClass R A a b p q 1 ∈ V)
    (hV : ∀ r s : ℤ, 2 * r.natAbs ≤ p → lensClass R A a b p q (threaded A detForm (r, s)) ∈ V) :
    V = ⊤ := by
  have hall : ∀ r s : ℤ, lensClass R A a b p q (threaded A detForm (r, s)) ∈ V := by
    intro r s
    -- `(r, s) = m (a, b) + k (p, q)` with `m = -q r + p s`, `k = b r - a s`
    have key : ∀ (m k : ℤ), 0 ≤ m →
        lensClass R A a b p q (threaded A detForm (m * a + k * p, m * b + k * q)) ∈ V := by
      intro m k hm
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      exact lensClass_mem_of_small R A a b p q hdet hp V h1 hV n k
    have er : (-q * r + p * s) * a + (b * r - a * s) * p = r := by
      linear_combination (-r) * hdet
    have es : (-q * r + p * s) * b + (b * r - a * s) * q = s := by
      linear_combination (-s) * hdet
    rcases le_total 0 (-q * r + p * s) with hm | hm
    · have := key (-q * r + p * s) (b * r - a * s) hm
      rwa [er, es] at this
    · have := key (-(-q * r + p * s)) (-(b * r - a * s)) (by linarith)
      have er' : -(-q * r + p * s) * a + -(b * r - a * s) * p = -r := by linarith
      have es' : -(-q * r + p * s) * b + -(b * r - a * s) * q = -s := by linarith
      rwa [er', es', threaded_pair_neg] at this
  rw [eq_top_iff]
  rintro w -
  obtain ⟨x, rfl⟩ := lensClass_surjective R A a b p q w
  have hx : x ∈ Submodule.span R (insert (1 : symmetricSubalgebra A detForm)
      (Set.range fun x : ℤ × ℤ => threaded A detForm (x.1, x.2))) := by
    rw [span_threaded_pair]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨y, rfl⟩
    · exact h1
    · exact hall y.1 y.2
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact V.smul_mem _ hx

/-- For a gluing matrix `(a p; b q)` of determinant `-1` with `p > 0`, the classes `1 ⊗ αᵏ` with
`0 ≤ k ≤ p / 2` span the skein module of the lens space over the ground ring. -/
theorem lens_span_corePow (n : ℕ) (hn : 0 < n) (hdet : a * q - b * n = -1) :
    Submodule.span R (Set.range fun k : Fin (n / 2 + 1) => LensSkein.corePow R A a b n q k)
      = ⊤ := by
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  apply lens_eq_top_of_small R A a b n q hdet hn'
  · have h : lensClass R A a b n q 1
        = LensSkein.corePow R A a b n q ((0 : Fin (n / 2 + 1)) : ℕ) := by
      rw [corePow_eq_lensClass]
      simp
    rw [h]
    exact Submodule.subset_span ⟨0, rfl⟩
  · intro r s hr
    have hmem := solidTorusClass_mem_coreSpan R A r s
    -- the map `x ↦ 1 ⊗ x` from the solid torus to the lens space
    have hle : coreSpan R A r.natAbs
        ≤ (Submodule.span R (Set.range fun k : Fin (n / 2 + 1) =>
            LensSkein.corePow R A a b n q k)).comap
          ((LensSkein.mk R A a b n q).comp
            (TensorProduct.mk R (SolidTorusSkein R A) (SolidTorusSkein R A)
              (solidTorusClass R A 1))) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j < n / 2 + 1 := by
        have h1 : j ≤ r.natAbs := hj
        have h2 : (2 * r.natAbs : ℤ) ≤ n := by exact_mod_cast hr
        omega
      exact Submodule.subset_span ⟨⟨j, hj'⟩, rfl⟩
    exact hle hmem

end Skein

/-!
### The skein module of the three-sphere as a union of two solid tori

A gluing matrix `(a p; b q)` of determinant `-1` with `p = 1` is `(-r 1; 1 - r s  s)` with
`r = -a` and `s = q`; the lens space `L(1, q)` is the three-sphere.  The pairing of the Laurent
models of the two solid tori gives a linear functional on the tensor product presentation of its
skein module, the Kauffman bracket up to normalisation, and the skein module is free of rank one
on the empty link as soon as `2 (A⁴ - 1)` is invertible.

Main definitions:

* `Skein.sphereBracket R A r s`: the functional on `LensSkein R A (-r) (1 - r * s) 1 s`.

Main results:

* `Skein.sphereBracket_mk_tmul`: its values on tensors of classes.
* `Skein.sphere_span_corePow_zero`: the empty link spans.
* `Skein.finrank_lensSkein_sphere`: over a field in which `2 ≠ 0` and `A⁴ ≠ 1` the skein module
  of the three-sphere has dimension one.
-/

namespace Skein

open QuantumTorus LaurentModel TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ) (r s : ℤ)

/-- The relations of the tensor product over the skein algebra of the torus are killed by the
functional induced by the pairing. -/
theorem lensRelations_le_ker_sphereFunctional :
    lensRelations R A (-r) (1 - r * s) 1 s ≤ LinearMap.ker (sphereFunctional R A r s) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, n, x, y, rfl⟩
  rw [one_mul]
  exact sphereFunctional_threaded R A r s m n x y

/-- The Kauffman bracket of the three-sphere, up to normalisation: the linear functional on the
skein module of the lens space glued by the matrix `(-r 1; 1 - r s  s)` induced by the pairing of
the Laurent models of the two solid tori. -/
noncomputable def sphereBracket : LensSkein R A (-r) (1 - r * s) 1 s →ₗ[R] R :=
  (lensRelations R A (-r) (1 - r * s) 1 s).liftQ (sphereFunctional R A r s)
    (lensRelations_le_ker_sphereFunctional R A r s)

/-- The bracket of the class of a tensor of two classes is the pairing of their images in the
Laurent model. -/
theorem sphereBracket_mk_tmul (k k' : symmetricSubalgebra A detForm) :
    sphereBracket R A r s (LensSkein.mk R A (-r) (1 - r * s) 1 s
        (SolidTorusSkein.mk R A k ⊗ₜ[R] SolidTorusSkein.mk R A k'))
      = pairing A r s (toLaurent A k) (toLaurent A k') := rfl

/-- The bracket of the empty link is `2 (-1) ^ (r + s) A ^ (r + s - 2) (1 - A⁴)`. -/
theorem sphereBracket_corePow_zero :
    sphereBracket R A r s (LensSkein.corePow R A (-r) (1 - r * s) 1 s 0)
      = 2 * ((pairWeight A r s 1 1 : Rˣ) : R) * (1 - (A : R) ^ 4) := by
  rw [LensSkein.corePow, pow_zero, sphereBracket_mk_tmul, toLaurent_one, pairing_anti_eq]
  norm_num

/-- The empty link spans the skein module of the three-sphere. -/
theorem sphere_span_corePow_zero :
    Submodule.span R {LensSkein.corePow R A (-r) (1 - r * s) 1 s 0} = ⊤ := by
  have h := lens_span_corePow R A (-r) (1 - r * s) s 1 one_pos (by push_cast; ring)
  have h' : (Set.range fun k : Fin (1 / 2 + 1) =>
      LensSkein.corePow R A (-r) (1 - r * s) ((1 : ℕ) : ℤ) s k)
      = {LensSkein.corePow R A (-r) (1 - r * s) 1 s 0} := by
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      have hk : (k : ℕ) = 0 := by
        have := k.isLt
        omega
      show LensSkein.corePow R A (-r) (1 - r * s) ((1 : ℕ) : ℤ) s (k : ℕ) ∈ _
      rw [hk]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [h'] at h
  exact h

/-- Over a field in which `2 ≠ 0` and `A⁴ ≠ 1`, the skein module of the three-sphere, presented
as a union of two solid tori glued by any matrix `(-r 1; 1 - r s  s)`, has dimension one. -/
theorem finrank_lensSkein_sphere {F : Type*} [Field F] (A : Fˣ) (h2 : (2 : F) ≠ 0)
    (hA : (A : F) ^ 4 ≠ 1) (r s : ℤ) :
    Module.finrank F (LensSkein F A (-r) (1 - r * s) 1 s) = 1 := by
  have hne : LensSkein.corePow F A (-r) (1 - r * s) 1 s 0 ≠ 0 := by
    intro h0
    have h := sphereBracket_corePow_zero F A r s
    rw [h0, map_zero] at h
    have h3 : (1 : F) - (A : F) ^ 4 ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
    exact mul_ne_zero (mul_ne_zero h2 (Units.ne_zero _)) h3 h.symm
  refine finrank_eq_one _ hne ?_
  intro w
  have hw : w ∈ Submodule.span F {LensSkein.corePow F A (-r) (1 - r * s) 1 s 0} := by
    rw [sphere_span_corePow_zero]
    trivial
  exact Submodule.mem_span_singleton.mp hw

end Skein

/-!
### The skein module of a lens space has dimension `p / 2 + 1` for a generic parameter

For a gluing matrix `(a p; b q)` of determinant `-1` the pairings of the Laurent models of the two
solid tori with the kernels `LaurentModel.lensKernel A a b p q r` give linear functionals on the
tensor product presentation of the skein module of the lens space.  The functionals of index
`a t`, `0 ≤ 2 t ≤ p`, are diagonal on `p / 2 + 1` classes of tensors, with diagonal values
`u (1 - A ^ (4 m))` or `2 u (1 - A ^ (4 m))` for units `u` and `1 ≤ m ≤ p`.  With the spanning
theorem this gives the theorem of Hoste and Przytycki for a generic parameter: the classes
`1 ⊗ αᵏ`, `0 ≤ k ≤ p / 2`, form a basis.

Main definitions:

* `Skein.lensBracket R A hp hdet r`: the functionals on `LensSkein R A a b p q`.

Main results:

* `Skein.finrank_lensSkein`: over a field in which `2 ≠ 0` and `A ^ (4 m) ≠ 1` for `1 ≤ m ≤ p`
  the skein module of the lens space has dimension `p / 2 + 1`.
* `Skein.linearIndependent_lens_corePow`: the classes `1 ⊗ αᵏ`, `0 ≤ k ≤ p / 2`, are then
  linearly independent.
-/

namespace Skein

open QuantumTorus LaurentModel TensorProduct

section Bracket

variable (R : Type*) [CommRing R] (A : Rˣ) {a b p q : ℤ}

/-- The relations of the tensor product for a gluing matrix `(a p; b q)` of determinant `-1` are
killed by the functionals with kernels `lensKernel A a b p q r`. -/
theorem lensRelations_le_ker_lensKernel (hp : p ≠ 0) (hdet : a * q - b * p = -1) (r : ℤ) :
    lensRelations R A a b p q
      ≤ LinearMap.ker (kernelFunctional R A (lensKernel A a b p q r)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, n, x, y, rfl⟩
  exact kernelFunctional_threaded R A (lensKernel A a b p q r)
    (fun x => (a * x.1 + p * x.2, b * x.1 + q * x.2))
    (fun x => by simp only [Prod.fst_neg, Prod.snd_neg, mul_neg, Prod.neg_mk, neg_add])
    (lensKernel_mul_weight A hp hdet r) (m, n) x y

/-- The linear functionals on the skein module of the lens space glued by a matrix `(a p; b q)`
of determinant `-1`, one for each integer `r`, induced by the pairings of the Laurent models of
the two solid tori with the kernels `lensKernel A a b p q r`. -/
noncomputable def lensBracket (hp : p ≠ 0) (hdet : a * q - b * p = -1) (r : ℤ) :
    LensSkein R A a b p q →ₗ[R] R :=
  (lensRelations R A a b p q).liftQ (kernelFunctional R A (lensKernel A a b p q r))
    (lensRelations_le_ker_lensKernel R A hp hdet r)

/-- The functional on the class of a tensor of two classes. -/
theorem lensBracket_mk_tmul (hp : p ≠ 0) (hdet : a * q - b * p = -1) (r : ℤ)
    (k k' : symmetricSubalgebra A detForm) :
    lensBracket R A hp hdet r (LensSkein.mk R A a b p q
        (SolidTorusSkein.mk R A k ⊗ₜ[R] SolidTorusSkein.mk R A k'))
      = kernelPairing (lensKernel A a b p q r) (toLaurent A k) (toLaurent A k') := rfl

/-- The functional on the class of a tensor of two elements whose images in the Laurent model are
the antisymmetric vectors `aⱼ` and `aₖ`. -/
theorem lensBracket_mk_tmul_of_anti (hp : p ≠ 0) (hdet : a * q - b * p = -1) (r : ℤ)
    {x y : SolidTorusSkein R A} {j k : ℤ} (hx : solidTorusToLaurent R A x = anti j)
    (hy : solidTorusToLaurent R A y = anti k) :
    lensBracket R A hp hdet r (LensSkein.mk R A a b p q (x ⊗ₜ[R] y))
      = lensKernel A a b p q r j k - lensKernel A a b p q r j (-k)
        - lensKernel A a b p q r (-j) k + lensKernel A a b p q r (-j) (-k) := by
  rw [← kernelPairing_anti, ← hx, ← hy]
  rfl

end Bracket

/-- Vectors on which a family of linear functionals is diagonal, with diagonal values that are
not zero, are linearly independent. -/
theorem linearIndependent_of_diagonal {ι F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (G : ι → V →ₗ[F] F) (w : ι → V) (h0 : ∀ i j, i ≠ j → G i (w j) = 0)
    (h1 : ∀ i, G i (w i) ≠ 0) : LinearIndependent F w := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h := congrArg (G i) hc
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (h1 i)
  · intro j _ hj
    rw [map_smul, h0 i j (Ne.symm hj), smul_zero]
  · intro hi'
    exact absurd hi hi'

/-- The indices of the vectors `a_j ⊗ a_n` on which the functionals of index `a i`, `2 i ≤ n`, are
diagonal: `n` does not divide `j - i` nor `-j - i`, where `j = i'` for `i' ≠ 0` and `j = n` for
`i' = 0`, unless `i = i'`. -/
theorem not_dvd_of_ne {n i i' : ℕ} (hn : 0 < n) (hi : i ≤ n / 2) (hi' : i' ≤ n / 2) (h : i ≠ i') :
    ¬ (n : ℤ) ∣ (if i' = 0 then (n : ℤ) else (i' : ℤ)) - i ∧
      ¬ (n : ℤ) ∣ -(if i' = 0 then (n : ℤ) else (i' : ℤ)) - i := by
  by_cases h0 : i' = 0
  · rw [if_pos h0]
    have hi0 : 0 < i := by omega
    have key : ¬ (n : ℤ) ∣ (i : ℤ) := by
      intro hd
      have := Int.le_of_dvd (by exact_mod_cast hi0) hd
      omega
    constructor
    · intro hd
      apply key
      have h3 := Int.dvd_sub (dvd_refl (n : ℤ)) hd
      rwa [show (n : ℤ) - ((n : ℤ) - i) = i by ring] at h3
    · intro hd
      apply key
      have h3 := Int.dvd_add (dvd_refl (n : ℤ)) hd
      have h4 := Int.dvd_neg.mpr h3
      rwa [show -((n : ℤ) + (-(n : ℤ) - i)) = i by ring] at h4
  · rw [if_neg h0]
    constructor
    · intro hd
      have h3 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
      omega
    · intro hd
      have h4 := Int.dvd_neg.mpr hd
      rw [show -(-(i' : ℤ) - i) = (i' : ℤ) + i by ring] at h4
      have := Int.le_of_dvd (by omega) h4
      omega

/-- Over a field in which `2 ≠ 0` and `A ^ (4 m) ≠ 1` for `1 ≤ m ≤ p`, the skein module of the
lens space glued by a matrix `(a p; b q)` of determinant `-1` contains `p / 2 + 1` linearly
independent vectors. -/
theorem exists_linearIndependent_lensSkein {F : Type*} [Field F] (A : Fˣ) (a b q : ℤ) (n : ℕ)
    (hn : 0 < n) (hdet : a * q - b * n = -1) (h2 : (2 : F) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ n → (A : F) ^ (4 * m) ≠ 1) :
    ∃ w : Fin (n / 2 + 1) → LensSkein F A a b n q, LinearIndependent F w := by
  have hp : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : ∀ m : ℕ, 0 < m → m ≤ n → (1 : F) - ((A ^ (4 * (m : ℤ)) : Fˣ) : F) ≠ 0 := by
    intro m hm hmn
    rw [show (4 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val]
    exact sub_ne_zero.mpr (Ne.symm (hA m hm hmn))
  choose x hx using exists_solidTorusToLaurent_eq_anti F A
  refine ⟨fun i => LensSkein.mk F A a b n q
      (x (if (i : ℕ) = 0 then (n : ℤ) else ((i : ℕ) : ℤ)) ⊗ₜ[F] x (n : ℤ)),
    linearIndependent_of_diagonal
      (fun i : Fin (n / 2 + 1) => lensBracket F A hp hdet (a * ((i : ℕ) : ℤ))) _ ?_ ?_⟩
  · intro i i' hii'
    have hne : (i : ℕ) ≠ (i' : ℕ) := fun h => hii' (Fin.ext h)
    obtain ⟨hd1, hd2⟩ := not_dvd_of_ne hn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp i'.isLt)
      hne
    rw [lensBracket_mk_tmul_of_anti F A hp hdet _ (hx _) (hx _),
      lensKernel_eq_zero_of_not_dvd A hdet (dvd_refl _) hd1,
      lensKernel_eq_zero_of_not_dvd A hdet (Int.dvd_neg.mpr (dvd_refl _)) hd1,
      lensKernel_eq_zero_of_not_dvd A hdet (dvd_refl _) hd2,
      lensKernel_eq_zero_of_not_dvd A hdet (Int.dvd_neg.mpr (dvd_refl _)) hd2]
    ring
  · intro i
    rw [lensBracket_mk_tmul_of_anti F A hp hdet _ (hx _) (hx _)]
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos h0, h0, Nat.cast_zero, mul_zero]
      obtain ⟨u, hu⟩ := exists_lensKernel_zero_eq A a b q hp
      rw [hu]
      exact mul_ne_zero (mul_ne_zero h2 u.ne_zero) (hpow n hn le_rfl)
    · rw [if_neg h0]
      have hi := Nat.lt_succ_iff.mp i.isLt
      obtain ⟨u, c, hc, hu⟩ := exists_lensKernel_diag_eq A hdet (t := ((i : ℕ) : ℤ))
        (by omega) (by omega)
      rw [hu]
      have hc0 : c ≠ 0 := by
        rcases hc with rfl | rfl
        · exact one_ne_zero
        · exact h2
      exact mul_ne_zero (mul_ne_zero hc0 u.ne_zero) (hpow i (by omega) (by omega))

/-- The theorem of Hoste and Przytycki for a generic parameter, in the presentation of Frohman
and Gelca: over a field in which `2 ≠ 0` and `A ^ (4 m) ≠ 1` for `1 ≤ m ≤ p`, the skein module of
the lens space glued by a matrix `(a p; b q)` of determinant `-1` has dimension `p / 2 + 1`. -/
theorem finrank_lensSkein {F : Type*} [Field F] (A : Fˣ) (a b q : ℤ) (n : ℕ) (hn : 0 < n)
    (hdet : a * q - b * n = -1) (h2 : (2 : F) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ n → (A : F) ^ (4 * m) ≠ 1) :
    Module.finrank F (LensSkein F A a b n q) = n / 2 + 1 := by
  have hspan := lens_span_corePow F A a b q n hn hdet
  have : Module.Finite F (LensSkein F A a b n q) :=
    Module.finite_def.mpr (hspan ▸ Submodule.fg_span (Set.finite_range _))
  apply le_antisymm
  · have h := finrank_range_le_card (R := F)
      (fun k : Fin (n / 2 + 1) => LensSkein.corePow F A a b n q k)
    rw [Set.finrank, hspan, finrank_top, Fintype.card_fin] at h
    exact h
  · obtain ⟨w, hw⟩ := exists_linearIndependent_lensSkein A a b q n hn hdet h2 hA
    have h := hw.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h

/-- Under the same hypotheses the classes `1 ⊗ αᵏ`, `0 ≤ k ≤ p / 2`, which span the skein module
of the lens space, are linearly independent: they form a basis. -/
theorem linearIndependent_lens_corePow {F : Type*} [Field F] (A : Fˣ) (a b q : ℤ) (n : ℕ)
    (hn : 0 < n) (hdet : a * q - b * n = -1) (h2 : (2 : F) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ n → (A : F) ^ (4 * m) ≠ 1) :
    LinearIndependent F fun k : Fin (n / 2 + 1) => LensSkein.corePow F A a b n q k := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [lens_span_corePow F A a b q n hn hdet]
  · rw [Fintype.card_fin, finrank_lensSkein A a b q n hn hdet h2 hA]

end Skein

/-!
### The skein module of the projective space as a union of two solid tori

The projective space `L(2, 1)` is the union of two solid tori glued by the matrix `(1 2; 1 1)`.
The functionals `lensBracket` of index `0` and `1` separate the empty link from the core `α` of
the second solid torus: the module is free of rank two on `1 ⊗ 1` and `1 ⊗ α` as soon as
`2 (A⁴ - 1)` is invertible.  The relation `1 ⊗ (2, 1)_T = -(A² + A⁻²) (1 ⊗ 1)` gives the square
of the core.

Main results:

* `Skein.finrank_lensSkein_projective`: over a field in which `2 ≠ 0` and `A⁴ ≠ 1` the skein
  module of the projective space has dimension two.
* `Skein.projective_corePow_two`: `1 ⊗ α² = A³ (A + A⁻¹) (A² + A⁻²) (1 ⊗ 1)`.
-/

namespace Skein

open QuantumTorus LaurentModel TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The functional of index `0` on the empty link. -/
theorem projectiveBracket_zero_corePow_zero (hp : (2 : ℤ) ≠ 0) (hdet : (1 : ℤ) * 1 - 1 * 2 = -1) :
    lensBracket R A hp hdet 0 (LensSkein.corePow R A 1 1 2 1 0)
      = 2 * ((A : R) - ((A⁻¹ : Rˣ) : R)) := by
  rw [LensSkein.corePow, pow_zero, lensBracket_mk_tmul, toLaurent_one, kernelPairing_anti,
    lensKernel_of_eq A hp (t := 1) (by norm_num),
    lensKernel_of_eq A hp (t := 0) (by norm_num),
    lensKernel_of_eq A hp (t := 0) (by norm_num),
    lensKernel_of_eq A hp (t := -1) (by norm_num)]
  norm_num
  ring

/-- The functional of index `0` vanishes on the core of the second solid torus. -/
theorem projectiveBracket_zero_corePow_one (hp : (2 : ℤ) ≠ 0) (hdet : (1 : ℤ) * 1 - 1 * 2 = -1) :
    lensBracket R A hp hdet 0 (LensSkein.corePow R A 1 1 2 1 1) = 0 := by
  rw [LensSkein.corePow, pow_one, lensBracket_mk_tmul, toLaurent_one, toLaurent_longitude,
    kernelPairing_anti,
    lensKernel_of_not A (by norm_num), lensKernel_of_not A (by norm_num),
    lensKernel_of_not A (by norm_num), lensKernel_of_not A (by norm_num)]
  norm_num

/-- The functional of index `1` vanishes on the empty link. -/
theorem projectiveBracket_one_corePow_zero (hp : (2 : ℤ) ≠ 0) (hdet : (1 : ℤ) * 1 - 1 * 2 = -1) :
    lensBracket R A hp hdet 1 (LensSkein.corePow R A 1 1 2 1 0) = 0 := by
  rw [LensSkein.corePow, pow_zero, lensBracket_mk_tmul, toLaurent_one, kernelPairing_anti,
    lensKernel_of_not A (by norm_num), lensKernel_of_not A (by norm_num),
    lensKernel_of_not A (by norm_num), lensKernel_of_not A (by norm_num)]
  norm_num

/-- The functional of index `1` on the core of the second solid torus. -/
theorem projectiveBracket_one_corePow_one (hp : (2 : ℤ) ≠ 0) (hdet : (1 : ℤ) * 1 - 1 * 2 = -1) :
    lensBracket R A hp hdet 1 (LensSkein.corePow R A 1 1 2 1 1)
      = 2 * ((A : R) ^ 3 - ((A⁻¹ : Rˣ) : R)) := by
  rw [LensSkein.corePow, pow_one, lensBracket_mk_tmul, toLaurent_one, toLaurent_longitude,
    kernelPairing_anti,
    lensKernel_of_eq A hp (t := 1) (by norm_num),
    lensKernel_of_eq A hp (t := -1) (by norm_num),
    lensKernel_of_eq A hp (t := 0) (by norm_num),
    lensKernel_of_eq A hp (t := -2) (by norm_num)]
  norm_num
  ring

/-- The empty link and the core of the second solid torus span the skein module of the
projective space. -/
theorem projective_span_corePow :
    Submodule.span R {LensSkein.corePow R A 1 1 2 1 0, LensSkein.corePow R A 1 1 2 1 1} = ⊤ := by
  have h := lens_span_corePow R A 1 1 1 2 two_pos (by norm_num)
  rw [eq_top_iff, ← h]
  refine Submodule.span_mono ?_
  rintro _ ⟨k, rfl⟩
  have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
    have := k.isLt
    omega
  show LensSkein.corePow R A 1 1 ((2 : ℕ) : ℤ) 1 (k : ℕ) ∈ _
  rcases hk with hk | hk
  · rw [hk]
    exact Set.mem_insert _ _
  · rw [hk]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- Over a field in which `2 ≠ 0` and `A⁴ ≠ 1`, the empty link and the core of the second solid
torus are linearly independent in the skein module of the projective space. -/
theorem projective_linearIndependent_corePow {F : Type*} [Field F] (A : Fˣ) (h2 : (2 : F) ≠ 0)
    (hA : (A : F) ^ 4 ≠ 1) :
    LinearIndependent F
      ![LensSkein.corePow F A 1 1 2 1 0, LensSkein.corePow F A 1 1 2 1 1] := by
  have hp : (2 : ℤ) ≠ 0 := two_ne_zero
  have hdet : (1 : ℤ) * 1 - 1 * 2 = -1 := by norm_num
  have hAA : (A : F) * ((A⁻¹ : Fˣ) : F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : (A : F) - ((A⁻¹ : Fˣ) : F) ≠ 0 := by
    intro h
    apply hA
    have h' : (A : F) ^ 2 = 1 := by linear_combination (A : F) * h + hAA
    rw [show (A : F) ^ 4 = ((A : F) ^ 2) ^ 2 by ring, h', one_pow]
  have h3 : (A : F) ^ 3 - ((A⁻¹ : Fˣ) : F) ≠ 0 := by
    intro h
    apply hA
    linear_combination (A : F) * h + hAA
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e0 := congrArg (lensBracket F A hp hdet 0) hst
  have e1 := congrArg (lensBracket F A hp hdet 1) hst
  rw [map_add, map_smul, map_smul, map_zero, projectiveBracket_zero_corePow_zero,
    projectiveBracket_zero_corePow_one, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at e0
  rw [map_add, map_smul, map_smul, map_zero, projectiveBracket_one_corePow_zero,
    projectiveBracket_one_corePow_one, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at e1
  exact ⟨(mul_eq_zero.mp e0).resolve_right (mul_ne_zero h2 h1),
    (mul_eq_zero.mp e1).resolve_right (mul_ne_zero h2 h3)⟩

/-- Over a field in which `2 ≠ 0` and `A⁴ ≠ 1`, the skein module of the projective space
`L(2, 1)`, presented as the union of two solid tori glued by the matrix `(1 2; 1 1)`, has
dimension two. -/
theorem finrank_lensSkein_projective {F : Type*} [Field F] (A : Fˣ) (h2 : (2 : F) ≠ 0)
    (hA : (A : F) ^ 4 ≠ 1) : Module.finrank F (LensSkein F A 1 1 2 1) = 2 := by
  have hli := projective_linearIndependent_corePow A h2 hA
  have hsp : ⊤ ≤ Submodule.span F
      (Set.range ![LensSkein.corePow F A 1 1 2 1 0, LensSkein.corePow F A 1 1 2 1 1]) := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, projective_span_corePow]
  have h := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
  rw [h, Fintype.card_fin]

/-- In the skein module of the projective space `L(2, 1)`, glued by the matrix `(1 2; 1 1)`, two
parallel copies of the core of the second solid torus are `A³ (A + A⁻¹) (A² + A⁻²)` times the
empty link. -/
theorem projective_corePow_two :
    LensSkein.corePow R A 1 1 2 1 2
      = ((A : R) ^ 3 * ((A : R) + ((A⁻¹ : Rˣ) : R)) * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        LensSkein.corePow R A 1 1 2 1 0 := by
  have hAA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h := lens_balanced_threaded R A 1 1 2 1 0 1 (solidTorusClass R A 1) (solidTorusClass R A 1)
  have e1 : threaded A detForm ((0 : ℤ), (1 : ℤ)) • solidTorusClass R A 1
      = (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • solidTorusClass R A 1 := by
    rw [← solidTorusClass_mul, ← solidTorusClass_mul_meridian, one_mul, mul_one]
  have e2 : threaded A detForm ((1 : ℤ) * 0 + 2 * 1, (1 : ℤ) * 0 + 1 * 1) • solidTorusClass R A 1
      = (-(((A⁻¹ : Rˣ) : R) ^ 4)) • solidTorusClass R A (threaded A detForm (1, 0) ^ 2)
        + (((A⁻¹ : Rˣ) : R) ^ 4 + 1) • solidTorusClass R A 1 := by
    rw [← solidTorusClass_mul, mul_one, ← solidTorusClass_threaded_two_one]
    norm_num
  rw [e1, e2, ← TensorProduct.smul_tmul', TensorProduct.tmul_add, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, map_smul, map_add, map_smul, map_smul] at h
  have h0 : LensSkein.mk R A 1 1 2 1 (solidTorusClass R A 1 ⊗ₜ[R] solidTorusClass R A 1)
      = LensSkein.corePow R A 1 1 2 1 0 := by
    rw [LensSkein.corePow, pow_zero]
    rfl
  have h2 : LensSkein.mk R A 1 1 2 1
        (solidTorusClass R A 1 ⊗ₜ[R] solidTorusClass R A (threaded A detForm (1, 0) ^ 2))
      = LensSkein.corePow R A 1 1 2 1 2 := rfl
  rw [h0, h2] at h
  have h3 : LensSkein.corePow R A 1 1 2 1 2
      = ((A : R) ^ 4 * ((A⁻¹ : Rˣ) : R) ^ 4) • LensSkein.corePow R A 1 1 2 1 2 := by
    rw [← mul_pow, hAA, one_pow, one_smul]
  rw [h3]
  linear_combination (norm := module) ((A : R) ^ 4) • h
    + (((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 3 - (A : R) ^ 4) • (hAA • LensSkein.corePow R A 1 1 2 1 0)

end Skein
