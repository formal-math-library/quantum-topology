import Canon.Lemmas.TensorCat.PointedSimples
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# Pointed braided categories: twists, dimensions, sums over the simple objects, examples

For the pointed braided category `TensorCat.Pointed b` of a bicharacter `b` on an abelian group
`G` with values in a field `k`, and the automorphism `Pointed.autOfUnits t` of the identity
functor with scalars `t : G → kˣ`:

* `TensorCat.Pointed.isTwist_autOfUnits_iff`, `TensorCat.Pointed.isRibbon_autOfUnits_iff`:
  when the automorphism is a twist, a ribbon structure;
* `TensorCat.Pointed.ribbonScalarDim_autOfUnits`: the object of degree `g` has dimension
  `t(g) b(g, -g)`;
* `TensorCat.Pointed.finsum_simpleClass_autOfUnits`: a sum over the classes of simple objects
  of a function of the twist and the dimension is a sum over `G`;
* `TensorCat.Pointed.quadraticTwist b`: the quadratic form `q(g) = b(g, g)` is a ribbon
  structure for which every object has dimension `1`
  (`TensorCat.Pointed.isRibbon_quadraticTwist`, `TensorCat.Pointed.ribbonScalarDim_quadraticTwist`).

Then bicharacters with values `±1` and roots of unity:

* `TensorCat.Bicharacter.ofSign`: the bicharacter of a pairing of signs, with the three
  pairings `TensorCat.Pointed.superBicharacter` on `ℤ/2` (the two simple objects of super
  vector spaces), `TensorCat.Pointed.toricBicharacter` (the toric code) and
  `TensorCat.Pointed.threeFermionBicharacter` (the three-fermion theory) on `ℤ/2 × ℤ/2`;
* `TensorCat.Bicharacter.ofRootOfUnity`: the bicharacter `ζ^(xy)` on `ℤ/n` of an `n`-th root of
  unity, and the cube root of unity `TensorCat.Pointed.omega` in `ℂ`.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

section Ring

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category, the automorphism with scalars `t` is a twist exactly when
`t (x + y) = b(x, y) b(y, x) t x t y`. -/
theorem isTwist_autOfUnits_iff (t : G → Rˣ) :
    IsTwist (autOfUnits (b := b) t) ↔
      ∀ x y : G, t (x + y) = b.toFun x y * b.toFun y x * (t x * t y) := by
  constructor
  · intro h x y
    have := congrArg scalar (h ⟨x⟩ ⟨y⟩)
    apply Units.ext
    simpa [mul_assoc] using this
  · intro h X Y
    apply hom_ext
    simp [h X.deg Y.deg, mul_assoc]

/-- In the pointed category, the automorphism with scalars `t` is a ribbon structure exactly
when it is a twist and `t (-x) = t x`. -/
theorem isRibbon_autOfUnits_iff (t : G → Rˣ) :
    IsRibbon (autOfUnits (b := b) t) ↔
      IsTwist (autOfUnits (b := b) t) ∧ ∀ x : G, t (-x) = t x := by
  have hmate : ∀ {x y : Pointed b} (f : x ⟶ y), scalar (fᘁ) = scalar f := fun f => by
    simp [rightAdjointMate]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x
    have := congrArg scalar (h ⟨x⟩)
    rw [hmate] at this
    apply Units.ext
    simpa using this.symm
  · intro h X
    apply hom_ext
    rw [hmate]
    simp [h X.deg]

end Ring

section Field

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

/-- The dimension scalar of an object of the pointed category with respect to `θ`: the scalar
of `θ_x` times `b(x, -x)`. -/
theorem ribbonScalarDim_eq (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (x : Pointed b) :
    ribbonScalarDim k θ x = scalar (θ.hom.app x) * b.toFun x.deg (-x.deg) := by
  rw [ribbonScalarDim, endScalar_eq_scalar, scalar_ribbonDim]

/-- The dimension scalar of an object with respect to the automorphism with scalars `t`. -/
theorem ribbonScalarDim_autOfUnits (t : G → kˣ) (x : Pointed b) :
    ribbonScalarDim k (autOfUnits (b := b) t) x = t x.deg * b.toFun x.deg (-x.deg) := by
  rw [ribbonScalarDim_eq, scalar_autOfUnits_hom_app]

/-- A sum over the classes of simple objects of the pointed category of a function of the twist
and the dimension of the chosen representative, for the automorphism with scalars `t`, is the
sum over the group of its values at `t(g)` and `t(g) b(g, -g)`. -/
theorem finsum_simpleClass_autOfUnits [Fintype G] {M : Type*} [AddCommMonoid M] (t : G → kˣ)
    (F : k → k → M) :
    ∑ᶠ a : SimpleClass (Pointed b),
        F (twistScalar k (autOfUnits (b := b) t) a.out)
          (ribbonScalarDim k (autOfUnits (b := b) t) a.out) =
      ∑ g : G, F (t g) (t g * b.toFun g (-g)) := by
  rw [finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete k (fun g : G => (⟨g⟩ : Pointed b))
    (fun i j ⟨e⟩ => deg_eq_of_iso e) (fun X _ => ⟨X.deg, ⟨Iso.refl _⟩⟩)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [twistScalar_autOfUnits, ribbonScalarDim_autOfUnits]

end Field

end Pointed

open CategoryTheory MonoidalCategory

section Quadratic

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]

/-- The quadratic form `q(x) = b(x, x)` of a bicharacter. -/
def Bicharacter.quadratic (b : Bicharacter G R) (x : G) : Rˣ :=
  b.toFun x x

/-- A bicharacter takes inverse values at opposite first arguments. -/
theorem Bicharacter.neg_left (b : Bicharacter G R) (x y : G) :
    b.toFun (-x) y = (b.toFun x y)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← b.map_add_left, neg_add_cancel, Pointed.Bicharacter.zero_left]

/-- A bicharacter takes inverse values at opposite second arguments. -/
theorem Bicharacter.neg_right (b : Bicharacter G R) (x y : G) :
    b.toFun x (-y) = (b.toFun x y)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← b.map_add_right, neg_add_cancel, Pointed.Bicharacter.zero_right]

/-- For the quadratic form of a bicharacter, `q(x) b(x, -x) = 1`. -/
theorem Bicharacter.quadratic_mul_neg (b : Bicharacter G R) (x : G) :
    b.quadratic x * b.toFun x (-x) = 1 := by
  rw [Bicharacter.quadratic, b.neg_right, mul_inv_cancel]

/-- The automorphism of the identity functor of the pointed category of a bicharacter `b`
given by the quadratic form: its component at the object of degree `x` is `b(x, x)`. -/
def Pointed.quadraticTwist (b : Bicharacter G R) : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b) :=
  Pointed.autOfUnits b.quadratic

/-- The quadratic form of a bicharacter is a ribbon structure on its pointed category. -/
theorem Pointed.isRibbon_quadraticTwist (b : Bicharacter G R) :
    IsRibbon (Pointed.quadraticTwist b) := by
  rw [Pointed.quadraticTwist, Pointed.isRibbon_autOfUnits_iff, Pointed.isTwist_autOfUnits_iff]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [Bicharacter.quadratic, b.map_add_left, b.map_add_right]
    apply Units.ext
    push_cast
    ring
  · simp only [Bicharacter.quadratic, b.neg_left, b.neg_right, inv_inv]

end Quadratic

section QuadraticField

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (b : Bicharacter G k)

/-- With respect to the quadratic form of the bicharacter, every object of the pointed category
has dimension `1`. -/
theorem Pointed.ribbonScalarDim_quadraticTwist (x : Pointed b) :
    ribbonScalarDim k (Pointed.quadraticTwist b) x = 1 := by
  rw [Pointed.quadraticTwist, Pointed.ribbonScalarDim_autOfUnits, ← Units.val_mul,
    b.quadratic_mul_neg, Units.val_one]

end QuadraticField

end TensorCat

namespace TensorCat

open CategoryTheory MonoidalCategory

section Sign

variable {G : Type u} [AddCommGroup G]

/-- The bicharacter with values `±1` in a commutative ring `R` of a pairing of signs that is
multiplicative in each variable. -/
def Bicharacter.ofSign (R : Type v) [CommRing R] (s : G → G → ℤˣ)
    (h₁ : ∀ x y z, s (x + y) z = s x z * s y z) (h₂ : ∀ x y z, s x (y + z) = s x y * s x z) :
    Bicharacter G R where
  toFun x y := Units.map (Int.castRingHom R : ℤ →* R) (s x y)
  map_add_left x y z := by rw [h₁, map_mul]
  map_add_right x y z := by rw [h₂, map_mul]

/-- The value of the bicharacter of a pairing of signs. -/
theorem Bicharacter.ofSign_toFun (R : Type v) [CommRing R] (s : G → G → ℤˣ)
    (h₁ : ∀ x y z, s (x + y) z = s x z * s y z) (h₂ : ∀ x y z, s x (y + z) = s x y * s x z)
    (x y : G) : ((Bicharacter.ofSign R s h₁ h₂).toFun x y : R) = ((s x y : ℤ) : R) :=
  rfl

/-- The value of the quadratic form of the bicharacter of a pairing of signs. -/
theorem Bicharacter.ofSign_quadratic (R : Type v) [CommRing R] (s : G → G → ℤˣ)
    (h₁ : ∀ x y z, s (x + y) z = s x z * s y z) (h₂ : ∀ x y z, s x (y + z) = s x y * s x z)
    (x : G) : ((Bicharacter.ofSign R s h₁ h₂).quadratic x : R) = ((s x x : ℤ) : R) :=
  rfl

end Sign

section RootOfUnity

variable {R : Type v} [CommRing R]

/-- The bicharacter `b(x, y) = ζ^(xy)` on `ℤ/n` of an `n`-th root of unity `ζ`. -/
def Bicharacter.ofRootOfUnity (n : ℕ) [NeZero n] (ζ : Rˣ) (hζ : ζ ^ n = 1) :
    Bicharacter (ZMod n) R where
  toFun x y := ζ ^ (x.val * y.val)
  map_add_left x y z := by
    rw [← pow_add, ← add_mul, pow_eq_pow_mod _ hζ, pow_eq_pow_mod ((x.val + y.val) * z.val) hζ,
      ZMod.val_add, Nat.mod_mul_mod]
  map_add_right x y z := by
    rw [← pow_add, ← mul_add, pow_eq_pow_mod _ hζ, pow_eq_pow_mod (x.val * (y.val + z.val)) hζ,
      ZMod.val_add, Nat.mul_mod_mod]

/-- The quadratic form of the bicharacter of a root of unity: `q(x) = ζ^(x^2)`. -/
theorem Bicharacter.ofRootOfUnity_quadratic (n : ℕ) [NeZero n] (ζ : Rˣ) (hζ : ζ ^ n = 1)
    (x : ZMod n) : (Bicharacter.ofRootOfUnity n ζ hζ).quadratic x = ζ ^ (x.val * x.val) :=
  rfl

/-- The values on `ℤ/3` of the quadratic form of a cube root of unity `ζ`: `1`, `ζ`, `ζ`. -/
theorem Bicharacter.ofRootOfUnity_three_quadratic (ζ : Rˣ) (hζ : ζ ^ 3 = 1) :
    (Bicharacter.ofRootOfUnity 3 ζ hζ).quadratic 0 = 1 ∧
      (Bicharacter.ofRootOfUnity 3 ζ hζ).quadratic 1 = ζ ∧
      (Bicharacter.ofRootOfUnity 3 ζ hζ).quadratic 2 = ζ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Bicharacter.ofRootOfUnity_quadratic]
  · rw [Bicharacter.ofRootOfUnity_quadratic]
    show ζ ^ (1 * 1) = ζ
    simp
  · rw [Bicharacter.ofRootOfUnity_quadratic]
    show ζ ^ (2 * 2) = ζ
    rw [show 2 * 2 = 3 + 1 from rfl, pow_add, hζ, one_mul, pow_one]

end RootOfUnity

namespace Pointed

section Sums

/-- A sum over `ℤ/2`. -/
theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ g : ZMod 2, f g = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- A sum over `ℤ/3`. -/
theorem sum_zmod_three {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ g : ZMod 3, f g = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- A sum over `ℤ/2 × ℤ/2`. -/
theorem sum_zmod_two_prod {M : Type*} [AddCommMonoid M] (f : ZMod 2 × ZMod 2 → M) :
    ∑ g : ZMod 2 × ZMod 2, f g = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two, add_assoc, add_assoc,
    add_assoc]

end Sums

section Examples

/-- The pairing of signs `(-1)^(xy)` on `ℤ/2`: the braiding of two odd lines of super vector
spaces is `-1`. -/
def superSign (x y : ZMod 2) : ℤˣ :=
  if x = 1 ∧ y = 1 then -1 else 1

/-- The bicharacter `(-1)^(xy)` on `ℤ/2`; its pointed category consists of the two simple
objects of the category of super vector spaces. -/
def superBicharacter (R : Type v) [CommRing R] : Bicharacter (ZMod 2) R :=
  Bicharacter.ofSign R superSign (by decide) (by decide)

/-- The pairing of signs `(-1)^(x₁ y₂)` on `ℤ/2 × ℤ/2`: the braiding of the toric code, with
electric charge `(1, 0)` and magnetic charge `(0, 1)`. -/
def toricSign (x y : ZMod 2 × ZMod 2) : ℤˣ :=
  if x.1 = 1 ∧ y.2 = 1 then -1 else 1

/-- The bicharacter `(-1)^(x₁ y₂)` on `ℤ/2 × ℤ/2`; its pointed category consists of the four
simple objects of the toric code. -/
def toricBicharacter (R : Type v) [CommRing R] : Bicharacter (ZMod 2 × ZMod 2) R :=
  Bicharacter.ofSign R toricSign (by decide) (by decide)

/-- The pairing of signs `(-1)^(x₁ y₁ + x₂ y₂ + x₁ y₂)` on `ℤ/2 × ℤ/2`: the braiding of the
three-fermion theory. -/
def threeFermionSign (x y : ZMod 2 × ZMod 2) : ℤˣ :=
  (if x.1 = 1 ∧ y.1 = 1 then -1 else 1) * (if x.2 = 1 ∧ y.2 = 1 then -1 else 1) *
    (if x.1 = 1 ∧ y.2 = 1 then -1 else 1)

/-- The bicharacter `(-1)^(x₁ y₁ + x₂ y₂ + x₁ y₂)` on `ℤ/2 × ℤ/2`; its pointed category
consists of the four simple objects of the three-fermion theory. -/
def threeFermionBicharacter (R : Type v) [CommRing R] : Bicharacter (ZMod 2 × ZMod 2) R :=
  Bicharacter.ofSign R threeFermionSign (by decide) (by decide)

variable (k : Type v) [Field k] {M : Type*} [AddCommMonoid M]

end Examples

section Omega

open Complex

/-- The primitive cube root of unity `ω = (-1 + √3 i) / 2`, as a unit of `ℂ`. -/
noncomputable def omega : ℂˣ where
  val := (-1 + (Real.sqrt 3 : ℝ) * I) / 2
  inv := (-1 - (Real.sqrt 3 : ℝ) * I) / 2
  val_inv := by
    have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hI : I ^ 2 = -1 := I_sq
    linear_combination (-1 / 4 : ℂ) * I ^ 2 * h - (3 / 4 : ℂ) * hI
  inv_val := by
    have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hI : I ^ 2 = -1 := I_sq
    linear_combination (-1 / 4 : ℂ) * I ^ 2 * h - (3 / 4 : ℂ) * hI

/-- The value of `ω`. -/
theorem omega_coe : (omega : ℂ) = (-1 + (Real.sqrt 3 : ℝ) * I) / 2 :=
  rfl

/-- `ω^3 = 1`. -/
theorem omega_pow_three : omega ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, omega_coe, Units.val_one]
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : I ^ 2 = -1 := I_sq
  linear_combination ((-3 : ℂ) / 8 * I ^ 2 + (1 : ℂ) / 8 * (Real.sqrt 3 : ℝ) * I ^ 3) * h
    + ((-9 : ℂ) / 8 + (3 : ℂ) / 8 * (Real.sqrt 3 : ℝ) * I) * hI

/-- `1 + 2ω = √3 i`. -/
theorem one_add_two_mul_omega : 1 + 2 * (omega : ℂ) = (Real.sqrt 3 : ℝ) * I := by
  rw [omega_coe]; ring

end Omega

section NotFusion

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k]

/-- The pointed category of a bicharacter is not a fusion category: it has no zero object, the
identity of each of its objects being the scalar `1`. -/
theorem not_isFusion (b : Bicharacter G k) : ¬ IsFusion k (Pointed b) := by
  intro h
  obtain ⟨a, -⟩ := (inferInstance : IsLocallyFinite k (Pointed b)).abelian
  obtain ⟨Z, hZ⟩ := (@Abelian.hasZeroObject _ _ a).zero
  have h0 : 𝟙 Z = 0 := (Limits.IsZero.iff_id_eq_zero Z).1 hZ
  have h1 := congrArg Pointed.scalar h0
  simp at h1

/-- No automorphism of the identity functor makes the pointed category of a bicharacter a
pre-modular category: it is not a fusion category. -/
theorem not_isPremodular (b : Bicharacter G k) (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) :
    ¬ IsPremodular k θ :=
  fun h => not_isFusion b h.1

end NotFusion

end Pointed

end TensorCat
