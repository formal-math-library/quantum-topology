/-
A three-dimensional Poisson algebra and a noncommutative deformation quantization of it.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.Ring

/-!
# A small Poisson algebra and its quantization

Deformation quantizations with an explicit description, for use in tests.

* `DeformationQuantization.powerSeries k A₀`: the commutative algebra `A₀⟦h⟧` is a deformation
  quantization of `A₀`, with the constant coefficient as reduction.
* `SmallPoisson.Classical k`: the three-dimensional commutative algebra `k ⊕ k x ⊕ k y` in which
  `x² = x y = y² = 0`, and `SmallPoisson.bracket k s`: its Poisson bracket with `{x, y} = s x`.
* `SmallPoisson.Quantum k`: the algebra over `k⟦h⟧` that is free on `1, x, y` with `x² = 0`,
  `x y = h x`, `y x = 0` and `y² = h y`. It is not commutative, and
  `SmallPoisson.quantization k` makes it a deformation quantization of `SmallPoisson.Classical k`.
* `SmallPoisson.commutator_eq_smul_iff` computes the commutators of `SmallPoisson.Quantum k`
  divided by `h`; it follows that the bracket induced on `SmallPoisson.Classical k` is the one
  with `{x, y} = x` (`SmallPoisson.inducesBracket_iff`).
-/

noncomputable section

open PowerSeries

/-- The commutative algebra `A₀⟦h⟧` of formal power series is a deformation quantization of `A₀`:
the reduction is the constant coefficient. -/
def DeformationQuantization.powerSeries (k A₀ : Type*) [CommRing k] [CommRing A₀]
    [Algebra k A₀] : DeformationQuantization k A₀ A₀⟦X⟧ where
  reduction := constantCoeff
  reduction_algebraMap f := by
    rw [algebraMap_apply'', ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply]
  reduction_surjective a := ⟨C a, constantCoeff_C a⟩
  reduction_eq_zero_iff a := by
    have hX (c : A₀⟦X⟧) : (X : k⟦X⟧) • c = X * c := by
      rw [Algebra.smul_def, algebraMap_apply'', map_X]
    simp only [hX, ← X_dvd_iff, Dvd.dvd]
  topologicallyFree := ⟨LinearEquiv.refl _ _⟩

/-- The reduction of the power series quantization is the constant coefficient. -/
@[simp]
theorem DeformationQuantization.powerSeries_reduction (k A₀ : Type*) [CommRing k] [CommRing A₀]
    [Algebra k A₀] (a : A₀⟦X⟧) :
    (DeformationQuantization.powerSeries k A₀).reduction a = constantCoeff a :=
  rfl

namespace SmallPoisson

variable (k : Type*) [CommRing k]

/-- The commutative algebra `k ⊕ k x ⊕ k y` with `x² = x y = y² = 0`: the trivial square zero
extension of `k` by the plane `k × k`. -/
abbrev Classical : Type _ := TrivSqZeroExt k (k × k)

/-- The element `x` of `Classical k`. -/
def x : Classical k := TrivSqZeroExt.inr (1, 0)

/-- The element `y` of `Classical k`. -/
def y : Classical k := TrivSqZeroExt.inr (0, 1)

/-- The Poisson bracket on `Classical k` with `{x, y} = s x`, for a scalar `s`. -/
def bracket (s : k) : PoissonAlgebra k (Classical k) where
  bracket := LinearMap.mk₂ k
    (fun p q => TrivSqZeroExt.inr (s * (p.snd.1 * q.snd.2 - p.snd.2 * q.snd.1), 0))
    (fun p p' q => by
      rw [← TrivSqZeroExt.inr_add]
      congr 1
      ext <;> simp
      ring)
    (fun c p q => by
      rw [← TrivSqZeroExt.inr_smul]
      congr 1
      ext <;> simp
      ring)
    (fun p q q' => by
      rw [← TrivSqZeroExt.inr_add]
      congr 1
      ext <;> simp
      ring)
    (fun c p q => by
      rw [← TrivSqZeroExt.inr_smul]
      congr 1
      ext <;> simp
      ring)
  bracket_self p := by
    simp only [LinearMap.mk₂_apply]
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;> simp [mul_comm]
  jacobi p q r := by
    simp only [LinearMap.mk₂_apply]
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;> simp
    ring
  leibniz p q r := by
    simp only [LinearMap.mk₂_apply]
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;> simp
    ring

/-- The value of the bracket of `Classical k`. -/
theorem bracket_apply (s : k) (p q : Classical k) :
    (bracket k s).bracket p q =
      TrivSqZeroExt.inr (s * (p.snd.1 * q.snd.2 - p.snd.2 * q.snd.1), 0) :=
  rfl

/-- In `Classical k` with the bracket of parameter `s`, `{x, y} = s x`. -/
theorem bracket_x_y (s : k) : (bracket k s).bracket (x k) (y k) = s • x k := by
  rw [bracket_apply, x, y, ← TrivSqZeroExt.inr_smul]
  simp

/-- The element `x` of `Classical k` is not zero when `k` is not the zero ring. -/
theorem x_ne_zero [Nontrivial k] : x k ≠ 0 := by
  intro h
  have h1 : (x k).snd.1 = (0 : Classical k).snd.1 := by rw [h]
  simp [x] at h1

/-- Elements `c + x X + y Y` of the algebra over `k⟦h⟧` with basis `1, X, Y` and products
`X² = 0`, `X Y = h X`, `Y X = 0`, `Y² = h Y`. -/
@[ext]
structure Quantum where
  /-- The coefficient of `1`. -/
  c : k⟦X⟧
  /-- The coefficient of `X`. -/
  x : k⟦X⟧
  /-- The coefficient of `Y`. -/
  y : k⟦X⟧

namespace Quantum

variable {k}

/-- The zero of `Quantum k`: all three coefficients are `0`. -/
instance : Zero (Quantum k) := ⟨⟨0, 0, 0⟩⟩

/-- The unit of `Quantum k`: the coefficient of `1` is `1` and the other two are `0`. -/
instance : One (Quantum k) := ⟨⟨1, 0, 0⟩⟩

/-- Addition in `Quantum k`, coefficient by coefficient. -/
instance : Add (Quantum k) := ⟨fun p q => ⟨p.c + q.c, p.x + q.x, p.y + q.y⟩⟩

/-- Negation in `Quantum k`, coefficient by coefficient. -/
instance : Neg (Quantum k) := ⟨fun p => ⟨-p.c, -p.x, -p.y⟩⟩

/-- Multiplication in `Quantum k`, by the rules `X² = 0`, `X Y = h X`, `Y X = 0` and `Y² = h Y`. -/
instance : Mul (Quantum k) :=
  ⟨fun p q => ⟨p.c * q.c, p.c * q.x + p.x * q.c + X * (p.x * q.y),
    p.c * q.y + p.y * q.c + X * (p.y * q.y)⟩⟩

/-- The coefficient of `1` in zero. -/
@[simp] theorem zero_c : (0 : Quantum k).c = 0 := rfl

/-- The coefficient of `X` in zero. -/
@[simp] theorem zero_x : (0 : Quantum k).x = 0 := rfl

/-- The coefficient of `Y` in zero. -/
@[simp] theorem zero_y : (0 : Quantum k).y = 0 := rfl

/-- The coefficient of `1` in one. -/
@[simp] theorem one_c : (1 : Quantum k).c = 1 := rfl

/-- The coefficient of `X` in one. -/
@[simp] theorem one_x : (1 : Quantum k).x = 0 := rfl

/-- The coefficient of `Y` in one. -/
@[simp] theorem one_y : (1 : Quantum k).y = 0 := rfl

/-- The coefficient of `1` in a sum. -/
@[simp] theorem add_c (p q : Quantum k) : (p + q).c = p.c + q.c := rfl

/-- The coefficient of `X` in a sum. -/
@[simp] theorem add_x (p q : Quantum k) : (p + q).x = p.x + q.x := rfl

/-- The coefficient of `Y` in a sum. -/
@[simp] theorem add_y (p q : Quantum k) : (p + q).y = p.y + q.y := rfl

/-- The coefficient of `1` in a negative. -/
@[simp] theorem neg_c (p : Quantum k) : (-p).c = -p.c := rfl

/-- The coefficient of `X` in a negative. -/
@[simp] theorem neg_x (p : Quantum k) : (-p).x = -p.x := rfl

/-- The coefficient of `Y` in a negative. -/
@[simp] theorem neg_y (p : Quantum k) : (-p).y = -p.y := rfl

/-- The coefficient of `1` in a product. -/
@[simp] theorem mul_c (p q : Quantum k) : (p * q).c = p.c * q.c := rfl

/-- The coefficient of `X` in a product. -/
@[simp] theorem mul_x (p q : Quantum k) :
    (p * q).x = p.c * q.x + p.x * q.c + X * (p.x * q.y) := rfl

/-- The coefficient of `Y` in a product. -/
@[simp] theorem mul_y (p q : Quantum k) :
    (p * q).y = p.c * q.y + p.y * q.c + X * (p.y * q.y) := rfl

/-- With these operations `Quantum k` is a ring. -/
instance : Ring (Quantum k) where
  add_assoc p q r := by ext : 1 <;> simp [add_assoc]
  zero_add p := by ext : 1 <;> simp
  add_zero p := by ext : 1 <;> simp
  add_comm p q := by ext : 1 <;> simp [add_comm]
  neg_add_cancel p := by ext : 1 <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib p q r := by ext : 1 <;> simp <;> ring
  right_distrib p q r := by ext : 1 <;> simp <;> ring
  zero_mul p := by ext : 1 <;> simp
  mul_zero p := by ext : 1 <;> simp
  mul_assoc p q r := by ext : 1 <;> simp <;> ring
  one_mul p := by ext : 1 <;> simp
  mul_one p := by ext : 1 <;> simp

/-- The coefficient of `1` in a difference. -/
@[simp] theorem sub_c (p q : Quantum k) : (p - q).c = p.c - q.c := by
  rw [sub_eq_add_neg, add_c, neg_c, sub_eq_add_neg]

/-- The coefficient of `X` in a difference. -/
@[simp] theorem sub_x (p q : Quantum k) : (p - q).x = p.x - q.x := by
  rw [sub_eq_add_neg, add_x, neg_x, sub_eq_add_neg]

/-- The coefficient of `Y` in a difference. -/
@[simp] theorem sub_y (p q : Quantum k) : (p - q).y = p.y - q.y := by
  rw [sub_eq_add_neg, add_y, neg_y, sub_eq_add_neg]

/-- The ring `Quantum k` is an algebra over the power series `k⟦X⟧`, a series `f` acting as the
element with coefficients `f`, `0`, `0`. -/
instance : Algebra k⟦X⟧ (Quantum k) :=
  RingHom.toAlgebra'
    { toFun := fun f => ⟨f, 0, 0⟩
      map_one' := rfl
      map_mul' := fun f g => by ext : 1 <;> simp
      map_zero' := rfl
      map_add' := fun f g => by ext : 1 <;> simp }
    (fun f p => by ext : 1 <;> simp [mul_comm])

/-- The coefficient of `1` in a multiple. -/
@[simp] theorem smul_c (f : k⟦X⟧) (p : Quantum k) : (f • p).c = f * p.c := by
  rw [Algebra.smul_def]
  simp [RingHom.algebraMap_toAlgebra']

/-- The coefficient of `X` in a multiple. -/
@[simp] theorem smul_x (f : k⟦X⟧) (p : Quantum k) : (f • p).x = f * p.x := by
  rw [Algebra.smul_def]
  simp [RingHom.algebraMap_toAlgebra']

/-- The coefficient of `Y` in a multiple. -/
@[simp] theorem smul_y (f : k⟦X⟧) (p : Quantum k) : (f • p).y = f * p.y := by
  rw [Algebra.smul_def]
  simp [RingHom.algebraMap_toAlgebra']

/-- The algebra `Quantum k` is not commutative: `X Y ≠ Y X`. -/
theorem mul_ne_mul [Nontrivial k] :
    (⟨0, 1, 0⟩ : Quantum k) * ⟨0, 0, 1⟩ ≠ ⟨0, 0, 1⟩ * ⟨0, 1, 0⟩ := by
  intro h
  have h1 := congrArg Quantum.x h
  simp at h1

end Quantum

variable {k}

/-- In `Quantum k`, the commutator of `a` and `b` is `h` times `c` exactly when `c` is
`(a_x b_y - b_x a_y) X`. -/
theorem commutator_eq_smul_iff (a b c : Quantum k) :
    a * b - b * a = (X : k⟦X⟧) • c ↔ c = ⟨0, a.x * b.y - b.x * a.y, 0⟩ := by
  constructor
  · intro h
    have hc := congrArg Quantum.c h
    have hx := congrArg Quantum.x h
    have hy := congrArg Quantum.y h
    simp only [Quantum.sub_c, Quantum.sub_x, Quantum.sub_y, Quantum.mul_c, Quantum.mul_x,
      Quantum.mul_y, Quantum.smul_c, Quantum.smul_x, Quantum.smul_y] at hc hx hy
    ext : 1
    · refine X_mul_cancel ?_
      rw [← hc]
      ring
    · refine X_mul_cancel ?_
      rw [← hx]
      ring
    · refine X_mul_cancel ?_
      rw [← hy]
      ring
  · rintro rfl
    ext : 1 <;> simp <;> ring

variable (k)

/-- The reduction of `Quantum k` modulo `h`: constant coefficients. -/
def reduction : Quantum k →+* Classical k where
  toFun p := TrivSqZeroExt.inl (constantCoeff p.c) +
    TrivSqZeroExt.inr (constantCoeff p.x, constantCoeff p.y)
  map_one' := by ext : 1 <;> simp
  map_mul' p q := by ext : 1 <;> simp [mul_comm]
  map_zero' := by ext : 1 <;> simp
  map_add' p q := by ext : 1 <;> simp

/-- The value of the reduction of `Quantum k`. -/
theorem reduction_apply (p : Quantum k) :
    reduction k p = TrivSqZeroExt.inl (constantCoeff p.c) +
      TrivSqZeroExt.inr (constantCoeff p.x, constantCoeff p.y) :=
  rfl

/-- The reduction sends `X` to `x`. -/
theorem reduction_x : reduction k ⟨0, 1, 0⟩ = x k := by
  rw [reduction_apply, x]
  simp

/-- The reduction sends `Y` to `y`. -/
theorem reduction_y : reduction k ⟨0, 0, 1⟩ = y k := by
  rw [reduction_apply, y]
  simp

/-- The coefficients of the product of a power series over `k` with a power series over
`Classical k`. -/
theorem coeff_smul_classical (f : k⟦X⟧) (s : (Classical k)⟦X⟧) (n : ℕ) :
    coeff n (f • s) = ∑ ij ∈ Finset.antidiagonal n, coeff ij.1 f • coeff ij.2 s := by
  rw [Algebra.smul_def, algebraMap_apply'', coeff_mul]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [coeff_map, Algebra.smul_def]

/-- The isomorphism of `k⟦h⟧`-modules from `Quantum k` to the power series over `Classical k`,
coefficient by coefficient. -/
def linearEquiv : Quantum k ≃ₗ[k⟦X⟧] (Classical k)⟦X⟧ where
  toFun p := PowerSeries.mk fun n =>
    TrivSqZeroExt.inl (coeff n p.c) + TrivSqZeroExt.inr (coeff n p.x, coeff n p.y)
  invFun s := ⟨PowerSeries.mk fun n => (coeff n s).fst, PowerSeries.mk fun n => (coeff n s).snd.1,
    PowerSeries.mk fun n => (coeff n s).snd.2⟩
  left_inv p := by ext <;> simp
  right_inv s := by ext <;> simp
  map_add' p q := by
    ext n <;> simp
  map_smul' f p := by
    ext n
    · simp [coeff_smul_classical, coeff_mul, TrivSqZeroExt.fst_sum]
    · simp [coeff_smul_classical, coeff_mul, TrivSqZeroExt.snd_sum, Prod.fst_sum]
    · simp [coeff_smul_classical, coeff_mul, TrivSqZeroExt.snd_sum, Prod.snd_sum]

/-- The algebra `Quantum k` is a deformation quantization of `Classical k`. -/
def quantization : DeformationQuantization k (Classical k) (Quantum k) where
  reduction := reduction k
  reduction_algebraMap f := by
    rw [reduction_apply]
    ext <;> simp [RingHom.algebraMap_toAlgebra', TrivSqZeroExt.algebraMap_eq_inl]
  reduction_surjective t :=
    ⟨⟨C t.fst, C t.snd.1, C t.snd.2⟩, by rw [reduction_apply]; ext <;> simp⟩
  reduction_eq_zero_iff p := by
    constructor
    · intro h
      have h1 : constantCoeff p.c = 0 := by simpa [reduction_apply] using congrArg (·.fst) h
      have h2 : constantCoeff p.x = 0 := by simpa [reduction_apply] using congrArg (·.snd.1) h
      have h3 : constantCoeff p.y = 0 := by simpa [reduction_apply] using congrArg (·.snd.2) h
      obtain ⟨c', hc⟩ := X_dvd_iff.mpr h1
      obtain ⟨x', hx⟩ := X_dvd_iff.mpr h2
      obtain ⟨y', hy⟩ := X_dvd_iff.mpr h3
      exact ⟨⟨c', x', y'⟩, by ext : 1 <;> simp [hc, hx, hy]⟩
    · rintro ⟨q, rfl⟩
      rw [reduction_apply]
      ext <;> simp
  topologicallyFree := ⟨linearEquiv k⟩

/-- The reduction of `quantization k` is `reduction k`. -/
@[simp]
theorem quantization_reduction (p : Quantum k) :
    (quantization k).reduction p = reduction k p :=
  rfl

/-- The bracket of parameter `s` of the reductions of two elements `a`, `b` of `Quantum k` is
`s` times the reduction of `(a_x b_y - b_x a_y) X`. -/
theorem bracket_reduction (s : k) (a b : Quantum k) :
    (bracket k s).bracket (reduction k a) (reduction k b) =
      s • reduction k ⟨0, a.x * b.y - b.x * a.y, 0⟩ := by
  rw [bracket_apply, reduction_apply, reduction_apply, reduction_apply]
  refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;> simp
  ring

/-- The bracket that `Quantum k` induces on `Classical k` is the one with `{x, y} = x`: for a
field `k`, the quantization induces the bracket of parameter `s` exactly when `s = 1`. -/
theorem inducesBracket_iff {k : Type*} [Field k] (s : k) :
    (quantization k).InducesBracket (bracket k s) ↔ s = 1 := by
  constructor
  · intro h
    have h1 := h ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨0, 1, 0⟩
      ((commutator_eq_smul_iff _ _ _).mpr (by ext : 1 <;> simp))
    rw [quantization_reduction, quantization_reduction, reduction_x, reduction_y,
      bracket_x_y] at h1
    have h2 := congrArg (fun t : Classical k => t.snd.1) h1
    simpa [x] using h2
  · rintro rfl a b c h
    rw [(commutator_eq_smul_iff a b c).mp h, quantization_reduction, quantization_reduction,
      quantization_reduction, bracket_reduction, one_smul]

end SmallPoisson
