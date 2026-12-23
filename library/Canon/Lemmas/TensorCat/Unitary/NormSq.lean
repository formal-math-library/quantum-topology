import Canon.Lemmas.FurtherNotions.ProperDagger
import Canon.Lemmas.TensorCat.AssociatorTwist
import Canon.Lemmas.TensorCat.EndScalar
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic

/-!
# Squared norms of morphisms out of a simple object

Let `C` be a fusion category over `ℂ` with a dagger.  For a simple object `A` the
endomorphisms of `A` are the scalars, so for `f : A ⟶ Y` the morphism `f ≫ f†` is a scalar
multiple of `𝟙 A`; the scalar is real, and we call it the squared norm of `f`.

When the dagger is a proper monoidal one (so `f ≫ f† = 0` only for `f = 0`) the squared norm
vanishes only at `0`, and then it has the same sign on all non-zero morphisms `A ⟶ Y`: a
Hermitian form without isotropic vectors is definite.  The squared norm is multiplicative
for tensor products: for simple objects `P`, `A`, `B` and `k : P ⟶ A ⊗ B`, the squared norm
of `k ≫ (f ⊗ₘ g)` is the product of those of `k`, `f` and `g`.

## Main definitions

* `TensorCat.daggerNormSq f`: the squared norm of `f : A ⟶ Y`.

## Main results

* `TensorCat.comp_dagger_self_eq_daggerNormSq_smul`: `f ≫ f† = daggerNormSq f • 𝟙 A`.
* `TensorCat.daggerNormSq_mul_pos`: two non-zero morphisms `A ⟶ Y` have squared norms of the
  same sign.
* `TensorCat.daggerNormSq_comp_tensorHom`: multiplicativity for tensor products.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory FurtherNotions

/-- A real quadratic polynomial `a + 2 p t + b t²` whose constant and leading coefficients have
opposite signs has a real root. -/
theorem exists_real_root_of_mul_neg {a b : ℝ} (p : ℝ) (h : a * b < 0) :
    ∃ t : ℝ, a + 2 * p * t + b * t ^ 2 = 0 := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  have hd : 0 ≤ p ^ 2 - a * b := by nlinarith [sq_nonneg p]
  refine ⟨(-p + Real.sqrt (p ^ 2 - a * b)) / b, ?_⟩
  have hs := Real.sq_sqrt hd
  field_simp
  linear_combination hs

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- The squared norm of a morphism `f : A ⟶ Y` for the dagger: the real part of the scalar by
which `f ≫ f†` acts on `A`.  For a simple object `A` it is the real number `r` with
`f ≫ f† = r • 𝟙 A`. -/
noncomputable def daggerNormSq {A Y : C} (f : A ⟶ Y) : ℝ :=
  (endScalar ℂ (f ≫ dagger f)).re

/-- For a morphism `f` out of a simple object `A`, `f ≫ f†` is the multiple of `𝟙 A` by the
squared norm of `f`. -/
theorem comp_dagger_self_eq_daggerNormSq_smul {A Y : C} [Simple A] (f : A ⟶ Y) :
    f ≫ dagger f = (daggerNormSq f : ℂ) • 𝟙 A := by
  have hA := IsLocallyFinite.bijective_algebraMap_end ℂ A
  have h := endScalar_smul_id_eq hA (f ≫ dagger f)
  have h2 : starRingEnd ℂ (endScalar ℂ (f ≫ dagger f)) • 𝟙 A =
      endScalar ℂ (f ≫ dagger f) • 𝟙 A := by
    calc starRingEnd ℂ (endScalar ℂ (f ≫ dagger f)) • 𝟙 A
        = dagger (endScalar ℂ (f ≫ dagger f) • 𝟙 A) := by rw [dagger_smul, dagger_id]
      _ = dagger (f ≫ dagger f) := by rw [h]
      _ = f ≫ dagger f := by rw [dagger_comp, dagger_dagger]
      _ = endScalar ℂ (f ≫ dagger f) • 𝟙 A := h.symm
  have hc : starRingEnd ℂ (endScalar ℂ (f ≫ dagger f)) = endScalar ℂ (f ≫ dagger f) :=
    smul_id_injective ℂ (id_nonzero A) h2
  rw [daggerNormSq, Complex.conj_eq_iff_re.1 hc]
  exact h.symm

/-- The squared norm of `f : A ⟶ Y`, with `A` simple, is the only real number `r` with
`f ≫ f† = r • 𝟙 A`. -/
theorem daggerNormSq_eq_of_comp_dagger_self {A Y : C} [Simple A] {f : A ⟶ Y} {r : ℝ}
    (h : f ≫ dagger f = (r : ℂ) • 𝟙 A) : daggerNormSq f = r := by
  rw [comp_dagger_self_eq_daggerNormSq_smul] at h
  exact Complex.ofReal_injective (smul_id_injective ℂ (id_nonzero A) h)

/-- The squared norm of a morphism `f` out of a simple object with `f ≫ f† = 𝟙` is `1`. -/
theorem daggerNormSq_eq_one {A Y : C} [Simple A] {f : A ⟶ Y} (h : f ≫ dagger f = 𝟙 A) :
    daggerNormSq f = 1 :=
  daggerNormSq_eq_of_comp_dagger_self (by rw [h, Complex.ofReal_one, one_smul])

/-- The squared norm of the identity of a simple object is `1`. -/
theorem daggerNormSq_id (A : C) [Simple A] : daggerNormSq (𝟙 A) = 1 :=
  daggerNormSq_eq_one (by rw [dagger_id, Category.comp_id])

/-- The squared norm of the zero morphism out of a simple object is `0`. -/
theorem daggerNormSq_zero (A Y : C) [Simple A] : daggerNormSq (0 : A ⟶ Y) = 0 :=
  daggerNormSq_eq_of_comp_dagger_self (by rw [Limits.zero_comp, Complex.ofReal_zero, zero_smul])

variable [IsProperMonoidalDagger C]

/-- For a proper monoidal dagger the squared norm of a morphism out of a simple object
vanishes only for the zero morphism. -/
theorem daggerNormSq_eq_zero_iff {A Y : C} [Simple A] (f : A ⟶ Y) :
    daggerNormSq f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply IsProperMonoidalDagger.eq_zero_of_comp_dagger_self
    rw [comp_dagger_self_eq_daggerNormSq_smul, h, Complex.ofReal_zero, zero_smul]
  · rintro rfl
    exact daggerNormSq_zero A Y

/-- For a proper monoidal dagger, two non-zero morphisms from a simple object `A` to the same
object have squared norms of the same sign: otherwise some real combination `f + t • g` of
them would be a non-zero morphism of squared norm `0`. -/
theorem daggerNormSq_mul_pos {A Y : C} [Simple A] {f g : A ⟶ Y} (hf : f ≠ 0) (hg : g ≠ 0) :
    0 < daggerNormSq f * daggerNormSq g := by
  have hA := IsLocallyFinite.bijective_algebraMap_end ℂ A
  have ha : daggerNormSq f ≠ 0 := fun h => hf ((daggerNormSq_eq_zero_iff f).1 h)
  have hb : daggerNormSq g ≠ 0 := fun h => hg ((daggerNormSq_eq_zero_iff g).1 h)
  by_contra hneg
  have hlt : daggerNormSq f * daggerNormSq g < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero ha hb)
  have hfg : f ≫ dagger g = endScalar ℂ (f ≫ dagger g) • 𝟙 A :=
    (endScalar_smul_id_eq hA _).symm
  have hgf : g ≫ dagger f = starRingEnd ℂ (endScalar ℂ (f ≫ dagger g)) • 𝟙 A := by
    have h := congrArg (dagger (C := C)) hfg
    rw [dagger_comp, dagger_dagger, dagger_smul, dagger_id] at h
    exact h
  obtain ⟨t, ht⟩ := exists_real_root_of_mul_neg (endScalar ℂ (f ≫ dagger g)).re hlt
  have hh : (f + (t : ℂ) • g) ≫ dagger (f + (t : ℂ) • g) = 0 := by
    rw [map_add, dagger_smul, Complex.conj_ofReal]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
    rw [comp_dagger_self_eq_daggerNormSq_smul f, comp_dagger_self_eq_daggerNormSq_smul g, hfg,
      hgf]
    simp only [smul_smul, ← add_smul]
    have hc := Complex.add_conj (endScalar ℂ (f ≫ dagger g))
    have h1 : ((daggerNormSq f + 2 * (endScalar ℂ (f ≫ dagger g)).re * t +
        daggerNormSq g * t ^ 2 : ℝ) : ℂ) = 0 := by rw [ht, Complex.ofReal_zero]
    push_cast at h1 hc
    convert zero_smul ℂ (𝟙 A) using 2
    linear_combination h1 + (t : ℂ) * hc
  have h0 : f + (t : ℂ) • g = 0 := IsProperMonoidalDagger.eq_zero_of_comp_dagger_self _ hh
  have hf' : f = (-(t : ℂ)) • g := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have hab : daggerNormSq f = t ^ 2 * daggerNormSq g := by
    apply daggerNormSq_eq_of_comp_dagger_self
    rw [hf', dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      comp_dagger_self_eq_daggerNormSq_smul g, smul_smul]
    congr 1
    rw [map_neg, Complex.conj_ofReal]
    push_cast
    ring
  have hsq : daggerNormSq f * daggerNormSq g = (t * daggerNormSq g) ^ 2 := by
    rw [hab]
    ring
  linarith [sq_nonneg (t * daggerNormSq g)]

/-- For a proper monoidal dagger the squared norm is multiplicative for tensor products: for
simple objects `P`, `A`, `B` and `k : P ⟶ A ⊗ B`, the squared norm of `k ≫ (f ⊗ₘ g)` is the
product of the squared norms of `k`, `f` and `g`. -/
theorem daggerNormSq_comp_tensorHom {P A B X Y : C} [Simple P] [Simple A] [Simple B]
    (k : P ⟶ A ⊗ B) (f : A ⟶ X) (g : B ⟶ Y) :
    daggerNormSq (k ≫ (f ⊗ₘ g)) = daggerNormSq k * daggerNormSq f * daggerNormSq g := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  apply daggerNormSq_eq_of_comp_dagger_self
  rw [dagger_comp, IsProperMonoidalDagger.dagger_tensorHom, Category.assoc,
    ← Category.assoc (f ⊗ₘ g), tensorHom_comp_tensorHom,
    comp_dagger_self_eq_daggerNormSq_smul f, comp_dagger_self_eq_daggerNormSq_smul g,
    Twist.smul_tensorHom, Twist.tensorHom_smul, id_tensorHom_id, smul_smul, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, comp_dagger_self_eq_daggerNormSq_smul k, smul_smul]
  congr 1
  push_cast
  ring

end TensorCat
