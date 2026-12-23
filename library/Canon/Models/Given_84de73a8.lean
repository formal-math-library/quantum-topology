/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/NumberTheory/Zsqrtd/Basic.lean
  Copyright (c) 2017 Mario Carneiro. Authors: Mario Carneiro
-/
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

namespace Given_84de73a8

namespace GivenExample

end GivenExample

open CategoryTheory

namespace PhiEx

/-- The ring `ℤ[√-6]`, elements `re + im * √-6`. -/
@[ext]
structure R where
  re : ℤ
  im : ℤ

namespace R

instance : Zero R := ⟨⟨0, 0⟩⟩
instance : One R := ⟨⟨1, 0⟩⟩
instance : Add R := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg R := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Mul R := ⟨fun z w => ⟨z.re * w.re - 6 * z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] theorem re_zero : (0 : R).re = 0 := rfl
@[simp] theorem im_zero : (0 : R).im = 0 := rfl
@[simp] theorem re_one : (1 : R).re = 1 := rfl
@[simp] theorem im_one : (1 : R).im = 0 := rfl
@[simp] theorem re_add (z w : R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem im_add (z w : R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem re_neg (z : R) : (-z).re = -z.re := rfl
@[simp] theorem im_neg (z : R) : (-z).im = -z.im := rfl
@[simp] theorem re_mul (z w : R) : (z * w).re = z.re * w.re - 6 * z.im * w.im := rfl
@[simp] theorem im_mul (z w : R) : (z * w).im = z.re * w.im + z.im * w.re := rfl

instance addCommGroup : AddCommGroup R := by
  refine
  { sub := fun a b => a + -b
    nsmul := @nsmulRec R ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec R ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec R ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp [add_comm, add_left_comm]

instance commRing : CommRing R := by
  refine
  { R.addCommGroup with
    natCast := fun n => ⟨n, 0⟩
    intCast := fun n => ⟨n, 0⟩
    npow := @npowRec R ⟨1⟩ ⟨(· * ·)⟩,
    add_comm := ?_
    left_distrib := ?_
    right_distrib := ?_
    zero_mul := ?_
    mul_zero := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    mul_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp <;>
  ring

/-- The norm form `re ^ 2 + 6 * im ^ 2`. -/
def norm (z : R) : ℤ := z.re ^ 2 + 6 * z.im ^ 2

theorem norm_mul (z w : R) : norm (z * w) = norm z * norm w := by
  simp only [norm, re_mul, im_mul]
  ring

theorem eq_zero_of_norm_eq_zero {z : R} (h : norm z = 0) : z = 0 := by
  have h1 : 0 ≤ z.re ^ 2 := sq_nonneg _
  have h2 : 0 ≤ z.im ^ 2 := sq_nonneg _
  unfold norm at h
  have h3 : z.re ^ 2 = 0 := by omega
  have h4 : z.im ^ 2 = 0 := by omega
  ext
  · simpa using h3
  · simpa using h4

instance : Nontrivial R := ⟨⟨0, 1, fun h => by simpa using congrArg R.re h⟩⟩

instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro z w h
    have h' : norm z * norm w = 0 := by rw [← norm_mul, h]; rfl
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl (eq_zero_of_norm_eq_zero h0)
    · exact Or.inr (eq_zero_of_norm_eq_zero h0)

instance : IsDomain R := NoZeroDivisors.to_isDomain R

/-- Conjugation `√-6 ↦ -√-6`. -/
def conj : R ≃+* R where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z w := by
    ext
    · simp
    · simp; ring
  map_add' z w := by
    ext
    · simp
    · simp; ring

@[simp] theorem conj_re (z : R) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : R) : (conj z).im = -z.im := rfl
@[simp] theorem conj_symm_re (z : R) : (conj.symm z).re = z.re := rfl
@[simp] theorem conj_symm_im (z : R) : (conj.symm z).im = -z.im := rfl

theorem conj_ne_id : conj.toRingHom ≠ RingHom.id R := by
  intro h
  have h1 := congrArg (fun f : R →+* R => (f ⟨0, 1⟩).im) h
  simp [conj] at h1

end R

/-- The ideal `(2, √-6)` of `ℤ[√-6]`, as an abstract module: `⟨a, b⟩` stands for `2 * a + b * √-6`. -/
@[ext]
structure E where
  a : ℤ
  b : ℤ

namespace E

instance : Zero E := ⟨⟨0, 0⟩⟩
instance : Add E := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg E := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : SMul R E := ⟨fun z x => ⟨z.re * x.a - 3 * z.im * x.b, 2 * z.im * x.a + z.re * x.b⟩⟩

@[simp] theorem a_zero : (0 : E).a = 0 := rfl
@[simp] theorem b_zero : (0 : E).b = 0 := rfl
@[simp] theorem a_add (x y : E) : (x + y).a = x.a + y.a := rfl
@[simp] theorem b_add (x y : E) : (x + y).b = x.b + y.b := rfl
@[simp] theorem a_neg (x : E) : (-x).a = -x.a := rfl
@[simp] theorem b_neg (x : E) : (-x).b = -x.b := rfl
@[simp] theorem a_smul (z : R) (x : E) : (z • x).a = z.re * x.a - 3 * z.im * x.b := rfl
@[simp] theorem b_smul (z : R) (x : E) : (z • x).b = 2 * z.im * x.a + z.re * x.b := rfl

instance addCommGroup : AddCommGroup E := by
  refine
  { sub := fun a b => a + -b
    nsmul := @nsmulRec E ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec E ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec E ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp [add_comm, add_left_comm]

instance module : Module R E := by
  refine
  { one_smul := ?_
    mul_smul := ?_
    smul_zero := ?_
    smul_add := ?_
    add_smul := ?_
    zero_smul := ?_ } <;>
  intros <;>
  ext <;>
  simp <;>
  ring

/-- The embedding of `E` into `R` as the ideal `(2, √-6)`. -/
def toR (x : E) : R := ⟨2 * x.a, x.b⟩

theorem toR_smul_comm (x y : E) : toR x • y = toR y • x := by
  ext <;> simp [toR] <;> ring

theorem eq_zero_of_toR_eq_zero {x : E} (h : toR x = 0) : x = 0 := by
  have h1 := congrArg R.re h
  have h2 := congrArg R.im h
  simp only [toR, R.re_zero, R.im_zero] at h1 h2
  ext
  · simp; omega
  · simpa using h2

/-- The projection `R × R → E`, `(z, w) ↦ z • ⟨1, 0⟩ + w • ⟨0, 1⟩`. -/
def proj : R × R →ₗ[R] E where
  toFun p := ⟨p.1.re - 3 * p.2.im, 2 * p.1.im + p.2.re⟩
  map_add' p q := by ext <;> simp <;> ring
  map_smul' z p := by ext <;> simp <;> ring

/-- A section of `proj`. -/
def sec : E →ₗ[R] R × R where
  toFun x := (⟨4 * x.a, 2 * x.b⟩, ⟨-3 * x.b, x.a⟩)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' z x := by ext <;> simp <;> ring

theorem proj_comp_sec : proj ∘ₗ sec = LinearMap.id := by
  ext x <;> simp [proj, sec] <;> ring

instance finite : Module.Finite R E :=
  Module.Finite.of_surjective proj (fun x => ⟨sec x, congrArg (fun f : E →ₗ[R] E => f x) proj_comp_sec⟩)

instance projective : Module.Projective R E :=
  Module.Projective.of_split sec proj proj_comp_sec

instance : Nontrivial E := ⟨⟨0, ⟨1, 0⟩, fun h => by simpa using congrArg E.a h⟩⟩

/-- The `conj`-semilinear involution of `E`. -/
def sigma : E ≃+ E where
  toFun x := ⟨x.a, -x.b⟩
  invFun x := ⟨x.a, -x.b⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp; ring

theorem sigma_smul (z : R) (x : E) : sigma (R.conj.symm z • x) = z • sigma x := by
  ext
  · simp [sigma]
  · simp [sigma]; ring

theorem norm_aux (p q k y : ℤ) :
    (p ^ 2 + 6 * q ^ 2) * (2 * k ^ 2 + 3 * y ^ 2) =
      2 * (p * k - 3 * q * y) ^ 2 + 3 * (2 * q * k + p * y) ^ 2 := by
  ring

theorem not_generated (g : E) (z w : R) (h1 : z • g = ⟨1, 0⟩) (h2 : w • g = ⟨0, 1⟩) : False := by
  have h1a := congrArg E.a h1
  have h1b := congrArg E.b h1
  have h2a := congrArg E.a h2
  have h2b := congrArg E.b h2
  simp only [a_smul, b_smul] at h1a h1b h2a h2b
  have e1 := norm_aux z.re z.im g.a g.b
  have e2 := norm_aux w.re w.im g.a g.b
  rw [h1a, h1b] at e1
  rw [h2a, h2b] at e2
  have hdvd : (2 * g.a ^ 2 + 3 * g.b ^ 2) ∣ 1 :=
    ⟨(w.re ^ 2 + 6 * w.im ^ 2) - (z.re ^ 2 + 6 * z.im ^ 2), by linarith⟩
  have hk : 0 ≤ g.a ^ 2 := sq_nonneg _
  have hy : 0 ≤ g.b ^ 2 := sq_nonneg _
  have h3 : 2 * g.a ^ 2 + 3 * g.b ^ 2 = 1 := Int.eq_one_of_dvd_one (by omega) hdvd
  omega

theorem not_free : ¬ Module.Free R E := by
  intro hfree
  let b := Module.Free.chooseBasis R E
  have hsub : ∀ i j : Module.Free.ChooseBasisIndex R E, i = j := by
    intro i j
    by_contra hij
    have key : toR (b j) • b i = toR (b i) • b j := toR_smul_comm _ _
    have h1 := congrArg (fun x => b.repr x i) key
    simp [hij] at h1
    exact b.ne_zero j (eq_zero_of_toR_eq_zero h1)
  have hne : Nonempty (Module.Free.ChooseBasisIndex R E) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : b.repr ⟨1, 0⟩ = b.repr 0 := Subsingleton.elim _ _
    have h1 := congrArg E.a (b.repr.injective h0)
    simp at h1
  obtain ⟨i₀⟩ := hne
  have hspan : Submodule.span R {b i₀} = ⊤ := by
    rw [← b.span_eq]
    congr 1
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro rfl
      exact ⟨i₀, rfl⟩
    · rintro ⟨j, rfl⟩
      rw [hsub j i₀]
  have m1 : (⟨1, 0⟩ : E) ∈ Submodule.span R {b i₀} := by rw [hspan]; trivial
  have m2 : (⟨0, 1⟩ : E) ∈ Submodule.span R {b i₀} := by rw [hspan]; trivial
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp m1
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp m2
  exact not_generated (b i₀) z w hz hw

end E

noncomputable def isoOfEquiv {A : Type} [CommRing A] (e : A ≃+* A) (M : ModuleCat.{0} A)
    (σ : M ≃+ M) (hσ : ∀ (a : A) (m : M), σ (e.symm a • m) = a • σ m) :
    (ModuleCat.extendScalars e.toRingHom).obj M ≅ M :=
  ((ModuleCat.extendRestrictScalarsAdj e.toRingHom).leftAdjointUniq
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction).app M ≪≫
    LinearEquiv.toModuleIso
      (@AddEquiv.toLinearEquiv A _ _ _ _ _
        ((ModuleCat.restrictScalars e.symm.toRingHom).obj M).isModule M.isModule σ hσ)

end PhiEx

namespace GivenExample

end GivenExample

end Given_84de73a8
