/-
Linear observables of compactly supported functions on the line.
-/
import Canon.Models.FieldTheory.SubmodulePrefactorization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Compactly supported functions on the line

For each real `ε` this is the square zero extension of `ℝ` by the two term complex of compactly
supported smooth functions on an open subset of the line, with differential `ε` times the
derivative: for `ε = 1` the constant and linear observables of topological mechanics, and for
`ε = 0` an algebra whose translations are not trivial up to homotopy.

## Main definitions

* `PrefactorizationAlgebra.CompactFunctions.data`: the data of the prefactorization algebra.
* `PrefactorizationAlgebra.CompactFunctions.Line`: the line, as `EuclideanSpace ℝ (Fin 1)`.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace PrefactorizationAlgebra.CompactFunctions

/-- The line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The smooth functions on the line. -/
def smooth : Submodule ℝ (Line → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) := hf.add hg
  zero_mem' := show ContDiff ℝ ∞ (0 : Line → ℝ) from contDiff_const
  smul_mem' c f (hf : ContDiff ℝ ∞ f) := hf.const_smul c

theorem contDiff_coe (f : smooth) : ContDiff ℝ ∞ (f : Line → ℝ) := f.2

theorem differentiable_coe (f : smooth) : Differentiable ℝ (f : Line → ℝ) :=
  (contDiff_coe f).differentiable (by simp)

/-- The unit vector of the line. -/
def direction : Line := EuclideanSpace.single 0 1

/-- The derivative of a smooth function. -/
def slope : smooth →ₗ[ℝ] smooth where
  toFun f := ⟨fun y => fderiv ℝ (f : Line → ℝ) y direction,
    ((contDiff_coe f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    ext y
    simp only [Submodule.coe_add]
    rw [fderiv_add (differentiable_coe f y) (differentiable_coe g y)]
    rfl
  map_smul' c f := by
    ext y
    simp only [Submodule.coe_smul]
    rw [fderiv_const_smul (differentiable_coe f y)]
    rfl

/-- The ambient module: a scalar and two smooth functions, of degrees `0`, `0` and `1`. -/
abbrev Ambient : Type := ℝ × smooth × smooth

/-- A smooth function with compact support inside an open. -/
def IsSupportedIn (U : Opens Line) (f : smooth) : Prop :=
  HasCompactSupport (f : Line → ℝ) ∧ tsupport (f : Line → ℝ) ⊆ U

theorem IsSupportedIn.zero (U : Opens Line) : IsSupportedIn U 0 := by
  constructor
  · exact HasCompactSupport.zero
  · simp

theorem IsSupportedIn.add {U : Opens Line} {f g : smooth} (hf : IsSupportedIn U f)
    (hg : IsSupportedIn U g) : IsSupportedIn U (f + g) :=
  ⟨hf.1.add hg.1, (tsupport_add _ _).trans (union_subset hf.2 hg.2)⟩

theorem IsSupportedIn.smul {U : Opens Line} {f : smooth} (c : ℝ) (hf : IsSupportedIn U f) :
    IsSupportedIn U (c • f) :=
  ⟨hf.1.smul_left, (tsupport_smul_subset_right (fun _ => c) _).trans hf.2⟩

theorem IsSupportedIn.slope {U : Opens Line} {f : smooth} (hf : IsSupportedIn U f) :
    IsSupportedIn U (slope f) := by
  refine ⟨hf.1.fderiv_apply ℝ direction, (closure_minimal ?_ (isClosed_tsupport _)).trans hf.2⟩
  intro y hy
  refine by_contra fun h => hy ?_
  change fderiv ℝ (f : Line → ℝ) y direction = 0
  rw [fderiv_of_notMem_tsupport ℝ h]
  rfl

theorem IsSupportedIn.eq_zero {f : smooth} (hf : IsSupportedIn ⊥ f) : f = 0 := by
  have h : tsupport (f : Line → ℝ) = ∅ := subset_empty_iff.1 (by simpa using hf.2)
  ext y
  exact image_eq_zero_of_notMem_tsupport (by simp [h])

/-- The value of an open in a degree. -/
def values (U : Opens Line) (p : ℤ) : Submodule ℝ Ambient where
  carrier := {a | (p ≠ 0 → a.1 = 0 ∧ a.2.1 = 0) ∧ (p ≠ 1 → a.2.2 = 0) ∧
    IsSupportedIn U a.2.1 ∧ IsSupportedIn U a.2.2}
  add_mem' := by
    rintro a b ⟨ha, ha', ha₁, ha₂⟩ ⟨hb, hb', hb₁, hb₂⟩
    exact ⟨fun h => by simp [ha h, hb h], fun h => by simp [ha' h, hb' h], ha₁.add hb₁,
      ha₂.add hb₂⟩
  zero_mem' := ⟨by simp, by simp, IsSupportedIn.zero U, IsSupportedIn.zero U⟩
  smul_mem' c a := by
    rintro ⟨ha, ha', ha₁, ha₂⟩
    exact ⟨fun h => by simp [ha h], fun h => by simp [ha' h], ha₁.smul c, ha₂.smul c⟩

/-- The differential: `ε` times the derivative of the function of degree `0`. -/
def differential (ε : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun a := (0, 0, ε • slope a.2.1)
  map_add' a b := by simp
  map_smul' c a := by simp [smul_comm c ε]

/-- The square zero product. -/
def product : Ambient →ₗ[ℝ] Ambient →ₗ[ℝ] Ambient :=
  LinearMap.mk₂ ℝ
    (fun a b => (a.1 * b.1, a.1 • b.2.1 + b.1 • a.2.1, a.1 • b.2.2 + b.1 • a.2.2))
    (fun a a' b => by
      simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_mul, add_smul, smul_add,
        Prod.mk.injEq, true_and]
      exact ⟨by abel, by abel⟩)
    (fun c a b => by simp [_root_.mul_assoc, mul_smul, smul_comm b.1 c])
    (fun a b b' => by
      simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, mul_add, add_smul, smul_add,
        Prod.mk.injEq, true_and]
      exact ⟨by abel, by abel⟩)
    (fun c a b => by simp [mul_left_comm a.1 c, mul_smul, smul_comm a.1 c])

theorem product_apply (a b : Ambient) :
    product a b = (a.1 * b.1, a.1 • b.2.1 + b.1 • a.2.1, a.1 • b.2.2 + b.1 • a.2.2) :=
  rfl

theorem IsSupportedIn.neg {U : Opens Line} {f : smooth} (hf : IsSupportedIn U f) :
    IsSupportedIn U (-f) := by
  have h := hf.smul (-1 : ℝ)
  rwa [neg_one_smul ℝ f] at h

/-- The square zero extension of `ℝ` by compactly supported functions in degrees `0` and `1`,
with differential `ε` times the derivative. -/
def data (ε : ℝ) : SubmoduleData ℝ Line where
  E := Ambient
  S := values
  δ := differential ε
  m := product
  one := (1, 0, 0)
  mono h p a := fun ⟨h₀, h₁, h₂, h₃⟩ =>
    ⟨h₀, h₁, ⟨h₂.1, h₂.2.trans h⟩, ⟨h₃.1, h₃.2.trans h⟩⟩
  δ_mem {U p q} hpq {a} ha := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ha
    refine ⟨fun _ => by simp [differential], fun hq => ?_, IsSupportedIn.zero U,
      h₂.slope.smul ε⟩
    simp [differential, (h₀ (by omega)).2]
  δ_δ {U p a} _ := by simp [differential]
  m_mem {U V W} hU hV _ {p q r} hpq {a b} ha hb := by
    obtain ⟨a₀, a₁, a₂, a₃⟩ := ha
    obtain ⟨b₀, b₁, b₂, b₃⟩ := hb
    refine ⟨fun hr => ?_, fun hr => ?_, ?_, ?_⟩
    · by_cases hp : p = 0
      · simp [product, b₀ (by omega)]
      · simp [product, a₀ hp]
    · simp only [product, LinearMap.mk₂_apply]
      by_cases hp : p = 0
      · rw [a₁ (by omega), b₁ (by omega), smul_zero, smul_zero, add_zero]
      · rw [(a₀ hp).1, zero_smul, zero_add]
        by_cases hq : q = 0
        · rw [a₁ (by omega), smul_zero]
        · rw [(b₀ hq).1, zero_smul]
    · exact (IsSupportedIn.smul _ ⟨b₂.1, b₂.2.trans hV⟩).add
        (IsSupportedIn.smul _ ⟨a₂.1, a₂.2.trans hU⟩)
    · exact (IsSupportedIn.smul _ ⟨b₃.1, b₃.2.trans hV⟩).add
        (IsSupportedIn.smul _ ⟨a₃.1, a₃.2.trans hU⟩)
  one_mem := ⟨fun h => absurd rfl h, fun _ => rfl, IsSupportedIn.zero ⊥, IsSupportedIn.zero ⊥⟩
  leibniz {U V} _ {p q a b} ha _ := by
    by_cases hp : p = 0
    · subst hp
      simp [differential, product, smul_comm a.1 ε, smul_comm b.1 ε, add_comm]
    · obtain ⟨h, h'⟩ := ha.1 hp
      simp [differential, product, h, h', smul_comm b.1 ε]
  comm {U V} _ {p q a b} ha hb := by
    by_cases hp : p = 0
    · subst hp
      simp [product, _root_.mul_comm a.1, add_comm]
    · obtain ⟨h, h'⟩ := ha.1 hp
      by_cases hq : q = 0
      · subst hq
        simp [product, h, h']
      · obtain ⟨k, k'⟩ := hb.1 hq
        simp [product, h, h', k, k']
  assoc {U V W} _ _ _ {p q r a b c} _ _ _ := by
    simp only [product, LinearMap.mk₂_apply, Prod.mk.injEq]
    refine ⟨_root_.mul_assoc _ _ _, ?_, ?_⟩ <;> simp only [smul_add, smul_smul] <;>
      simp only [_root_.mul_comm c.1, _root_.mul_comm b.1 a.1] <;> abel
  one_m {U p a} _ := by simp [product]

end PrefactorizationAlgebra.CompactFunctions

end
