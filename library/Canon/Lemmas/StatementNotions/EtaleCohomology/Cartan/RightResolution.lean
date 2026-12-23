/-
Acyclic resolutions compute extensions.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Acyclic resolutions

Let `0 ⟶ L ⟶ X 0 ⟶ X 1 ⟶ ⋯` be an exact sequence in an abelian category, and `P` an object without
extensions by the objects `X n` in positive degrees. Then the extensions of `L` by `P` in degree `n`
are the maps `P ⟶ X n` that go to zero in `X (n + 1)`, modulo those that factor through `X (n - 1)`.

## Main definitions

* `EtaleCohomology.RightResolution`: exact sequences `0 ⟶ L ⟶ X 0 ⟶ X 1 ⟶ ⋯`.
* `EtaleCohomology.RightResolution.cocycleClass`: the extension that belongs to a map `P ⟶ X n`.

## Main results

* `EtaleCohomology.RightResolution.exists_cocycleClass_eq`: each extension comes from a map.
-/

universe w v u

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An exact sequence `0 ⟶ L ⟶ X 0 ⟶ X 1 ⟶ ⋯`. -/
structure RightResolution (L : C) where
  /-- The objects of the sequence. -/
  X (n : ℕ) : C
  /-- The differentials. -/
  d (n : ℕ) : X n ⟶ X (n + 1)
  /-- The first map. -/
  ι : L ⟶ X 0
  ι_d : ι ≫ d 0 = 0
  d_d (n : ℕ) : d n ≫ d (n + 1) = 0
  mono_ι : Mono ι
  exact_ι : (ShortComplex.mk ι (d 0) ι_d).Exact
  exact_d (n : ℕ) : (ShortComplex.mk (d n) (d (n + 1)) (d_d n)).Exact

namespace RightResolution

variable {L P P' : C} (K : RightResolution L)

instance : Mono K.ι := K.mono_ι

/-- The sequence without its first object. -/
def tail : RightResolution (kernel (K.d 1)) where
  X n := K.X (n + 1)
  d n := K.d (n + 1)
  ι := kernel.ι _
  ι_d := kernel.condition _
  d_d n := K.d_d (n + 1)
  mono_ι := inferInstance
  exact_ι := ShortComplex.exact_kernel _
  exact_d n := K.exact_d (n + 1)

/-- The short exact sequence at the beginning. -/
abbrev head : ShortComplex C :=
  .mk K.ι (kernel.lift (K.d 1) (K.d 0) (K.d_d 0)) (by
    rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, K.ι_d, zero_comp])

lemma shortExact_head : K.head.ShortExact where
  exact := by
    let φ : K.head ⟶ ShortComplex.mk K.ι (K.d 0) K.ι_d :=
      { τ₁ := 𝟙 L, τ₂ := 𝟙 (K.X 0), τ₃ := kernel.ι (K.d 1) }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 L))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X 0)))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι (K.d 1)))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 K.exact_ι
  mono_f := K.mono_ι
  epi_g := (K.exact_d 0).epi_kernelLift

variable [HasExt.{w} C]

/-- The extension that belongs to a map `P ⟶ X n` with differential zero. -/
def cocycleClass : ∀ (n : ℕ) {L : C} (K : RightResolution L) (z : P ⟶ K.X n),
    z ≫ K.d n = 0 → Ext P L n
  | 0, _, K, z, hz => Ext.mk₀ (K.exact_ι.lift z hz)
  | n + 1, _, K, z, hz => (cocycleClass n K.tail z hz).comp K.shortExact_head.extClass rfl

lemma cocycleClass_zero_eq_iff {z : P ⟶ K.X 0} (hz : z ≫ K.d 0 = 0) (f : P ⟶ L) :
    cocycleClass 0 K z hz = Ext.mk₀ f ↔ f ≫ K.ι = z := by
  refine (Ext.mk₀_bijective _ _).1.eq_iff.trans ?_
  rw [← cancel_mono K.ι, K.exact_ι.lift_f, eq_comm]

lemma mk₀_comp_cocycleClass (f : P' ⟶ P) {n : ℕ} {z : P ⟶ K.X n} (hz : z ≫ K.d n = 0) :
    (Ext.mk₀ f).comp (cocycleClass n K z hz) (zero_add n) =
      cocycleClass n K (f ≫ z) (by rw [Category.assoc, hz, comp_zero]) := by
  induction n generalizing L with
  | zero =>
    refine (Ext.mk₀_comp_mk₀ _ _).trans ((cocycleClass_zero_eq_iff K _ _).2 ?_).symm
    rw [Category.assoc, K.exact_ι.lift_f]
  | succ n ih =>
    exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by lia)).symm.trans
      (congrArg (fun t => Ext.comp t K.shortExact_head.extClass rfl) (ih K.tail hz))

variable {K}

lemma cocycleClass_comp_d {n : ℕ} (y : P ⟶ K.X n) :
    cocycleClass (n + 1) K (y ≫ K.d n) (by rw [Category.assoc, K.d_d, comp_zero]) = 0 := by
  induction n generalizing L with
  | zero =>
    have h : cocycleClass 0 K.tail (y ≫ K.d 0) (by
        change (y ≫ K.d 0) ≫ K.d 1 = 0
        rw [Category.assoc, K.d_d, comp_zero]) = Ext.mk₀ (y ≫ K.head.g) :=
      (cocycleClass_zero_eq_iff K.tail _ _).2 (by
        change (y ≫ kernel.lift (K.d 1) (K.d 0) (K.d_d 0)) ≫ kernel.ι _ = y ≫ K.d 0
        rw [Category.assoc, kernel.lift_ι])
    refine (congrArg (fun t => Ext.comp t K.shortExact_head.extClass rfl) h).trans ?_
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    exact (congrArg (fun t => Ext.comp t K.shortExact_head.extClass rfl) (ih (K := K.tail) y)).trans
      (Ext.zero_comp ..)

variable (hP : ∀ (m n : ℕ) (x : Ext P (K.X m) (n + 1)), x = 0) {n : ℕ}

include hP

/-- Every extension comes from a map to the resolution. -/
theorem exists_cocycleClass_eq (x : Ext P L n) : ∃ z hz, cocycleClass n K z hz = x := by
  induction n generalizing L with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    exact ⟨f ≫ K.ι, by rw [Category.assoc, K.ι_d, comp_zero],
      (cocycleClass_zero_eq_iff K _ _).2 rfl⟩
  | succ n ih =>
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ P K.shortExact_head x (hP 0 n _) rfl
    obtain ⟨z, hz, rfl⟩ := ih (K := K.tail) (fun m => hP (m + 1)) y
    exact ⟨z, hz, rfl⟩

end RightResolution

end StatementNotions.EtaleCohomology
