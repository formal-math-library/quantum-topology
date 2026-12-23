import Canon.Lemmas.TensorCat.CStar.Polar
import Canon.Lemmas.TensorCat.Unitarise.SpectralCalculus

/-!
# The functional calculus of self-adjoint endomorphisms in a C*-category

The endomorphisms of an object of a `ℂ`-linear category form an algebra, and a self-adjoint
endomorphism of an object of a semisimple locally finite category with a positive dagger is
diagonalisable in it, with real eigenvalues: the summands of an isometric decomposition in which
it is diagonal give an eigen-partition. So the polynomial functional calculus `TensorCat.fcalc`
applies to it. This file proves what the calculus needs in a category: it is natural (it
commutes with every morphism that intertwines two endomorphisms), it commutes with whiskering and
with conjugation by an isomorphism, and a real function of a self-adjoint endomorphism is
self-adjoint, and is a positive isomorphism when the function has positive values.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

section Linear

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]

/-- A morphism that intertwines two endomorphisms intertwines their polynomials. -/
theorem comp_aeval_eq_aeval_comp {Y Z : D} (f : Y ⟶ Z) {a : End Y} {a' : End Z}
    (h : f ≫ a' = a ≫ f) (p : Polynomial ℂ) :
    f ≫ (Polynomial.aeval a' p : End Z) = (Polynomial.aeval a p : End Y) ≫ f := by
  have hpow : ∀ n : ℕ, f ≫ (a' ^ n : End Z) = (a ^ n : End Y) ≫ f := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact (Category.comp_id f).trans (Category.id_comp f).symm
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change f ≫ a' ≫ (a' ^ n : End Z) = (a ≫ (a ^ n : End Y)) ≫ f
      rw [reassoc_of% h, ih, Category.assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (Preadditive.comp_add _ _ _ f _ _).trans
      ((congrArg₂ (· + ·) hp hq).trans (Preadditive.add_comp _ _ _ _ _ f).symm)
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def]
    exact (Linear.comp_smul _ _ _ f r _).trans
      ((congrArg (r • ·) (hpow n)).trans (Linear.smul_comp _ _ _ r _ f).symm)

/-- The functional calculus is natural: a morphism that intertwines two diagonalisable
endomorphisms intertwines their images under the calculus. -/
theorem comp_fcalc_eq_fcalc_comp {Y Z : D} (f : Y ⟶ Z) {a : End Y} {a' : End Z} {S T : Set ℂ}
    (ha : HasEigenvalues a S) (ha' : HasEigenvalues a' T) (h : f ≫ a' = a ≫ f) (φ : ℂ → ℂ) :
    f ≫ (fcalc φ a' : End Z) = (fcalc φ a : End Y) ≫ f := by
  obtain ⟨p, hp, hp'⟩ := ha.exists_fcalc_eq_aeval ha' φ
  rw [hp, hp']
  exact comp_aeval_eq_aeval_comp f h p

/-- Conjugation by an isomorphism, as a homomorphism of algebras: `k ↦ e⁻¹ ≫ k ≫ e`. -/
def End.conjAlgHom {Y Z : D} (e : Y ≅ Z) : End Y →ₐ[ℂ] End Z where
  toFun k := e.inv ≫ k ≫ e.hom
  map_one' := by
    change e.inv ≫ 𝟙 Y ≫ e.hom = 𝟙 Z
    rw [Category.id_comp, e.inv_hom_id]
  map_mul' k k' := by
    change e.inv ≫ (k' ≫ k) ≫ e.hom = (e.inv ≫ k' ≫ e.hom) ≫ e.inv ≫ k ≫ e.hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  map_zero' := by
    change e.inv ≫ 0 ≫ e.hom = 0
    rw [Limits.zero_comp, Limits.comp_zero]
  map_add' k k' := by
    change e.inv ≫ (k + k') ≫ e.hom = e.inv ≫ k ≫ e.hom + e.inv ≫ k' ≫ e.hom
    rw [Preadditive.add_comp, Preadditive.comp_add]
  commutes' r := by
    change e.inv ≫ (r • 𝟙 Y) ≫ e.hom = r • 𝟙 Z
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]

end Linear

section Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Whiskering on the right, as a homomorphism of algebras: `k ↦ k ▷ Z`. -/
def End.whiskerRightAlgHom (Y Z : C) : End Y →ₐ[ℂ] End (Y ⊗ Z) where
  toFun k := k ▷ Z
  map_one' := id_whiskerRight Y Z
  map_mul' k k' := comp_whiskerRight k' k Z
  map_zero' := MonoidalPreadditive.zero_whiskerRight
  map_add' k k' := MonoidalPreadditive.add_whiskerRight k k'
  commutes' r := by
    change (r • 𝟙 Y) ▷ Z = r • 𝟙 (Y ⊗ Z)
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight]

/-- Whiskering on the left, as a homomorphism of algebras: `k ↦ Z ◁ k`. -/
def End.whiskerLeftAlgHom (Z Y : C) : End Y →ₐ[ℂ] End (Z ⊗ Y) where
  toFun k := Z ◁ k
  map_one' := MonoidalCategory.whiskerLeft_id Z Y
  map_mul' k k' := MonoidalCategory.whiskerLeft_comp Z k' k
  map_zero' := MonoidalPreadditive.whiskerLeft_zero
  map_add' k k' := MonoidalPreadditive.whiskerLeft_add k k'
  commutes' r := by
    change Z ◁ (r • 𝟙 Y) = r • 𝟙 (Z ⊗ Y)
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]

end Monoidal

section CStar

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

namespace IsometricDecomposition

variable {Y : D} (d : IsometricDecomposition Y)

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- An isometric decomposition whose summands are eigenvectors of an endomorphism gives an
eigen-partition of it. -/
theorem isEigenPartition {k : Y ⟶ Y} {c : d.J → ℂ} (h : ∀ a, d.v a ≫ k = c a • d.v a) :
    IsEigenPartition (A := End Y) k (fun a => dagger (d.v a) ≫ d.v a) c :=
  ⟨d.sum_dagger_comp, fun a => by
    change (dagger (d.v a) ≫ d.v a) ≫ k = c a • (dagger (d.v a) ≫ d.v a)
    rw [Category.assoc, h a, Linear.comp_smul]⟩

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- The functional calculus of an endomorphism that is diagonal in an isometric
decomposition. -/
theorem fcalc_eq {k : Y ⟶ Y} {c : d.J → ℂ} (h : ∀ a, d.v a ≫ k = c a • d.v a) (φ : ℂ → ℂ) :
    fcalc (A := End Y) φ k = ∑ a, φ (c a) • (dagger (d.v a) ≫ d.v a) :=
  (d.isEigenPartition h).fcalc_eq φ

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- An endomorphism that is diagonal in an isometric decomposition with non-zero coefficients
is an isomorphism. -/
theorem isIso_sum_smul {c : d.J → ℂ} (hc : ∀ a, c a ≠ 0) :
    IsIso (∑ a, c a • (dagger (d.v a) ≫ d.v a)) := by
  have hone : ∑ a, (1 : ℂ) • (dagger (d.v a) ≫ d.v a) = 𝟙 Y := by
    simp only [one_smul]
    exact d.sum_dagger_comp
  refine ⟨⟨∑ a, (c a)⁻¹ • (dagger (d.v a) ≫ d.v a), ?_, ?_⟩⟩
  · rw [d.sum_smul_comp_sum_smul, ← hone]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_inv_cancel₀ (hc a)]
  · rw [d.sum_smul_comp_sum_smul, ← hone]
    exact Finset.sum_congr rfl fun a _ => by rw [inv_mul_cancel₀ (hc a)]

omit [IsSemisimple D] in
/-- An endomorphism that is diagonal in an isometric decomposition with non-negative
coefficients is positive on the morphisms out of simple objects. -/
theorem exists_comp_sum_smul_comp_dagger {r : d.J → ℝ} (hr : ∀ a, 0 ≤ r a) (S : D) [Simple S]
    (w : S ⟶ Y) :
    ∃ x : ℝ, 0 ≤ x ∧
      w ≫ (∑ a, (r a : ℂ) • (dagger (d.v a) ≫ d.v a)) ≫ dagger w = (x : ℂ) • 𝟙 S := by
  have hterm : ∀ a, w ≫ (dagger (d.v a) ≫ d.v a) ≫ dagger w =
      ((daggerInner (w ≫ dagger (d.v a)) (w ≫ dagger (d.v a))).re : ℂ) • 𝟙 S := by
    intro a
    have h1 := comp_dagger_eq_daggerInner_smul (w ≫ dagger (d.v a)) (w ≫ dagger (d.v a))
    rw [dagger_comp, dagger_dagger, Category.assoc] at h1
    obtain ⟨-, him⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg (w ≫ dagger (d.v a)))
    have h3 : daggerInner (w ≫ dagger (d.v a)) (w ≫ dagger (d.v a)) =
        ((daggerInner (w ≫ dagger (d.v a)) (w ≫ dagger (d.v a))).re : ℂ) :=
      Complex.ext rfl (by simpa using him.symm)
    rw [Category.assoc, h1]
    exact congrArg (· • 𝟙 S) h3
  refine ⟨∑ a, r a * (daggerInner (w ≫ dagger (d.v a)) (w ≫ dagger (d.v a))).re,
    Finset.sum_nonneg fun a _ => mul_nonneg (hr a)
      (Complex.nonneg_iff.mp (daggerInner_self_nonneg _)).1, ?_⟩
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul, hterm a, smul_smul, Complex.ofReal_mul]

end IsometricDecomposition

/-- A self-adjoint endomorphism is diagonalisable with real eigenvalues. -/
theorem hasEigenvalues_of_dagger_eq_self {Y : D} (k : Y ⟶ Y) (hk : dagger k = k) :
    HasEigenvalues (A := End Y) k (Set.range ((↑) : ℝ → ℂ)) := by
  obtain ⟨d, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  exact (d.isEigenPartition hμ).hasEigenvalues fun a => ⟨μ a, rfl⟩

/-- A self-adjoint isomorphism that is positive on the morphisms out of simple objects is
diagonalisable with positive eigenvalues. -/
theorem hasEigenvalues_of_isIso_of_forall_simple {Y : D} (k : Y ⟶ Y) [IsIso k]
    (hk : dagger k = k)
    (hpos : ∀ (S : D) [Simple S] (w : S ⟶ Y),
      ∃ r : ℝ, 0 ≤ r ∧ w ≫ k ≫ dagger w = (r : ℂ) • 𝟙 S) :
    HasEigenvalues (A := End Y) k (((↑) : ℝ → ℂ) '' Set.Ioi 0) := by
  obtain ⟨d, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  have hμ0 : ∀ a, 0 ≤ μ a := by
    intro a
    obtain ⟨r, hr, hr'⟩ := hpos (d.cls a).out (d.v a)
    rw [← Category.assoc, hμ a, Linear.smul_comp, d.comp_dagger_self] at hr'
    have h := smul_id_injective ℂ (id_nonzero (d.cls a).out) hr'
    rw [Complex.ofReal_inj] at h
    rw [h]
    exact hr
  have hμne : ∀ a, μ a ≠ 0 := by
    intro a h0
    have h2 : d.v a ≫ k = 0 := by rw [hμ a, h0, Complex.ofReal_zero, zero_smul]
    have h3 : d.v a = 0 := by
      rw [← Category.comp_id (d.v a), ← IsIso.hom_inv_id k, ← Category.assoc, h2,
        Limits.zero_comp]
    have h4 := d.comp_dagger_self a
    rw [h3, Limits.zero_comp] at h4
    exact id_nonzero (d.cls a).out h4.symm
  exact (d.isEigenPartition hμ).hasEigenvalues fun a =>
    ⟨μ a, lt_of_le_of_ne (hμ0 a) (hμne a).symm, rfl⟩

/-- A function with real values at the real numbers sends a self-adjoint endomorphism to a
self-adjoint endomorphism. -/
theorem dagger_fcalc {Y : D} (k : Y ⟶ Y) (hk : dagger k = k) {φ : ℂ → ℂ}
    (hφ : ∀ r : ℝ, starRingEnd ℂ (φ r) = φ r) :
    dagger (show Y ⟶ Y from fcalc (A := End Y) φ k) = fcalc (A := End Y) φ k := by
  obtain ⟨d, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  rw [d.fcalc_eq hμ]
  exact (d.dagger_sum_smul _).trans (Finset.sum_congr rfl fun a _ => by rw [hφ])

/-- A function with positive values at the real numbers sends a self-adjoint endomorphism to an
isomorphism. -/
theorem isIso_fcalc {Y : D} (k : Y ⟶ Y) (hk : dagger k = k) {φ : ℂ → ℂ}
    (hφ : ∀ r : ℝ, ∃ x : ℝ, 0 < x ∧ φ r = x) :
    IsIso (show Y ⟶ Y from fcalc (A := End Y) φ k) := by
  obtain ⟨d, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  rw [d.fcalc_eq hμ]
  refine d.isIso_sum_smul fun a => ?_
  obtain ⟨x, hx, hx'⟩ := hφ (μ a)
  rw [hx']
  exact_mod_cast hx.ne'

/-- A function with positive values at the real numbers sends a self-adjoint endomorphism to an
endomorphism that is positive on the morphisms out of simple objects. -/
theorem exists_comp_fcalc_comp_dagger {Y : D} (k : Y ⟶ Y) (hk : dagger k = k) {φ : ℂ → ℂ}
    (hφ : ∀ r : ℝ, ∃ x : ℝ, 0 < x ∧ φ r = x) (S : D) [Simple S] (w : S ⟶ Y) :
    ∃ x : ℝ, 0 ≤ x ∧
      w ≫ (show Y ⟶ Y from fcalc (A := End Y) φ k) ≫ dagger w = (x : ℂ) • 𝟙 S := by
  obtain ⟨d, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  choose ψ hψ0 hψ using hφ
  rw [d.fcalc_eq hμ]
  simp only [hψ]
  exact d.exists_comp_sum_smul_comp_dagger (fun a => (hψ0 (μ a)).le) S w

end CStar

end TensorCat
