import Canon.Lemmas.PerronFrobenius.ZPlusRing
import Canon.Other.Proofs.Category.BasedRing.FPDim
import Canon.RingTheory.ZPlusRing.FrobeniusPerron
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Two definitions of multifusion rings, their isomorphisms and their dimensions

A multifusion ring is given either as a property `Canon.IsMultifusionRing b` of a `ℤ`-basis `b` of
a ring, or as a structure `MultifusionRing ι A` that holds the basis and the involution of its
index set.  An isomorphism of based rings is given either as a structure `Canon.BasedRingEquiv`
that holds the bijection of the index sets, or as the property `IsBasedRingIso` of a ring
isomorphism.  The Frobenius–Perron dimension is given either by the spectrum of a real matrix or by
the eigenvalues of an endomorphism of the real scalar extension.

## Main results

* `isMultifusionRing_iff`: a basis is that of a multifusion ring in one sense exactly when
  it is in the other, and then the structure on it is unique.
* `isBasedRingIso_iff`: the isomorphisms of based rings are the same.
* `fpDim_basis_eq`, `fpDim_eq_FPdim`: the Frobenius–Perron dimensions are the same.
-/

open Module
open scoped TensorProduct

namespace Published3.Links.BasedRing

section Multifusion

variable {ι A : Type*} [Ring A]

/-- The functional `τ` of a `ℤ₊`-ring is the same in both definitions. -/
theorem unitTrace_eq_tau (R : ZPlusRing ι A) : Canon.unitTrace R.basis = R.tau := by
  classical
  refine R.basis.ext fun i => ?_
  rw [Canon.unitTrace_apply, ZPlusRing.tau, Basis.constr_basis, Set.indicator_apply]
  exact if_congr Iff.rfl rfl rfl

/-- An involution `i ↦ i*` of the index set of a `ℤ₊`-ring satisfies the laws of
`Canon.IsBasedInvolution` exactly when it satisfies those of the structure `BasedRing`. -/
theorem isBasedInvolution_iff (R : ZPlusRing ι A) (σ : ι → ι) :
    Canon.IsBasedInvolution R.basis σ ↔ Function.Involutive σ ∧
      (∀ a b, R.dualMap σ (a * b) = R.dualMap σ b * R.dualMap σ a) ∧
      (∀ i, R.tau (R.basis i * R.basis (σ i)) = 1) ∧
      ∀ i j, i ≠ σ j → R.tau (R.basis i * R.basis j) = 0 := by
  have hd : ∀ i, R.dualMap σ (R.basis i) = R.basis (σ i) := fun i => by
    rw [ZPlusRing.dualMap, Basis.constr_basis, Function.comp_apply]
  constructor
  · intro h
    refine ⟨h.involutive, fun a b => ?_, fun i => ?_, fun i j hij => ?_⟩
    · have key : (LinearMap.mul ℤ A).compr₂ (R.dualMap σ) =
          ((LinearMap.mul ℤ A).flip.compl₁₂ (R.dualMap σ) (R.dualMap σ)) := by
        refine R.basis.ext fun i => R.basis.ext fun j => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          LinearMap.flip_apply, hd]
        exact h.constr_mul i j
      exact LinearMap.congr_fun₂ key a b
    · rw [← unitTrace_eq_tau, h.unitTrace_mul, if_pos (h.involutive i).symm]
    · rw [← unitTrace_eq_tau, h.unitTrace_mul, if_neg hij]
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, fun i j => ?_, fun i j => ?_⟩
    · rw [← hd, ← hd]
      exact h₂ _ _
    · rw [unitTrace_eq_tau]
      split_ifs with hij
      · have := h₃ i
        rwa [hij, h₁ j, ← hij] at this
      · exact h₄ i j hij

/-- A `ℤ`-basis `b` of a ring makes it a multifusion ring in the sense of
`Canon.IsMultifusionRing` exactly when `b` is the basis of a multifusion ring in the sense of
`MultifusionRing`; the latter is then unique. -/
theorem isMultifusionRing_iff (b : Basis ι ℤ A) :
    Canon.IsMultifusionRing b ↔ ∃! R : MultifusionRing ι A, R.basis = b := by
  constructor
  · intro h
    have hb := h.isBasedInvolution_dual
    let R : ZPlusRing ι A :=
      { basis := b
        isZPlusBasis := h.isZPlusBasis
        repr_one_nonneg := h.repr_one_nonneg }
    have hR := (isBasedInvolution_iff R h.dual).1 hb
    refine ⟨{ R with
      dual := h.dual
      dual_involutive := hR.1
      dualMap_mul := hR.2.1
      tau_mul_dual := hR.2.2.1
      tau_mul_of_ne := hR.2.2.2
      finite_index := h.finite }, rfl, ?_⟩
    rintro ⟨⟨⟨b', hz, h1⟩, σ, hσ₁, hσ₂, hσ₃, hσ₄⟩, hf⟩ hb'
    obtain rfl : b' = b := hb'
    have hσ : h.dual = σ := h.dual_eq ((isBasedInvolution_iff R σ).2 ⟨hσ₁, hσ₂, hσ₃, hσ₄⟩)
    subst hσ
    rfl
  · rintro ⟨R, rfl, -⟩
    exact {
      isZPlusBasis := R.isZPlusBasis
      repr_one_nonneg := R.repr_one_nonneg
      exists_involution := ⟨R.dual, (isBasedInvolution_iff R.toZPlusRing R.dual).2
        ⟨R.dual_involutive, R.dualMap_mul, R.tau_mul_dual, R.tau_mul_of_ne⟩⟩
      finite := R.finite_index }

end Multifusion

section Iso

variable {ι ι' A A' : Type*} [Ring A] [Ring A'] {b : Basis ι ℤ A} {b' : Basis ι' ℤ A'}

/-- A ring isomorphism carries the set of basis elements of one ring onto that of the other, which
is the property `IsBasedRingIso`, exactly when it underlies an isomorphism of based rings in the
sense of `Canon.BasedRingEquiv`; the latter, which holds the bijection of the index sets, is then
unique. -/
theorem isBasedRingIso_iff (e : A ≃+* A') :
    IsBasedRingIso (Set.range b) (Set.range b') e ↔
      ∃! φ : Canon.BasedRingEquiv b b', φ.toRingEquiv = e := by
  constructor
  · intro h
    have hf : ∀ i, ∃ j, b' j = e (b i) := fun i =>
      h.subset (Set.mem_image_of_mem e (Set.mem_range_self i))
    choose f hf using hf
    have hinj : Function.Injective f := fun i j hij =>
      b.injective (e.injective (by rw [← hf, ← hf, hij]))
    have hsurj : Function.Surjective f := fun j => by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h.superset (Set.mem_range_self j)
      exact ⟨i, b'.injective ((hf i).trans hi)⟩
    refine ⟨⟨e, Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => (hf i).symm⟩, rfl, ?_⟩
    rintro ⟨e', g, hg⟩ rfl
    obtain rfl : g = Equiv.ofBijective f ⟨hinj, hsurj⟩ :=
      Equiv.ext fun i => b'.injective ((hg i).symm.trans (hf i).symm)
    rfl
  · rintro ⟨φ, rfl, -⟩
    rw [IsBasedRingIso, ← Set.range_comp, ← φ.indexEquiv.surjective.range_comp b']
    exact congrArg Set.range (funext φ.map_basis)

end Iso

section Dimension

variable {ι A : Type*} [Ring A]

/-- In a ring with a finite `ℤ`-basis, the spectrum of the real matrix of left multiplication by `x`
consists of the eigenvalues of left multiplication by `x` on the real scalar extension. -/
theorem mem_spectrum_realLeftMulMatrix_iff [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (x : A)
    (r : ℝ) : r ∈ spectrum ℝ (Canon.BasedRing.realLeftMulMatrix b x) ↔
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r := by
  have : Module.Finite ℝ (ℝ ⊗[ℤ] A) := .of_basis (Algebra.TensorProduct.basis ℝ b)
  rw [Module.End.hasEigenvalue_iff_mem_spectrum,
    ← LinearMap.spectrum_toMatrix _ (Algebra.TensorProduct.basis ℝ b),
    ZPlusRingB.toMatrix_baseChange_mul]
  rfl

variable [Finite ι]

/-- The Frobenius–Perron dimension of a basis element of a `ℤ₊`-ring of finite rank is the same in
both definitions. -/
theorem fpDim_basis_eq (R : ZPlusRing ι A) (i : ι) :
    Canon.BasedRing.fpDim R.basis (R.basis i) = R.frobeniusPerronDimBasis i := by
  classical
  have := Fintype.ofFinite ι
  rw [Canon.BasedRing.fpDim_basis]
  simp only [mem_spectrum_realLeftMulMatrix_iff]
  rfl

/-- The Frobenius–Perron dimension, as an additive map on a ring with a finite `ℤ`-basis, is the
same in both definitions. -/
theorem fpDim_eq_FPdim (b : Basis ι ℤ A) (x : A) :
    Canon.BasedRing.fpDim b x = ZPlusRingB.FPdim b x := by
  classical
  have := Fintype.ofFinite ι
  refine LinearMap.congr_fun (g := (ZPlusRingB.FPdim b).toIntLinearMap) (b.ext fun i => ?_) x
  rw [Canon.BasedRing.fpDim_basis]
  simp only [mem_spectrum_realLeftMulMatrix_iff]
  exact (ZPlusRingB.FPdim_basis_eq_sSup b i).symm

end Dimension

end Published3.Links.BasedRing
