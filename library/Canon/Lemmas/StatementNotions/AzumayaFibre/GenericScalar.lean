/-
Endomorphisms of modules that are scalars over a field above the ring.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.Module

/-!
# Endomorphisms that are scalars over a field

Let `L` be a field above a commutative ring `B`, and let `M` be a finite `B`-module whose
annihilator vanishes in `L`. If an endomorphism of `M` is a scalar over `L` and `M` is reduced at
the kernel of `B → L`, then a multiple of the endomorphism by an element outside the kernel is a
scalar.

* `StatementNotions.nontrivial_tensorProduct_of_forall_smul_eq_zero`: `L ⊗ M` is not zero.
* `StatementNotions.exists_smul_eq_smul_of_lTensor`: the scalar comes from `B`.
-/

open Module TensorProduct

namespace StatementNotions

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- The elements that vanish over the residue field of a prime where the module is reduced. -/
theorem exists_smul_eq_zero_of_one_tmul_eq_zero {p : Ideal B} [p.IsPrime]
    (hred : ∃ f ∉ p, ∀ a ∈ p, ∀ m : M, (f * a) • m = 0) {m : M}
    (hm : (1 : p.ResidueField) ⊗ₜ[B] m = 0) : ∃ s ∉ p, s • m = 0 := by
  obtain ⟨f, hf, hfp⟩ := hred
  let R := Localization.AtPrime p
  have h1 : (1 : p.ResidueField) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] m) = 0 :=
    (AlgebraTensorModule.cancelBaseChange B R p.ResidueField _ M).injective (by simp [hm])
  have h2 : (1 : R) ⊗ₜ[B] m ∈ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R (R ⊗[B] M)) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← quotTensorEquivQuotSMul_mk_one_tmul]
    exact (congrArg _ h1).trans (map_zero _)
  have h3 : IsLocalRing.maximalIdeal R ≤ (⊤ : Submodule R (R ⊗[B] M)).annihilator := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Submodule.mem_annihilator]
    intro n _
    refine (IsLocalization.map_units R (⟨f, hf⟩ : p.primeCompl)).smul_eq_zero.1 ?_
    rw [smul_smul, ← map_mul, algebraMap_smul]
    induction n with
    | zero => simp
    | add x y hx hy => rw [smul_add, hx trivial, hy trivial, add_zero]
    | tmul r m => rw [← tmul_smul, hfp a ha, tmul_zero]
  have h4 := Submodule.smul_mono_left h3 h2
  rw [Submodule.annihilator_smul] at h4
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl (TensorProduct.mk B R M 1)).1 h4
  exact ⟨s, s.2, hs⟩

variable {L : Type*} [Field L] [Algebra B L]

variable (B L) in
/-- A field above a ring lies above the residue field of a prime ideal. -/
theorem exists_algebra_residueField_prime :
    ∃ (p : Ideal B) (_ : p.IsPrime) (_ : Algebra p.ResidueField L),
      IsScalarTower B p.ResidueField L ∧ ∀ a, algebraMap B L a = 0 ↔ a ∈ p :=
  let p := RingHom.ker (algebraMap B L)
  have : p.IsPrime := RingHom.ker_isPrime _
  let f := Ideal.ResidueField.lift p (algebraMap B L) le_rfl fun _ => isUnit_iff_ne_zero.2
  ⟨p, this, f.toAlgebra, let _ := f.toAlgebra
    .of_algebraMap_eq fun b => (Ideal.ResidueField.lift_algebraMap p _ _ _ b).symm, fun _ => .rfl⟩

variable [Module.Finite B M]

/-- The base change of a finite module to a field where its annihilator vanishes is not zero. -/
theorem nontrivial_tensorProduct_of_forall_smul_eq_zero
    (hne : ∀ a : B, (∀ m : M, a • m = 0) → algebraMap B L a = 0) : Nontrivial (L ⊗[B] M) := by
  obtain ⟨p, _, _, _, hp⟩ := exists_algebra_residueField_prime B L
  have : Nontrivial (p.ResidueField ⊗[B] M) :=
    (mem_support_iff_nontrivial_residueField_tensorProduct ⟨p, inferInstance⟩).1 <|
      mem_support_iff_of_finite.2 fun a ha => (hp a).1 (hne a (Module.mem_annihilator.1 ha))
  have := FaithfullyFlat.lTensor_nontrivial p.ResidueField L (p.ResidueField ⊗[B] M)
  exact (AlgebraTensorModule.cancelBaseChange B p.ResidueField L L M).injective.nontrivial

/-- **An endomorphism that is a scalar over a field above the ring** is a fraction of scalars of the
ring. -/
theorem exists_smul_eq_smul_of_lTensor
    (hred : ∃ f, algebraMap B L f ≠ 0 ∧ ∀ a, algebraMap B L a = 0 → ∀ m : M, (f * a) • m = 0)
    (hne : ∀ a : B, (∀ m : M, a • m = 0) → algebraMap B L a = 0) {z : Module.End B M} {c : L}
    (hz : ∀ x, z.lTensor L x = c • x) :
    ∃ a b : B, algebraMap B L a ≠ 0 ∧ ∀ m, a • z m = b • m := by
  have := nontrivial_tensorProduct_of_forall_smul_eq_zero hne
  obtain ⟨p, _, _, _, hp⟩ := exists_algebra_residueField_prime B L
  simp only [ne_eq, hp] at hred ⊢
  let e := AlgebraTensorModule.cancelBaseChange B p.ResidueField L L M
  let i : M →ₗ[B] p.ResidueField ⊗[B] M := TensorProduct.mk B _ M 1
  have h1 (m : M) : (1 : L) ⊗ₜ[p.ResidueField] i (z m) = c ⊗ₜ i m :=
    e.injective (by simpa [e, i, smul_tmul'] using hz (1 ⊗ₜ m))
  -- the scalar lies in the residue field
  obtain ⟨m, hm⟩ : ∃ m : M, i m ≠ 0 := by
    by_contra! h
    refine not_subsingleton (L ⊗[B] M) (subsingleton_of_forall_eq 0 fun x => ?_)
    induction x with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul l m => simpa [e, i] using congrArg (fun n => e (l ⊗ₜ n)) (h m)
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual p.ResidueField (p.ResidueField ⊗[B] M), φ (i m) ≠ 0 := by
    simpa using (forall_dual_apply_eq_zero_iff p.ResidueField (i m)).not.2 hm
  obtain ⟨b, a, ha, hab⟩ := IsFractionRing.div_surjective (A := B ⧸ p) (φ (i (z m)) / φ (i m))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have ha' : a ∉ p := fun h => nonZeroDivisors.ne_zero ha (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hc : algebraMap B L a * c = algebraMap B L b := by
    have h2 : algebraMap p.ResidueField L (φ (i (z m))) = c * algebraMap _ L (φ (i m)) := by
      simpa [Algebra.smul_def, mul_comm] using
        congrArg (TensorProduct.rid p.ResidueField L ∘ φ.lTensor L) (h1 m)
    have h3 : c = algebraMap p.ResidueField L (φ (i (z m)) / φ (i m)) := by
      rw [map_div₀, h2, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hφ)]
    rw [h3, ← hab, map_div₀, Ideal.algebraMap_quotient_residueField_mk,
      Ideal.algebraMap_quotient_residueField_mk, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, mul_div_cancel₀ _ ((hp a).not.2 ha')]
  have h3 (n : M) : i (a • z n - b • n) = 0 := by
    refine FaithfullyFlat.tensorProduct_mk_injective (A := p.ResidueField) (B := L) _ ?_
    rw [map_zero, map_sub, map_smul, map_smul, mk_apply, tmul_sub, tmul_smul, tmul_smul, h1,
      smul_tmul', smul_tmul', Algebra.smul_def, Algebra.smul_def, hc, mul_one, sub_self]
  -- one denominator for all elements
  have h4 : ∀ n : LinearMap.range (a • z - b • 1), ∃ s ∉ p, s • n = 0 := by
    rintro ⟨_, n, rfl⟩
    obtain ⟨s, hs, h⟩ := exists_smul_eq_zero_of_one_tmul_eq_zero hred (h3 n)
    exact ⟨s, hs, Subtype.ext h⟩
  obtain ⟨s, hs, hsp⟩ := SetLike.not_le_iff_exists.1 (mt mem_support_iff_of_finite.2
    (notMem_support_iff'.2 h4 : (⟨p, inferInstance⟩ : PrimeSpectrum B) ∉ Module.support B _))
  refine ⟨s * a, s * b, (inferInstance : p.IsPrime).mul_notMem hsp ha', fun n => ?_⟩
  rw [mul_smul, mul_smul, ← sub_eq_zero, ← smul_sub]
  exact congrArg Subtype.val (Module.mem_annihilator.1 hs ⟨_, n, rfl⟩)

end StatementNotions
