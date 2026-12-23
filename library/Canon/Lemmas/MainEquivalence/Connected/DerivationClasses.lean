/-
The classes of the derivations of a family of Lie algebras on a curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.MainEquivalence.Connected.KernelFlag
import Mathlib.Algebra.Lie.Killing

/-!
# Classes of derivations

Let `L` be a lattice family of Lie algebras on a curve field and `D` a derivation of the generic
fibre over a derivation of the field, such as a derivation of the constants. If the lattices have
derivations `D + ad (a x)`, the adele `a` is the Kodaira–Spencer class of the family in that
direction. It is orthogonal to the brackets of sections with forms, and to nilpotent sections times
regular forms: in frames adapted to the kernels of the powers of `ad s` derivations have no trace
against `ad s`.

## Main definitions

* `CurveField.derivationAdeles`, `CurveField.derivationClasses`: the classes of derivations.

## Main results

* `CurveField.IsLatticeFamily.exists_forall_trace_add_mem`: traces against nilpotent endomorphisms.
* `CurveField.exists_orthogonal_derivationClasses`: the forms orthogonal to all classes.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*}

section Trace

variable [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- **Derivations of a bundle against a nilpotent endomorphism**: if the lattices of a family have
derivations that differ from one derivation of the generic fibre by linear maps `A x`, the traces of
`A x` against a nilpotent endomorphism of the family are bounded up to a constant. -/
theorem IsLatticeFamily.exists_forall_trace_add_mem {L : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) {δ : Derivation ℤ K K} {D : V →+ V}
    (hD : ∀ (f : K) v, D (f • v) = δ f • v + f • D v) {A : Place k K → Module.End K V}
    (hA : ∀ x, ∀ v ∈ L x, D v + A x v ∈ L x) {N : Module.End K V} (hN : IsNilpotent N)
    (hNL : ∀ x, ∀ v ∈ L x, N v ∈ L x) :
    ∃ f : K, ∀ x, LinearMap.trace K V (A x * N) + f ∈ x.ring := by
  have : FiniteDimensional K V := .of_basis hL.exists_generic.choose
  obtain ⟨n, b, hb⟩ := Module.End.exists_basis_ker_pow hN
  -- a derivation of the generic fibre that keeps the kernels of the powers
  let D' (v : V) : V := ∑ i, δ (b.repr v i) • b i
  have hD' (m : ℕ) (v : V) (hv : (N ^ m) v = 0) : (N ^ m) (D' v) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul]
    by_cases hi : (N ^ m) (b i) = 0
    · rw [hi, smul_zero]
    · rw [hb m v i hv hi, map_zero, zero_smul]
  let E : Module.End K V :=
    { toFun := fun v ↦ D v - D' v
      map_add' := fun v w ↦ by
        simp only [D', map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun f v ↦ by
        have h : D' (f • v) = δ f • v + f • D' v := by
          conv_rhs => rw [← b.sum_repr v]
          simp only [D', map_smul, Finsupp.smul_apply, smul_eq_mul, Derivation.leibniz, add_smul,
            Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Basis.repr_sum_self]
          rw [add_comm]
          simp only [mul_comm]
        rw [hD, h, RingHom.id_apply, smul_sub]
        abel }
  refine ⟨LinearMap.trace K V (E * N), fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := hL.exists_basis x
  have hr (f : K) : f ∈ x.ring ↔ f ∈ (algebraMap x.ring K).range :=
    ⟨fun hf => ⟨⟨f, hf⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  obtain ⟨p, b', hb', h'⟩ := Module.End.exists_lattice_basis_ker_pow (R := x.ring) c hN
    fun v hv ↦ by
      simp only [← hr] at hv ⊢
      exact mem_basisLattice.1 (hc ▸ hNL x v (hc ▸ hv))
  have hL' (v : V) : v ∈ L x ↔ ∀ i, b'.repr v i ∈ x.ring := by
    simp only [hc, mem_basisLattice, hr]
    exact (hb' v).symm
  rw [← map_add, ← add_mul, LinearMap.trace_eq_matrix_trace K b', Matrix.trace]
  refine sum_mem fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hi : b' i ∈ L x := (hL' _).2 fun j ↦ by
    rw [b'.repr_self, Finsupp.single_apply]
    split
    · exact one_mem x.ring
    · exact zero_mem x.ring
  have hex : ∃ m, (N ^ m) (b' i) = 0 := hN.imp fun m hm ↦ by rw [hm]; rfl
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦
    b'.ne_zero i (by simpa [h] using Nat.find_spec hex)
  have h₀ : (N ^ m) (N (b' i)) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ, ← hm]
    exact Nat.find_spec hex
  have h₁ : b'.repr (D' (N (b' i))) i = 0 :=
    h' m _ i (hD' m _ h₀) (Nat.find_min hex (by omega))
  have h₂ : ((A x + E) * N) (b' i) = (D (N (b' i)) + A x (N (b' i))) - D' (N (b' i)) := by
    change A x (N (b' i)) + (D (N (b' i)) - D' (N (b' i))) = _
    abel
  rw [h₂, map_sub, Finsupp.sub_apply, h₁, sub_zero]
  exact (hL' _).1 (hA x _ (hNL x _ hi)) i

end Trace

variable [LieRing V] [LieAlgebra K V] [Module k V] [IsScalarTower k K V]

/-- The classes of the derivations of a family of Lie algebras over derivations of the field: the
functions that correct one derivation of the generic fibre to derivations of the lattices. -/
def derivationAdeles (L : Place k K → Submodule k V) : Submodule k (Place k K → V) where
  carrier := {a | ∃ (δ : Derivation ℤ K K) (D : V →+ V),
    (∀ (f : K) v, D (f • v) = δ f • v + f • D v) ∧ ∀ x, ∀ v ∈ L x, D v + ⁅a x, v⁆ ∈ L x}
  add_mem' := by
    rintro a b ⟨δ, D, hD, ha⟩ ⟨ε, E, hE, hb⟩
    refine ⟨δ + ε, D + E, fun f v ↦ ?_, fun x v hv ↦ ?_⟩
    · simp only [AddMonoidHom.add_apply, hD, hE, Derivation.add_apply, add_smul, smul_add]
      abel
    · have h := add_mem (ha x v hv) (hb x v hv)
      rw [Pi.add_apply, add_lie, AddMonoidHom.add_apply]
      rwa [add_add_add_comm] at h
  zero_mem' := ⟨0, 0, fun f v ↦ by simp, fun x v _ ↦ by simp⟩
  smul_mem' := by
    rintro c a ⟨δ, D, hD, ha⟩
    refine ⟨algebraMap k K c • δ, (DistribSMul.toAddMonoidHom V c).comp D, fun f v ↦ ?_,
      fun x v hv ↦ ?_⟩
    · change c • D (f • v) = _ + f • c • D v
      rw [hD, smul_add, Derivation.smul_apply, smul_eq_mul, mul_smul, algebraMap_smul,
        ← algebraMap_smul K c (f • D v), ← algebraMap_smul K c (D v),
        smul_comm (algebraMap k K c) f]
    · have h := (L x).smul_mem c (ha x v hv)
      have h' : ⁅c • a x, v⁆ = c • ⁅a x, v⁆ := by
        rw [← algebraMap_smul K c (a x), smul_lie, algebraMap_smul]
      change c • D v + ⁅c • a x, v⁆ ∈ L x
      rwa [h', ← smul_add]

variable {L : Place k K → Submodule k V}

section Pairing

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k]

omit [LieRing V] [LieAlgebra K V] [Module k V] [IsScalarTower k K V] in
/-- The residues of a regular form times an adele that is bounded up to a constant. -/
theorem finsum_placeResidue_smul_eq_zero {η : Ω[K⁄k]} (hη : ∀ x, η ∈ regularForms x)
    {t : Place k K → K} {f : K} (ht : ∀ x, t x + f ∈ x.ring) :
    ∑ᶠ x, placeResidue x (t x • η) = 0 := by
  have h (x : Place k K) : placeResidue x (t x • η) = placeResidue x (-(f • η)) := by
    rw [← sub_eq_zero, ← map_sub, sub_neg_eq_add, ← add_smul]
    exact placeResidue_eq_zero (smul_mem_regularForms (ht x) (hη x))
  simp only [h]
  exact finsum_placeResidue_eq_zero _

/-- **A section times a form kills the classes of derivations.** -/
theorem formPairing_comp_ad_eq_zero (hL : IsLatticeFamily L) {φ : V →ₗ[K] Ω[K⁄k]}
    (hφ : φ ∈ dualForms L) {s : V} (hs : s ∈ H0 L) {a : adeles L}
    (ha : a.1 ∈ derivationAdeles L) : formPairing hL (φ ∘ₗ LieAlgebra.ad K V s) a = 0 := by
  obtain ⟨δ, D, -, ha⟩ := ha
  rw [formPairing_apply, ← finsum_placeResidue_eq_zero (k := k) (φ (D s))]
  refine finsum_congr fun x ↦ ?_
  rw [← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg]
  refine placeResidue_eq_zero ?_
  have h := hφ x _ (ha x s (mem_H0.1 hs x))
  rwa [map_add, ← lie_skew, map_neg, ← sub_eq_add_neg, ← neg_sub] at h

/-- **A nilpotent section times a regular form kills the classes of derivations.** -/
theorem formPairing_killingForm_eq_zero (hL : IsLatticeFamily L)
    (hLie : ∀ x, ∀ v ∈ L x, ∀ w ∈ L x, ⁅v, w⁆ ∈ L x) {s : V} (hs : s ∈ H0 L)
    (hs' : IsNilpotent (LieAlgebra.ad K V s)) {η : Ω[K⁄k]} (hη : ∀ x, η ∈ regularForms x)
    {a : adeles L} (ha : a.1 ∈ derivationAdeles L) :
    formPairing hL ((killingForm K V s).smulRight η) a = 0 := by
  obtain ⟨δ, D, hD, ha⟩ := ha
  obtain ⟨f, hf⟩ := hL.exists_forall_trace_add_mem hD (A := fun x ↦ LieAlgebra.ad K V (a.1 x))
    ha hs' fun x v hv ↦ hLie x s (mem_H0.1 hs x) v hv
  refine finsum_placeResidue_smul_eq_zero hη (f := f) fun x ↦ ?_
  rw [LieModule.traceForm_comm]
  exact hf x

/-- The classes in the first cohomology of the derivations of a family of Lie algebras. -/
def derivationClasses (L : Place k K → Submodule k V) : Submodule k (H1 L) :=
  ((derivationAdeles L).comap (adeles L).subtype).map (Submodule.mkQ _)

/-- **The forms orthogonal to the classes of derivations**: their number, and the two kinds of them
that sections give. -/
theorem exists_orthogonal_derivationClasses (hL : IsLatticeFamily L)
    (hLie : ∀ x, ∀ v ∈ L x, ∀ w ∈ L x, ⁅v, w⁆ ∈ L x)
    (hκ : ∀ x, ∀ v ∈ L x, ∀ w ∈ L x, killingForm K V v w ∈ x.ring) :
    ∃ C ≤ dualForms L, finrank k C = finrank k (H1 L ⧸ derivationClasses L) ∧
      (∀ s ∈ H0 L, ∀ φ ∈ dualForms L, φ ∘ₗ LieAlgebra.ad K V s ∈ C) ∧
      ∀ s ∈ H0 L, IsNilpotent (LieAlgebra.ad K V s) → ∀ η : Ω[K⁄k], (∀ x, η ∈ regularForms x) →
        (killingForm K V s).smulRight η ∈ C := by
  have := hL.isFiniteFamily.2
  let e : dualForms L ≃ₗ[k] Module.Dual k (H1 L) := .ofBijective _ (bijective_dualityPairing hL)
  let C₀ : Submodule k (dualForms L) := (derivationClasses L).dualAnnihilator.comap e.toLinearMap
  have hmem (φ : V →ₗ[K] Ω[K⁄k]) (hφ : φ ∈ dualForms L)
      (h : ∀ a : adeles L, a.1 ∈ derivationAdeles L → formPairing hL φ a = 0) :
      φ ∈ C₀.map (dualForms L).subtype := by
    refine ⟨⟨φ, hφ⟩, (Submodule.mem_dualAnnihilator _).2 ?_, rfl⟩
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  refine ⟨C₀.map (dualForms L).subtype, Submodule.map_subtype_le _ _, ?_, fun s hs φ hφ ↦ ?_,
    fun s hs hs' η hη ↦ ?_⟩
  · have h : C₀ = (derivationClasses L).dualAnnihilator.map e.symm.toLinearMap :=
      Submodule.comap_equiv_eq_map_symm e _
    rw [Submodule.finrank_map_subtype_eq, h, LinearEquiv.finrank_map_eq,
      ← (Submodule.dualQuotEquivDualAnnihilator _).finrank_eq, Subspace.dual_finrank_eq]
  · refine hmem _ (fun x v hv ↦ hφ x _ (hLie x s (mem_H0.1 hs x) v hv)) fun a ha ↦
      formPairing_comp_ad_eq_zero hL hφ hs ha
  · exact hmem _ (fun x v hv ↦ smul_mem_regularForms (hκ x s (mem_H0.1 hs x) v hv) (hη x))
      fun a ha ↦ formPairing_killingForm_eq_zero hL hLie hs hs' hη ha

end Pairing

end CurveField
