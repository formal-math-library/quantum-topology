/-
The Azumaya locus of an affine almost Azumaya algebra is open, dense and not empty.
-/
import Canon.Lemmas.RingTheory.Azumaya
import Canon.Lemmas.RingTheory.FiniteOverCenter
import Canon.Lemmas.Unicity.Generic
import Canon.RingTheory.AlmostAzumaya
import Canon.RingTheory.AzumayaLocus
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# The Azumaya locus of an affine almost Azumaya algebra

Let `A` be an affine almost Azumaya algebra over an algebraically closed field `k`: a prime
algebra of finite type that is a finitely generated module over its centre `Z`.  The centre is
then a domain of finite type over `k`, so its residue fields at maximal ideals are copies of `k`.
A maximal ideal `m` of `Z` lies in the Azumaya locus of `A`, the fibre of `A` at `m` being the
algebra of square matrices of size the PI-degree, exactly when the localisation of `A` at `m` is
an Azumaya algebra over the local ring of `Z` at `m`.  The set of these points is open, and it
contains every maximal ideal that avoids one nonzero element of `Z`.  Hence the Azumaya locus is
open and dense in the maximal spectrum of `Z`, and it is not empty.

## Main results

* `Unicity.isAlgClosed_residueField_of_finiteType`: the residue fields of a commutative algebra
  of finite type over an algebraically closed field at its maximal ideals are algebraically
  closed.
* `Unicity.mem_azumayaLocus_iff_isAzumaya_atPrime`: the Azumaya locus of a ring in terms of the
  localisations at the maximal ideals of the centre.
* `Unicity.isOpen_dense_nonempty_azumayaLocus`: the Azumaya locus of an affine almost Azumaya
  algebra over an algebraically closed field is open, dense and not empty.
-/

open scoped TensorProduct

namespace Unicity

/-- A field that is isomorphic, as a ring, to an algebraically closed field is algebraically
closed; the two fields may lie in different universes. -/
theorem isAlgClosed_of_ringEquiv {k K : Type*} [Field k] [Field K] [IsAlgClosed k]
    (e : k ≃+* K) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun p _ hp => ?_
  have hq : (p.map (e.symm : K →+* k)).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact (Polynomial.degree_pos_of_irreducible hp).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hq
  refine ⟨e x, ?_⟩
  have h := congrArg (e : k →+* K) hx.eq_zero
  rwa [Polynomial.eval_map, Polynomial.hom_eval₂, RingEquiv.comp_symm,
    Polynomial.eval₂_id, map_zero] at h

/-- **Nullstellensatz.**  The residue field of a commutative algebra of finite type over an
algebraically closed field `k` at a maximal ideal is algebraically closed: it is a copy of
`k`. -/
theorem isAlgClosed_residueField_of_finiteType (k : Type*) [Field k] [IsAlgClosed k]
    {Z : Type*} [CommRing Z] [Algebra k Z] [Algebra.FiniteType k Z] (m : Ideal Z)
    [m.IsMaximal] : IsAlgClosed m.ResidueField := by
  let _ := Ideal.Quotient.field m
  have h1 : Algebra.FiniteType k (Z ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have h2 : Module.Finite k (Z ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  have h3 : Function.Bijective (algebraMap k (Z ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact isAlgClosed_of_ringEquiv ((RingEquiv.ofBijective _ h3).trans
    (RingEquiv.ofBijective _ m.bijective_algebraMap_quotient_residueField))

/-- **The Azumaya locus in terms of localisations.**  Let `A` be a ring that is a finitely
generated module over its centre `Z`, an integral domain, and `m` a maximal ideal of `Z` with
algebraically closed residue field.  Then `m` lies in the Azumaya locus of `A` along the
inclusion of `Z` exactly when the localisation of `A` at `m` is an Azumaya algebra over the
localisation of `Z` at `m`. -/
theorem mem_azumayaLocus_iff_isAzumaya_atPrime {A : Type*} [Ring A]
    [IsDomain (Subring.center A)] [Module.Finite (Subring.center A) A]
    (m : MaximalSpectrum (Subring.center A)) [IsAlgClosed m.asIdeal.ResidueField] :
    m ∈ RingHom.azumayaLocus (Subring.center A).subtype ↔
      IsAzumaya (Localization.AtPrime m.asIdeal)
        (Localization.AtPrime m.asIdeal ⊗[Subring.center A] A) := by
  have key : ∀ h, (Subring.center A).subtype.toAlgebra' h =
      (inferInstance : Algebra (Subring.center A) A) :=
    fun h => Algebra.algebra_ext _ _ fun r => rfl
  have hD : Ring.piDegreeB A = Nat.sqrt (Module.finrank (FractionRing (Subring.center A))
      (FractionRing (Subring.center A) ⊗[Subring.center A] A)) := rfl
  constructor
  · rintro ⟨h, hA⟩
    rw [key h] at hA
    obtain ⟨e⟩ := (Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField m.asIdeal A _).mp hA
    have hpos : 0 < Module.finrank (FractionRing (Subring.center A))
        (FractionRing (Subring.center A) ⊗[Subring.center A] A) :=
      IsAzumaya.finrank_fractionRing_tensorProduct_pos A Subtype.val_injective
    have hne : NeZero (Ring.piDegreeB A) := ⟨by
      rw [hD]
      exact (Nat.sqrt_pos.2 hpos).ne'⟩
    refine IsAzumaya.atPrime_tensorProduct_of_algEquiv_matrix m.asIdeal A (Ring.piDegreeB A) ?_ e
    rw [hD]
    exact Nat.sqrt_le' _
  · intro h
    have h0 : ∀ (b : Subring.center A) (a : A), Commute ((Subring.center A).subtype b) a :=
      fun b a => (Subring.mem_center_iff.mp b.2 a).symm
    refine ⟨h0, ?_⟩
    rw [key h0]
    exact (Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField m.asIdeal A _).mpr
      (IsAzumaya.nonempty_algEquiv_matrix_sqrt_finrank m.asIdeal A h)

/-- **The Azumaya locus of an affine almost Azumaya algebra.**  Let `A` be an affine almost
Azumaya algebra over an algebraically closed field `k`: a prime `k`-algebra of finite type that
is a finitely generated module over its centre `Z`.  The Azumaya locus of `A`, the set of
maximal ideals of `Z` at which the fibre of `A` is the algebra of `D × D` matrices, `D` the
PI-degree of `A`, is open and dense in the maximal spectrum of `Z`, and it is not empty. -/
theorem isOpen_dense_nonempty_azumayaLocus (k : Type*) [Field k] [IsAlgClosed k] {A : Type*}
    [Ring A] [Algebra k A] (hA : IsAffineAlmostAzumaya k A) :
    IsOpen (Algebra.azumayaLocus k A) ∧ Dense (Algebra.azumayaLocus k A) ∧
      (Algebra.azumayaLocus k A).Nonempty := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := hA
  have hfin' : Module.Finite (Subring.center A) A :=
    Module.Finite.subringCenter_of_subalgebraCenter k A
  have hft : Algebra.FiniteType k (Subalgebra.center k A) := by
    obtain ⟨s, hs⟩ := hfin
    exact finiteType_center_of_span_eq_top k A s hs
  have hdom : IsDomain (Subring.center A) := isDomain_subringCenter_of_prime hp
  have hJ : IsJacobsonRing (Subalgebra.center k A) := isJacobsonRing_of_finiteType (A := k)
  have hJ' : IsJacobsonRing (Subring.center A) := hJ
  have hres : ∀ m : MaximalSpectrum (Subalgebra.center k A),
      IsAlgClosed m.asIdeal.ResidueField := fun m =>
    have := m.isMaximal
    isAlgClosed_residueField_of_finiteType k m.asIdeal
  have hloc : Algebra.azumayaLocus k A =
      {m : MaximalSpectrum (Subring.center A) | IsAzumaya (Localization.AtPrime m.asIdeal)
        (Localization.AtPrime m.asIdeal ⊗[Subring.center A] A)} := by
    ext m
    exact @mem_azumayaLocus_iff_isAzumaya_atPrime A _ hdom hfin' m (hres m)
  have hdense : Dense (Algebra.azumayaLocus k A) := by
    rw [hloc]
    exact dense_setOf_isAzumaya_atPrime_center hp
  refine ⟨?_, hdense, ?_⟩
  · rw [hloc]
    exact isOpen_setOf_isAzumaya_atPrime_center hp
  · obtain ⟨I, hI⟩ := Ideal.exists_maximal (Subring.center A)
    have : Nonempty (MaximalSpectrum (Subring.center A)) := ⟨⟨I, hI⟩⟩
    exact hdense.nonempty

end Unicity
