/-
Lusztig's braid elements are invertible on the finite-dimensional modules of type 1 of the
restricted quantum group, at every unit, and conjugation by them fixes the identity.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBraidingBijective
import Canon.Lemmas.Tilting.Ribbon.LatticeClass
import Canon.Lemmas.Tilting.Ribbon.Naturality
import Canon.Lemmas.Tilting.Ribbon.QuotientPresentation

/-!
# Braid elements on modules of type 1, at every unit

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero and `s` a unit of
`k`, roots of unity included.  On a finite-dimensional module `ρ` of type 1 of the restricted
quantum group at `q = s ^ D`, Lusztig's braid element of an index `i`, written with the divided
powers `E_i^(n)`, `F_i^(n)` and the weight projections (`QuantumGroup.braidElt`), and the braid
element of the exchanged data are inverse to each other:

* `QuantumGroup.RestrictedUq.braidElt_mul_braidElt_inv`: their product is `1`;
* `QuantumGroup.RestrictedUq.braidConjugate_one`: conjugation by the braid elements along a
  word fixes the identity.

Over a domain, at a parameter that is not a root of unity, this is
`QuantumGroup.RestrictedUq.braidElt_mul_braidElt_inv_of_isDomain`.  The braid elements of a base
change of a lattice module are the images of those of the lattice module over `ℚ[T, T⁻¹]`
(`IsLatticeBaseChange.braidElt_mul_braidElt_inv`), and every finite-dimensional module of type 1
is a quotient of such a base change by a homomorphism, which intertwines the braid elements.
-/

universe u

namespace QuantumGroup.RestrictedUq

open TensorProduct

section Cons

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {B : Type*} [CommRing B]
  (s : Bˣ) {V : Type*} [AddCommGroup V] [Module B V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)

/-- Conjugation along a word with one more letter `i` in front: the conjugate along the word,
between the braid element of `i` and the braid element of the exchanged data. -/
theorem braidConjugate_cons (i : I) (w : List I) (x : Module.End B V) :
    braidConjugate C s ρ (i :: w) x =
      braidElt (qRoot C s i)
          (fun n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
          (fun n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
          (coordProj (weightProj ρ) i) * braidConjugate C s ρ w x *
        braidElt (qRoot C s i)⁻¹
          (fun n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
          (fun n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
          (fun n => coordProj (weightProj ρ) i (-n)) :=
  rfl

variable {C s ρ}

/-- If the braid element of every index is a left inverse of the braid element of the exchanged
data, conjugation by the braid elements along a word fixes the identity. -/
theorem braidConjugate_one_of_forall_mul_eq_one
    (h : ∀ i : I, braidElt (qRoot C s i)
          (fun n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
          (fun n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
          (coordProj (weightProj ρ) i) *
        braidElt (qRoot C s i)⁻¹
          (fun n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
          (fun n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
          (fun n => coordProj (weightProj ρ) i (-n)) = 1) (w : List I) :
    braidConjugate C s ρ w 1 = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [braidConjugate_cons, ih, mul_one, h i]

end Cons

section Lattice

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ} {U : Type*} [AddCommGroup U] [Module k U]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}

/-- On a base change of a lattice module, at every unit `s`, the braid element of an index and
the braid element of the exchanged data are inverse to each other: their matrices are the
images under `T ↦ s` of the matrices of the braid elements of the lattice module over
`ℚ[T, T⁻¹]`, where `T ^ D` is not a root of unity. -/
theorem IsLatticeBaseChange.braidElt_mul_braidElt_inv (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (i : I) :
    braidElt (qRoot C s i) (fun n => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (coordProj (weightProj ρ) i) *
      braidElt (qRoot C s i)⁻¹
        (fun n => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => coordProj (weightProj ρ) i (-n)) = 1 ∧
    braidElt (qRoot C s i)⁻¹
        (fun n => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => coordProj (weightProj ρ) i (-n)) *
      braidElt (qRoot C s i) (fun n => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (coordProj (weightProj ρ) i) = 1 := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  have hq := laurentT_index_pow_ne_one C hC
  obtain ⟨N, hN⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀
    (Pi.basisFun (LaurentPolynomial ℚ) (Fin n))
  have hfin := finite_support_weightProj_of_isDomain hρ₀
    (Pi.basisFun (LaurentPolynomial ℚ) (Fin n))
  have hζ : Units.map (laurentEvalAt s : LaurentPolynomial ℚ →* k) (laurentT ^ C.index) =
      s ^ C.index := map_laurentT_zpow s _
  -- the matrices of the lattice module, evaluated at `T = s`
  let Φ : Module.End (LaurentPolynomial ℚ) (Fin n → LaurentPolynomial ℚ) →+*
      Matrix (Fin n) (Fin n) k :=
    (laurentEvalAt s).mapMatrix.comp
      (LinearMap.toMatrixAlgEquiv (Pi.basisFun (LaurentPolynomial ℚ) (Fin n)) :
        Module.End (LaurentPolynomial ℚ) (Fin n → LaurentPolynomial ℚ) →+*
          Matrix (Fin n) (Fin n) (LaurentPolynomial ℚ))
  have hΦ : ∀ (c : LaurentPolynomial ℚ)
      (a : Module.End (LaurentPolynomial ℚ) (Fin n → LaurentPolynomial ℚ)),
      Φ (c • a) = laurentEvalAt s c • Φ a := by
    intro c a
    change (LinearMap.toMatrixAlgEquiv (Pi.basisFun (LaurentPolynomial ℚ) (Fin n))
        (c • a)).map (laurentEvalAt s) =
      laurentEvalAt s c • (LinearMap.toMatrixAlgEquiv
        (Pi.basisFun (LaurentPolynomial ℚ) (Fin n)) a).map (laurentEvalAt s)
    rw [map_smul]
    ext j j'
    simp
  have hE : ∀ m, LinearMap.toMatrixAlgEquiv b
        (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i m)) =
      Φ (ρ₀ (E (RootDatum.rootLattice C) (LaurentPolynomial ℚ) (laurentT ^ C.index) i m)) :=
    fun m => hb ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, m, rfl⟩))⟩
  have hF : ∀ m, LinearMap.toMatrixAlgEquiv b
        (ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i m)) =
      Φ (ρ₀ (F (RootDatum.rootLattice C) (LaurentPolynomial ℚ) (laurentT ^ C.index) i m)) :=
    fun m => hb ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, m, rfl⟩))⟩
  have hP : ∀ x, LinearMap.toMatrixAlgEquiv b (weightProj ρ x) = Φ (weightProj ρ₀ x) :=
    toMatrixAlgEquiv_weightProj_of_baseChange hζ hb hρ₀
  have hv : Units.map (laurentEvalAt s : LaurentPolynomial ℚ →* k) (qRoot C laurentT i) =
      qRoot C s i := by
    rw [qRoot, qRoot, map_pow, hζ]
  have h1 : LinearMap.toMatrixAlgEquiv b (braidElt (qRoot C s i)
        (fun m => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i m))
        (fun m => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i m))
        (coordProj (weightProj ρ) i)) =
      Φ (braidElt (qRoot C laurentT i)
        (fun m => ρ₀ (E (RootDatum.rootLattice C) (LaurentPolynomial ℚ) (laurentT ^ C.index) i m))
        (fun m => ρ₀ (F (RootDatum.rootLattice C) (LaurentPolynomial ℚ) (laurentT ^ C.index) i m))
        (coordProj (weightProj ρ₀) i)) := by
    rw [map_braidElt, ringHom_map_braidElt Φ hΦ (qRoot C laurentT i) _ _ _ N
      (fun m hm => (hN i m hm).1) (fun m hm => (hN i m hm).2), hv]
    simp only [hE, hF, map_coordProj, hP, ringHom_map_coordProj Φ _ hfin]
  have h2 : LinearMap.toMatrixAlgEquiv b (braidElt (qRoot C s i)⁻¹
        (fun m => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i m))
        (fun m => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i m))
        (fun m => coordProj (weightProj ρ) i (-m))) =
      Φ (braidElt (qRoot C laurentT i)⁻¹
        (fun m => ρ₀ (F (RootDatum.rootLattice C) (LaurentPolynomial ℚ) (laurentT ^ C.index) i m))
        (fun m => ρ₀ (E (RootDatum.rootLattice C) (LaurentPolynomial ℚ) (laurentT ^ C.index) i m))
        (fun m => coordProj (weightProj ρ₀) i (-m))) := by
    rw [map_braidElt, ringHom_map_braidElt Φ hΦ (qRoot C laurentT i)⁻¹ _ _ _ N
      (fun m hm => (hN i m hm).2) (fun m hm => (hN i m hm).1), map_inv, hv]
    simp only [hE, hF, map_coordProj, hP, ringHom_map_coordProj Φ _ hfin]
  have key := braidElt_mul_braidElt_inv_of_isDomain hq hρ₀
    (Pi.basisFun (LaurentPolynomial ℚ) (Fin n)) i
  refine ⟨(LinearMap.toMatrixAlgEquiv b).injective ?_,
    (LinearMap.toMatrixAlgEquiv b).injective ?_⟩
  · rw [map_mul, h1, h2, ← map_mul, key.1, map_one, map_one]
  · rw [map_mul, h1, h2, ← map_mul, key.2, map_one, map_one]

end Lattice

section TypeOne

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ} {U : Type*} [AddCommGroup U] [Module k U]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}

/-- **The braid elements are invertible at every unit.**  On a finite-dimensional module of
type 1 of the restricted quantum group of finite type, over a field of characteristic zero and
at every unit `s`, the braid element of an index `i` times the braid element of the exchanged
data is `1`. -/
theorem braidElt_mul_braidElt_inv [Module.Finite k U] (hC : C.IsFiniteType) (hρ : IsTypeOne ρ)
    (i : I) :
    braidElt (qRoot C s i) (fun n => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (coordProj (weightProj ρ) i) *
      braidElt (qRoot C s i)⁻¹
        (fun n => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i n))
        (fun n => coordProj (weightProj ρ) i (-n)) = 1 := by
  obtain ⟨n, π, f, hπ, hf, hfs⟩ := exists_isLatticeBaseChange_surjective hC hρ
  have hrel := isRelatedData_intertwiningPairs hπ.isTypeOne hρ hf
  obtain ⟨N, hN⟩ := hrel.exists_bound
  have h1 := braidElt_mk_braidElt_mem (intertwiningPairs f) (qRoot C s i) (hrel.e_mem i)
    (hrel.f_mem i) (hrel.coordProj_mem i) N (fun m hm => (hN i m hm).1)
    (fun m hm => (hN i m hm).2)
  have h2 := braidElt_mk_braidElt_mem (intertwiningPairs f) (qRoot C s i)⁻¹ (hrel.f_mem i)
    (hrel.e_mem i) (fun m => hrel.coordProj_mem i (-m)) N (fun m hm => (hN i m hm).1.symm)
    (fun m hm => (hN i m hm).2.symm)
  have h3 := (intertwiningPairs f).mul_mem h1 h2
  rw [Prod.mk_mul_mk, (hπ.braidElt_mul_braidElt_inv hC i).1, mem_intertwiningPairs] at h3
  refine LinearMap.ext fun u => ?_
  obtain ⟨x, rfl⟩ := hfs u
  have h4 := congrArg (fun g => g x) h3
  simp only [LinearMap.comp_apply, Module.End.one_apply] at h4
  rw [← h4, Module.End.one_apply]

/-- **Conjugation by the braid elements fixes the identity.**  On a finite-dimensional module
of type 1 of the restricted quantum group of finite type, over a field of characteristic zero
and at every unit `s`, conjugation by the braid elements along any word fixes `1`. -/
theorem braidConjugate_one [Module.Finite k U] (hC : C.IsFiniteType) (hρ : IsTypeOne ρ)
    (w : List I) : braidConjugate C s ρ w 1 = 1 :=
  braidConjugate_one_of_forall_mul_eq_one (fun i => braidElt_mul_braidElt_inv hC hρ i) w

end TypeOne

end QuantumGroup.RestrictedUq
