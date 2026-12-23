import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPullback
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Closed points of the characteristic variety

Over an algebraically closed field the covectors at the points with values in this field are dense
in the characteristic variety, and this is closed under specialisation.

## Main results

* `MvPolynomial.exists_eval₂_ne_zero`
* `DifferentialFrame.mem_characteristicPrimes_of_le`
-/

noncomputable section

open MvPolynomial

/-- **Points with values in the ground field are dense** in the spectrum of a ring of polynomials. -/
theorem MvPolynomial.exists_eval₂_ne_zero {K R : Type*} [Field K] [IsAlgClosed K] [CommRing R]
    [Algebra K R] [Algebra.FiniteType K R] {n : ℕ} {P : Ideal (MvPolynomial (Fin n) R)}
    (hP : P.IsPrime) {s : MvPolynomial (Fin n) R} (hs : s ∉ P) :
    ∃ (q : R →ₐ[K] K) (η : Fin n → K),
      (∀ t ∈ P, eval₂ q.toRingHom η t = 0) ∧ eval₂ q.toRingHom η s ≠ 0 := by
  have : IsJacobsonRing (MvPolynomial (Fin n) R) := isJacobsonRing_of_finiteType (A := K)
  obtain ⟨Q, ⟨hPQ, hQ⟩, hsQ⟩ : ∃ Q ∈ {Q : Ideal (MvPolynomial (Fin n) R) |
      P ≤ Q ∧ Q.IsMaximal}, s ∉ Q := by
    by_contra! h
    refine hs ?_
    rw [← this.out hP.isRadical]
    exact Submodule.mem_sInf.2 h
  let := Ideal.Quotient.field Q
  have : Module.Finite K (MvPolynomial (Fin n) R ⧸ Q) := finite_of_finite_type_of_isJacobsonRing K _
  let e : (MvPolynomial (Fin n) R ⧸ Q) ≃ₐ[K] K :=
    (AlgEquiv.ofBijective (Algebra.ofId K _)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral)).symm
  let f : MvPolynomial (Fin n) R →ₐ[K] K := e.toAlgHom.comp (Ideal.Quotient.mkₐ K Q)
  let q : R →ₐ[K] K := f.comp (IsScalarTower.toAlgHom K R (MvPolynomial (Fin n) R))
  have hf : eval₂Hom q.toRingHom (fun i => f (X i)) = f.toRingHom :=
    ringHom_ext (fun r => by simp [q]) fun i => by simp
  have hf' (t : MvPolynomial (Fin n) R) : eval₂ q.toRingHom (fun i => f (X i)) t = f t :=
    RingHom.congr_fun hf t
  have hker (t : MvPolynomial (Fin n) R) : f t = 0 ↔ t ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact EmbeddingLike.map_eq_zero_iff (f := e)
  refine ⟨q, fun i => f (X i), fun t ht => ?_, ?_⟩
  · rw [hf']
    exact (hker t).2 (hPQ ht)
  · rw [hf']
    exact fun h => hsQ ((hker s).1 h)

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M : Type*} [AddCommGroup M] [Module D M]

/-- The characteristic variety is closed under specialisation. -/
theorem mem_characteristicPrimes_of_le {P Q : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hP : P ∈ Φ.characteristicPrimes M) (h : P ≤ Q) : Q ∈ Φ.characteristicPrimes M :=
  let ⟨N, G, hG, hN⟩ := hP
  ⟨N, G, hG, hN.trans h⟩

end DifferentialFrame

end
