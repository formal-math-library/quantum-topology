import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPullback

/-!
# Points of the characteristic variety over fields

A function on the cotangent bundle vanishes on the characteristic variety of a module if it vanishes
at its points with values in fields.

## Main results

* `DifferentialFrame.mem_of_forall_isCharacteristic`: functions.
* `DifferentialFrame.sum_mem_of_forall_isCharacteristic`: symbols of fields.
-/

noncomputable section

universe u

open MvPolynomial

namespace DifferentialFrame

/-- **Functions vanish on the characteristic variety** if they vanish at its points over fields. -/
theorem mem_of_forall_isCharacteristic {k R : Type u} {D M : Type*} [CommRing k] [CommRing R]
    [Algebra k R] [Ring D] [AddCommGroup M] [Module D M] {n : ℕ} {Φ : DifferentialFrame R D n}
    {s : MvPolynomial (Fin n) R}
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (q : R →ₐ[k] K) (η : Fin n → K),
      Φ.IsCharacteristic M q.toRingHom η → eval₂ q.toRingHom η s = 0)
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)} (hP : P ∈ Φ.characteristicPrimes M) :
    s ∈ P.asIdeal := by
  let S := MvPolynomial (Fin n) R
  let K := FractionRing (S ⧸ P.asIdeal)
  let φ : S →ₐ[k] K := (IsScalarTower.toAlgHom k (S ⧸ P.asIdeal) K).comp (Ideal.Quotient.mkₐ k _)
  have hφ (s : S) : φ s = 0 ↔ s ∈ P.asIdeal := by
    refine Iff.trans ?_ Ideal.Quotient.eq_zero_iff_mem
    exact (IsFractionRing.injective (S ⧸ P.asIdeal) K).eq_iff' (map_zero _)
  let q : R →ₐ[k] K := φ.comp (IsScalarTower.toAlgHom k R S)
  have h₁ : eval₂Hom q.toRingHom (fun l ↦ φ (X l)) = φ.toRingHom :=
    ringHom_ext (fun r ↦ by simp [q]; rfl) fun l ↦ by simp
  rw [← hφ]
  refine (DFunLike.congr_fun h₁ s).symm.trans (h K q _ ?_)
  rw [IsCharacteristic, h₁]
  convert hP
  exact PrimeSpectrum.ext (Ideal.ext hφ)

/-- **Symbols of fields vanish on the characteristic variety** if they vanish at its points over
fields. -/
theorem sum_mem_of_forall_isCharacteristic {k R : Type u} {D M : Type*} [CommRing k] [CommRing R]
    [Algebra k R] [Ring D] [AddCommGroup M] [Module D M] {n : ℕ} {Φ : DifferentialFrame R D n}
    {t : Fin n → R}
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (q : R →ₐ[k] K) (η : Fin n → K),
      Φ.IsCharacteristic M q.toRingHom η → ∑ l, q (t l) * η l = 0)
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)} (hP : P ∈ Φ.characteristicPrimes M) :
    ∑ l, C (t l) * X l ∈ P.asIdeal :=
  mem_of_forall_isCharacteristic (k := k) (fun K _ _ q η hη ↦ by simpa using h K q η hη) hP

end DifferentialFrame
