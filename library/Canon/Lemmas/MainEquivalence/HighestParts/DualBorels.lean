import Canon.Lemmas.SatakeCategory.DualGroup.DualIso

/-!
# Dual pinnings of other Borel subgroups

Two dual pinned groups have dual pinnings for every Borel subgroup that contains the torus of the
first.

## Main results

* `SatakeTheory.MainEquivalence.exists_isDual_toPinning`
-/

noncomputable section

universe u v

open HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H A : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A]
  [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {Pd : Pinning k A (Module.Dual ℤ Λ)}

/-- **Each Borel subgroup around the torus has a dual one.** -/
theorem exists_isDual_toPinning (hH : IsReductive k H) (hA : IsReductive k A) (hP : P.IsDual Pd)
    {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι Λ Y} [R.IsReduced]
    (F : RootDecomposition P.torus R) (b : R.Base) : ∃ Qd : Pinning k A (Module.Dual ℤ Λ),
      Qd.torus = Pd.torus ∧ (F.toPinning P.isMaximalTorus b).IsDual Qd := by
  have : Algebra.Smooth k A := hA.1
  obtain ⟨ι₁, _, R₁, b₁, hR₁, hb₁, hd₁⟩ := hP
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hb₁
  obtain ⟨_, ι₂, _, R₂, _, ⟨F₂⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hA hd₁
  obtain ⟨F₁⟩ := F₀.exists_ofHasBasedRootDatum hb₁
  obtain ⟨Fd⟩ := F₂.exists_ofHasBasedRootDatum hd₁
  obtain ⟨b', -, hb'⟩ := RootDecomposition.exists_hasBasedRootDatum
    (P := (F.toPinning P.isMaximalTorus b).toBorelTorus) F₁
  exact ⟨Fd.toPinning Pd.isMaximalTorus b'.flip, rfl, ι₁, inferInstance, R₁, b', hR₁, hb',
    Fd.hasBasedRootDatum_toPinning _ _⟩

end SatakeTheory.MainEquivalence
