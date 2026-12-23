import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactGenerators
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WeightGenerators

/-!
# The colours with weights generate

Each sheaf on the local systems of a Levi subgroup lies in every localizing subcategory that
contains the colours with weights.

## Main results

* `SatakeTheory.MainEquivalence.localizingClosure_isWeightColour`: the colours with weights generate.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack HopfAlgebra LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  _root_.MainEquivalence Triangulated

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj}

/-- **Colours with weights generate** the sheaves on the local systems of a Levi subgroup. -/
theorem localizingClosure_isWeightColour (hH : IsReductive k H) {T : BorelTorus k H Λ}
    (hD : IsLeviDatum T.torus l π ι ρ ζ) (hηM : IsClassifyingStack k B ηM)
    (N : StableHomotopy (isStableCategory_qcoh (localSystems X BM))) :
    ObjectProperty.localizingClosure.{u} (fun E => ∃ d, IsWeightColour X ηM ζ d E) N := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have : Algebra.Smooth k B := hB.1
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BM))) :=
    (StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh _)
      (isPerfectArtinStack_localSystems hB hηM).2.1).1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BM)) (isCocomplete_qcoh _)
  obtain ⟨I, E, d, hE, hc, h₀⟩ := exists_weightGenerators X hH hD hηM
  intro 𝒬 _ h𝒬
  obtain ⟨M, Z, f, g, h, hT, hM, hZ⟩ := exists_colocalization E hc N
  have hZ₀ : IsZero Z := h₀ Z fun i => ⟨fun a b => (cancel_epi ((shiftFunctorZero _ ℤ).hom.app
    (E i))).1 (((rightOrthogonal_localizing_iff E Z).1 hZ i 0 _).trans
      ((rightOrthogonal_localizing_iff E Z).1 hZ i 0 _).symm)⟩
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ₀
  exact 𝒬.prop_of_iso (asIso f) (localizing_le E 𝒬 (fun i => h𝒬 _ ⟨d i, hE i⟩) _ hM)

end SatakeTheory.MainEquivalence

end
