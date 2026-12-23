import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat

/-!
# Étale coordinates of semifree algebras

A map between semifree algebras with homology in degree zero alone is étale as soon as it takes a
coordinate of the source to an étale coordinate of the target.

## Main results

* `SatakeTheory.HeckeUnit.isEtale_algebraEdge_of_coordinate`
* `SatakeTheory.HeckeUnit.exists_zeroRingMap_eq`: maps with a given value.
-/

universe u

open CategoryTheory Opposite Simplicial CommDGAlgCat
open scoped Polynomial TensorProduct
open DerivedGeometry DerivedGeometry.Prestack ReducedPoints LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.HeckeUnit

section General

/-- A map that takes a coordinate to an étale one is étale. -/
theorem etale_of_aeval_eq {k A B O : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing O]
    [Algebra k A] [Algebra k B] [Algebra k O] {τ : A} {t₀ : O}
    (hτ : Function.Bijective (Polynomial.aeval τ : k[X] →ₐ[k] A))
    (ht : (Polynomial.aeval t₀ : k[X] →ₐ[k] O).toRingHom.Etale) (θ : O ≃ₐ[k] B) (ψ : A →ₐ[k] B)
    (h : ψ τ = θ t₀) : ψ.toRingHom.Etale := by
  let e := AlgEquiv.ofBijective _ hτ
  have hψ : ψ.comp (Polynomial.aeval τ) = θ.toAlgHom.comp (Polynomial.aeval t₀) :=
    Polynomial.algHom_ext (by simpa using h)
  have hψ' : ψ.toRingHom = (θ.toRingEquiv.toRingHom.comp
      (Polynomial.aeval t₀ : k[X] →ₐ[k] O).toRingHom).comp e.symm.toRingEquiv.toRingHom :=
    RingHom.ext fun x => (congrArg ψ (e.apply_symm_apply x)).symm.trans
      (DFunLike.congr_fun hψ (e.symm x))
  rw [hψ']
  exact RingHom.Etale.respectsIso.2 _ e.symm.toRingEquiv
    (RingHom.Etale.respectsIso.1 _ θ.toRingEquiv ht)

/-- A map of rings that isomorphisms identify with a flat one is flat. -/
theorem flat_of_square {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    {ψ : A →+* B} (hψ : ψ.Flat) (vA : A' ≃+* A) (vB : B' ≃+* B) {f : A' →+* B'}
    (h : ∀ c, ψ (vA c) = vB (f c)) : f.Flat := by
  have hf : f = (vB.symm.toRingHom.comp ψ).comp vA.toRingHom :=
    RingHom.ext fun c => (vB.symm_apply_eq.2 (h c)).symm
  rw [hf]
  exact RingHom.Flat.respectsIso.2 _ vA (RingHom.Flat.respectsIso.1 _ vB.symm hψ)

/-- An étale map is flat. -/
theorem flat_of_etale {A B : Type*} [CommRing A] [CommRing B] {ψ : A →+* B} (h : ψ.Etale) :
    ψ.Flat := by
  let := ψ.toAlgebra
  have : Algebra.Etale A B := h
  exact Algebra.Smooth.flat A B

variable {k : Type u} [CommRing k]

/-- The algebra `π₀` of an animated algebra. -/
@[reducible] def ringAt (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) A)

/-- The algebra `π₀` of a semifree algebra. -/
@[reducible] def zeroRing (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : CommAlgCat.{u} k :=
  ringAt ((toAnimated k).app (op ⦋0⦌) (algebraVertex R))

variable {R E : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The map of `π₀` of a map of semifree algebras. -/
@[reducible] def zeroRingMap (F : R.1 ⟶ E.1) : zeroRing R ⟶ zeroRing E :=
  nerve.homEquiv (((algebraEdge F).map (toAnimated k)).map (animatedAlgebras.piZero k))

variable [Algebra ℚ k]

/-- **A map with étale coordinate is étale**, when there is only homology in degree zero. -/
theorem isEtale_algebraEdge_of_coordinate
    (hR : ∀ n ≠ 0, Subsingleton (R.1.homologyModule n))
    (hE : ∀ n ≠ 0, Subsingleton (E.1.homologyModule n)) {F : R.1 ⟶ E.1} {τ : zeroRing R}
    (hτ : Function.Bijective (Polynomial.aeval τ : k[X] →ₐ[k] zeroRing R))
    {O : CommAlgCat.{u} k} {t₀ : O} (ht : (Polynomial.aeval t₀ : k[X] →ₐ[k] O).toRingHom.Etale)
    (θ : O ≅ zeroRing E) (h : (zeroRingMap F).hom τ = θ.hom.hom t₀) :
    animatedAlgebras.IsEtale ((algebraEdge F).map (toAnimated k)).edge := by
  have he := etale_of_aeval_eq hτ ht (CommAlgCat.algEquivOfIso θ) (zeroRingMap F).hom h
  exact animatedAlgebras.isEtale_algebraEdge (isFlatMap_of_subsingleton F
    (flat_of_square (flat_of_etale he) (animatedAlgebras.vertexPiZeroEquiv R)
      (animatedAlgebras.vertexPiZeroEquiv E) (animatedAlgebras.homEquiv_algebraEdge_toAnimated F))
    hR hE) he

/-- A cycle that maps to every cycle has maps with every class of `π₀` as value. -/
theorem exists_zeroRingMap_eq {τ : R.1.zeroCycles}
    (hlift : ∀ z : E.1.zeroCycles, ∃ F : R.1 ⟶ E.1, zeroCyclesMap F τ = z) (x : zeroRing E) :
    ∃ F : R.1 ⟶ E.1, (zeroRingMap F).hom
      (animatedAlgebras.vertexPiZeroEquiv R (zeroCycleClass R.1 τ)) = x := by
  obtain ⟨c, hc⟩ := (animatedAlgebras.vertexPiZeroEquiv E).surjective x
  obtain ⟨z, hz⟩ := zeroCycleClass_surjective c
  obtain ⟨F, hF⟩ := hlift z
  exact ⟨F, (animatedAlgebras.homEquiv_algebraEdge_toAnimated F _).trans
    ((congrArg (animatedAlgebras.vertexPiZeroEquiv E) ((homologyZeroMap_zeroCycleClass F τ).trans
      ((congrArg _ hF).trans hz))).trans hc)⟩

end General
end SatakeTheory.HeckeUnit
