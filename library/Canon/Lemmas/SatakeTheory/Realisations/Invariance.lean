import Canon.Lemmas.LanglandsSatake.Exact.InvariancePush
import Canon.Lemmas.LanglandsSatake.Fibre.SupportFunctor

/-!
# Invariance of the supported part of an inverse image

Let two squares over the same map `p' : X' ⟶ Y'` lie over two maps smooth of one relative dimension.
If a holonomic complex on `Y` has one inverse image along the two maps to `Y`, the cohomology of the
supported part of its inverse image to `X` is invariant along the two maps to `X`, provided that
these have the same preimage of the open.

## Main results

* `SatakeTheory.nonempty_derivedInverseImage_iso`
* `SatakeTheory.nonempty_pull_support_pull_iso`
* `SatakeTheory.isInvariantAlong_homology`
-/

noncomputable section

universe w u v

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

section Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y X' Y' : SmoothVariety k} {p : X ⟶ Y} {p' : X' ⟶ Y'} {V : X.obj.left.Opens}

variable (V) in
/-- The supported part of an inverse image commutes with inverse images along a square. -/
theorem nonempty_support_pull_iso {a : X' ⟶ X} {b : Y' ⟶ Y} (h : a ≫ p = p' ≫ b) (N : H Y) :
    Nonempty ((O.pull a).obj ((supportFunctor O V).obj ((O.pull p).obj N)) ≅
      (supportFunctor O (toSchemeHom a ⁻¹ᵁ V)).obj ((O.pull p').obj ((O.pull b).obj N))) := by
  obtain ⟨e⟩ := O.pullComp a p
  obtain ⟨e'⟩ := O.pullComp p' b
  rw [h] at e
  exact ⟨(supportPullIso O a V).app ((O.pull p).obj N) ≪≫
    (supportFunctor O _).mapIso (e.app N ≪≫ (e'.app N).symm)⟩

/-- **The inverse images of the supported part agree** along two maps with the same preimage of the
open, if those of the object agree. -/
theorem nonempty_pull_support_pull_iso {a q : X' ⟶ X} {b r : Y' ⟶ Y} (ha : a ≫ p = p' ≫ b)
    (hq : q ≫ p = p' ≫ r) (hV : toSchemeHom a ⁻¹ᵁ V = toSchemeHom q ⁻¹ᵁ V) {N : H Y}
    (e : (O.pull b).obj N ≅ (O.pull r).obj N) :
    Nonempty ((O.pull a).obj ((supportFunctor O V).obj ((O.pull p).obj N)) ≅
      (O.pull q).obj ((supportFunctor O V).obj ((O.pull p).obj N))) := by
  obtain ⟨i⟩ := nonempty_support_pull_iso O V ha N
  obtain ⟨j⟩ := nonempty_support_pull_iso O V hq N
  rw [← hV] at j
  exact ⟨i ≪≫ (supportFunctor O _).mapIso ((O.pull p').mapIso e) ≪≫ j.symm⟩

end Operations

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The derived inverse images of an invariant module agree. -/
theorem nonempty_derivedInverseImage_iso {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Z.hom] (a p : Z ⟶ X) [Smooth a.left] [Smooth p.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (h : IsInvariantAlong a p M) :
    Nonempty ((derivedInverseImage a).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (derivedInverseImage p).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := h
  obtain ⟨α⟩ := nonempty_iso_of_isUniversal (isUniversal_transferUnit a hM) hφ
  obtain ⟨β⟩ := nonempty_iso_of_isUniversal (isUniversal_transferUnit p hM) hψ
  obtain ⟨γ⟩ := nonempty_derivedInverseImage_single_iso a M
  obtain ⟨δ⟩ := nonempty_derivedInverseImage_single_iso p M
  exact ⟨γ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (α ≪≫ β.symm) ≪≫ δ.symm⟩

variable {P : HolonomicPreservation.{w} k} {X Z : SmoothVariety k} (a p : Z ⟶ X) (d : ℕ)
  [SmoothOfRelativeDimension d (toSchemeHom a)] [SmoothOfRelativeDimension d (toSchemeHom p)]
  {K : Hol.{w} X}

include d

/-- Along maps smooth of one relative dimension the extraordinary inverse images of a complex agree
exactly when the derived inverse images do. -/
theorem nonempty_holPull_iso_iff :
    Nonempty ((P.holPull a).obj K ≅ (P.holPull p).obj K) ↔
      Nonempty ((derivedInverseImage a.hom).obj K.obj ≅ (derivedInverseImage p.hom).obj K.obj) := by
  have := X.property.1
  have := Z.property.1
  have := Z.property.2.2
  have : SmoothOfRelativeDimension d a.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom a)›
  have : SmoothOfRelativeDimension d p.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom p)›
  let α := (shriekPullbackSmoothIso a.hom d).app K.obj
  let β := (shriekPullbackSmoothIso p.hom d).app K.obj
  exact ⟨fun ⟨e⟩ => ⟨(shiftFunctor _ (d : ℤ)).preimageIso
      (α.symm ≪≫ (holonomicComplexes Z.obj).ι.mapIso e ≪≫ β)⟩,
    fun ⟨e⟩ => ⟨(holonomicComplexes Z.obj).fullyFaithfulι.preimageIso
      (α ≪≫ (shiftFunctor _ (d : ℤ)).mapIso e ≪≫ β.symm)⟩⟩

/-- **The cohomology of an invariant complex is invariant.** -/
theorem isInvariantAlong_homology (e : (P.holPull a).obj K ≅ (P.holPull p).obj K) (n : ℤ) :
    IsInvariantAlong a.hom p.hom ((DerivedCategory.homologyFunctor _ n).obj K.obj) := by
  have : Smooth (toSchemeHom a) := SmoothOfRelativeDimension.smooth d _
  have : Smooth (toSchemeHom p) := SmoothOfRelativeDimension.smooth d _
  obtain ⟨e⟩ := (nonempty_holPull_iso_iff a p d).1 ⟨e⟩
  obtain ⟨ea⟩ := nonempty_homology_derivedInverseImage_iso a K.property n
  obtain ⟨ep⟩ := nonempty_homology_derivedInverseImage_iso p K.property n
  exact isInvariantAlong_of_iso_transferPullback a p (K.property.2 n).1.1
    (ep.symm ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso e.symm ≪≫ ea)

end SatakeTheory

end
