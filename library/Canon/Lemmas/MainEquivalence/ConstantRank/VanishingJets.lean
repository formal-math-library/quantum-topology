import Canon.Lemmas.MainEquivalence.ConstantRank.JetModule

/-!
# Vanishing classes of first-order deformations

The classes of the first-order deformations of the closed subschemes of an affine scheme along
derivations may be zero on the maps from an object.

## Main definitions

* `SatakeTheory.MainEquivalence.idealSequence`: the extension of a quotient of a ring by the ideal.
* `SatakeTheory.MainEquivalence.HasZeroClass`: extensions.
* `SatakeTheory.MainEquivalence.HasZeroJets`: deformations.
-/

universe u

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

variable (K : Type*) {R : Type u} [CommRing K] [CommRing R] [Algebra K R] {C D : Type*}
  [Category* C] [Category* D] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasShift D ℤ]

/-- A quotient of a ring, as an extension by the ideal. -/
abbrev idealSequence (N : Ideal R) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ)
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero N).2 x.2))

theorem shortExact_idealSequence (N : Ideal R) : (idealSequence N).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
    ⟨⟨x, (Submodule.Quotient.mk_eq_zero N).1 hx⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 N.subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective

/-- The class of an extension of modules *vanishes* on the maps from `Y`: the maps from the shifts
of `Y` to the image of the quotient are zero after it. -/
def HasZeroClass (Φ : ModuleCat.{u} R ⥤ C) (T : ShortComplex (ModuleCat.{u} R)) (F : C ⥤ D)
    (Y : D) : Prop :=
  ∀ d, Triangle.mk (Φ.map T.f) (Φ.map T.g) d ∈ distTriang C →
    ∀ (i : ℤ) (g : Y⟦i⟧ ⟶ F.obj (Φ.obj T.X₃)), g ≫ F.map d = 0

/-- The classes of first-order deformations along derivations *vanish* on the maps from `Y`. -/
def HasZeroJets (Φ : ModuleCat.{u} R ⥤ C) (F : C ⥤ D) (Y : D) : Prop :=
  ∀ (δ : Derivation K R R) (I : Ideal R), HasZeroClass Φ (jetSequence δ I) F Y

end SatakeTheory.MainEquivalence
