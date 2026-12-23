import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionAdjunction
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.BoundedCohomology
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentDuality
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentInverseImage
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.DualityUniversal

/-!
# The direct image along a smooth proper map as a universal object

Let `f : X ⟶ Y` be a proper map of smooth varieties, smooth of relative dimension `d`.  Then
`Lf^*[-d]` is left adjoint to `f_*`, duality commutes with `Lf^*` on coherent complexes and with
`f_*` on holonomic ones.  So for a holonomic complex `M` the maps from `f_* M` to a bounded coherent
complex `N` are the maps from `M` to `f^! N = Lf^* N[d]`.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Mustaţă, D-modules and singularities, Proposition 6.60; Theorem 6.59.

## Main results

* `SatakeTheory.exists_universalArrow_directImage`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake Opposite
  ClassicalLanglands.ProperComparison ClassicalLanglands.SixOperations DerivedCategory

namespace SatakeTheory

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

section

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth X.hom] [Smooth Y.hom] [Smooth f.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]

/-- **`Lf^*` is left adjoint to `RHom(D_{X→Y}, -)`** for a smooth map `f`. -/
def derivedInverseImageAdjunction :
    derivedInverseImage f ⊣ kInjectiveDerived (transferBimodule f).sheafHom :=
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  RelativeBimodule.derivedSheafTensorAdjunction.ofNatIsoLeft
    (RelativeBimodule.derivedTensorIsoOfExact (constantsHom Y) (transferBimodule f)).symm

/-- `Lf^*[-d]` is left adjoint to `RHom(D_{X→Y}, -)[d]`. -/
def shiftedInverseImageAdjunction (d : ℤ) :
    derivedInverseImage f ⋙ shiftFunctor _ (-d) ⊣
      kInjectiveDerived (transferBimodule f).sheafHom ⋙ shiftFunctor _ d :=
  ((derivedInverseImageAdjunction f).comp
    (shiftEquiv' _ (-d) d (neg_add_cancel _)).toAdjunction).ofNatIsoRight
      ((kInjectiveDerived (transferBimodule f).sheafHom).commShiftIso d)

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
/-- Duality is bijective on maps from a holonomic complex to a bounded coherent one. -/
theorem bijective_duality_map_of_holonomic {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {A B : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : holonomicComplexes X A) (hB : boundedHomologyIn IsCoherentDModule B) :
    Function.Bijective fun φ : A ⟶ B => (duality X).map φ.op :=
  have h : ∀ {C}, holonomicComplexes X C → IsIso ((biduality X).app C) :=
    fun hC => isIso_biduality_app X _ ⟨hC.1, fun i => (hC.2 i).1⟩
  bijective_duality_map (biduality X) (h hA) (isIso_biduality_app X B hB)
    (h (holonomicComplexes_duality X A hA))

/-- Where the direct image along a smooth map commutes with duality, maps from `f_* M` to bounded
coherent complexes `N` are maps from `M` to `Lf^* N[d]`. -/
theorem exists_universalArrow_of_duality_directImage {X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom] (d : ℕ) [SmoothOfRelativeDimension d f.left]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hM : holonomicComplexes X M)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hK : holonomicComplexes Y K)
    (δ : (directImage f).obj ((duality X).obj (op M)) ≅ (duality Y).obj (op K)) :
    ∃ η : M ⟶ (derivedInverseImage f ⋙ shiftFunctor _ (d : ℤ)).obj K,
      ∀ N, boundedHomologyIn (IsCoherentDModule (X := Y)) N →
        Function.Bijective fun φ : K ⟶ N =>
          η ≫ (derivedInverseImage f ⋙ shiftFunctor _ (d : ℤ)).map φ := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have hDM := holonomicComplexes_duality X M hM
  obtain ⟨e⟩ := nonempty_minus_derivedSheafHom_iso_directImage f d
  obtain ⟨α⟩ := nonempty_duality_shiftedInverseImage_iso f d
    (P := boundedHomologyIn (IsCoherentDModule (X := Y))) fun _ h => h
  exact exists_universalArrow_of_duality (shiftedInverseImageAdjunction f d) _ α
    ⟨hK.1, fun i => (hK.2 i).1⟩ (e.app ⟨_, hDM.1.2⟩ ≪≫ δ)
    (fun N hN => bijective_duality_map_of_holonomic hK hN) fun N hN =>
      bijective_duality_map_of_holonomic hM
        ((boundedHomologyIn _).le_shift _ _ (boundedCoherent_derivedInverseImage f hN))

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The direct image along a smooth proper map**: maps from `f_* M` to bounded coherent
complexes `N` are maps from `M` to `Lf^* N[d]`. -/
theorem exists_universalArrow_directImage {X Y : SmoothVariety k} (f : X ⟶ Y)
    [IsProper (toSchemeHom f)] (d : ℕ) [hd : SmoothOfRelativeDimension d (toSchemeHom f)]
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    (hM : holonomicComplexes X.obj M) :
    ∃ η : M ⟶ (derivedInverseImage f.hom ⋙ shiftFunctor _ (d : ℤ)).obj
        ((directImage f.hom).obj M),
      ∀ N, boundedHomologyIn (IsCoherentDModule (X := Y.obj)) N →
        Function.Bijective fun φ : (directImage f.hom).obj M ⟶ N =>
          η ≫ (derivedInverseImage f.hom ⋙ shiftFunctor _ (d : ℤ)).map φ :=
  have := X.property.1
  have := Y.property.1
  have : SmoothOfRelativeDimension d f.hom.left := hd
  exists_universalArrow_of_duality_directImage f.hom d hM (holonomicPreservation.push f M hM)
    (nonempty_duality_directImage_iso f M hM).some

end SatakeTheory

end
