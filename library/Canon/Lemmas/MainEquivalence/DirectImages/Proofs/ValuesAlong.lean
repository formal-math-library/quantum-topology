import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.MainEquivalence.DirectImages.Multiples
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.Levels.RelativeLifting

/-!
# Crystals on products given by a crystal on a prestack

A crystal `E` on `T × Spec R` may be given along a map `Spec B ⟶ T` by a crystal `F` on a prestack
`W`: smooth locally on `Spec B × Spec R` it is the value of `F` at a point of `W`, multiplied with a
crystal on `Spec B`.  For kernels of Hecke functors this point is the bundle of `Spec R`, changed by
a loop over `B`.

## Main definitions

* `SatakeTheory.MainEquivalence.IsValueAlong`: crystals that are given by `F` along a map.
* `SatakeTheory.MainEquivalence.IsTwistAlong`: the crystal on `Spec B` is invertible.
* `SatakeTheory.MainEquivalence.AgreesAlong`: covectors with the same values along `Spec R`.
* `SatakeTheory.MainEquivalence.Agrees`: covectors with the same pullback.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory LanglandsSpectral
open LanglandsStatement (testScheme testHom)
open DerivedGeometry.Prestack (isStableCategory_qcoh schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {W : ClassicalPrestack k} {R B : CommAlgCat.{u} k} {w x : W.obj}

section Covectors

/-- The universal point of an affine scheme maps to every other one. -/
abbrev toPoint {K : CommAlgCat.{u} k} (z : R ⟶ K) :
    ((Scheme.schemePoints (.of k)).obj (testScheme R)).elementsMk R (𝟙 _) ⟶
      ((Scheme.schemePoints (.of k)).obj (testScheme R)).elementsMk K (testHom z) :=
  CategoryOfElements.homMk _ _ z (Category.comp_id (testHom z))

/-- A covector `Φ` of `W` at the image of a point over `B ⊗ R` **agrees along `Spec R`** with a
covector `θ` of `Spec R` if they have the same values on the tangent vectors that vanish on `B`. -/
def AgreesAlong (ρ : B ⟶ W.p.obj w) (σ : R ⟶ W.p.obj w) (u : w ⟶ x) (Φ : Covector x)
    {z : R ⟶ W.p.obj x}
    (θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)) :
    Prop :=
  ∀ (D : tangentVectors (W.p.map u).hom) (D' : tangentVectors z.hom), (∀ b, D.1 (ρ.hom b) = 0) →
    (∀ r, D.1 (σ.hom r) = D'.1 r) → Φ.toFun u D = θ.toFun (toPoint z) D'

/-- A covector `Φ` of `W` and a covector `θ` of `Spec R` **agree** at an image of `w` if they have
the same pullback to `w`. -/
def Agrees (σ : R ⟶ W.p.obj w) (u : w ⟶ x) (Φ : Covector x) {z : R ⟶ W.p.obj x}
    (θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)) :
    Prop :=
  ∀ (D : tangentVectors (W.p.map u).hom) (D' : tangentVectors z.hom),
    (∀ r, D.1 (σ.hom r) = D'.1 r) → Φ.toFun u D = θ.toFun (toPoint z) D'

end Covectors

variable [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {T : Over (Spec (CommRingCat.of k))}
  {E : SchemeCrystals (T ⊗ testScheme R)}

/-- The crystal `E` on `T × Spec R` **is given by `F` along** a map `a : Spec B ⟶ T`, at a point `w`
of `W` over a scheme smooth over `Spec B × Spec R`: its inverse image is the value of `F` at `w`,
multiplied with a crystal on `Spec B`, compatibly with the actions of an algebra, and `w` is smooth
over `Spec B`. -/
structure IsValueAlong (γ : A →ₐ[k] End E) (α : A →ₐ[k] End F) (a : testScheme B ⟶ T)
    (ρ : B ⟶ W.p.obj w) (σ : R ⟶ W.p.obj w) : Prop where
  smooth : (Algebra.TensorProduct.productMap ρ.hom σ.hom).toRingHom.Smooth
  hasRelativeLifting : HasRelativeLifting ρ
  isMultipleBy : IsMultipleBy (colourPullback ((schemeDeRham k).map (testHom ρ)))
    (fun r => (toSheafColours _).map
      ((schemeInverse (lift (testHom ρ ≫ a) (testHom σ))).map (γ r)))
    (fun r => (toSheafColours _).map ((chartRestriction w).map (α r)))

/-- The crystal `E` on `T × Spec R` **is a twist of `F` along** a map `a : Spec B ⟶ T`, at a point
`w` of `W`: as in `IsValueAlong`, but the crystal on `Spec B` is invertible. -/
structure IsTwistAlong (γ : A →ₐ[k] End E) (α : A →ₐ[k] End F) (a : testScheme B ⟶ T)
    (ρ : B ⟶ W.p.obj w) (σ : R ⟶ W.p.obj w) : Prop where
  smooth : (Algebra.TensorProduct.productMap ρ.hom σ.hom).toRingHom.Smooth
  hasRelativeLifting : HasRelativeLifting ρ
  isMultipleBy : IsMultipleBy (ObjectProperty.ι (fun N => IsUnit (toSkeleton N)) ⋙
      colourPullback ((schemeDeRham k).map (testHom ρ)))
    (fun r => (toSheafColours _).map
      ((schemeInverse (lift (testHom ρ ≫ a) (testHom σ))).map (γ r)))
    (fun r => (toSheafColours _).map ((chartRestriction w).map (α r)))

end SatakeTheory.MainEquivalence

end
