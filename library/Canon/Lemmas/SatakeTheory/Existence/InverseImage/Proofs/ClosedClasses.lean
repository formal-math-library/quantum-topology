import Canon.Lemmas.SatakeTheory.Existence.InverseImage.PartInverse
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts

/-!
# Pullbacks of the crystals of direct images along closed immersions

Let a quasi-coherent D-module live on a part of one codimension of a closed smooth subscheme.  Then
the crystal of its direct image pulls back to the crystal of the module, shifted by the codimension.

## Main result

* `SatakeTheory.pullCrystalClass_dModuleClass_pushforward`.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open ClassicalLanglands (IsZeroOn dimensionPairLocus pushforwardDModule)
open DerivedGeometry.Prestack (QCoh schemeDeRham underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (e : Y.obj ⟶ Z.obj)
  [IsClosedImmersion e.left]

include hE hloc hp

/-- **The crystal of a direct image along a closed immersion** pulls back to that of the module,
where this lives over a part of one codimension. -/
theorem pullCrystalClass_dModuleClass_pushforward {d d' : ℕ} {M : DModule Y.obj}
    (hM : ∀ W : Y.obj.left.Opens, Disjoint W (dimensionPairLocus e (d, d')) → IsZeroOn M.obj W)
    {N : DModule Z.obj} (hN : Nonempty (N.obj ≅ (pushforwardDModule e).obj M.obj)) {m n : ℤ}
    (hmn : m + d = n + d') : pullCrystalClass e (dModuleClass E N m) = dModuleClass E M n := by
  have : (E Y).IsEquivalence := (hE Y).isEquivalence
  have := hloc Z
  have : QuasiCompact Y.obj.hom := Y.property.2.2
  let e' : Y ⟶ Z := ⟨e⟩
  have : IsClosedImmersion e'.hom.left := ‹_›
  obtain ⟨F, ⟨a⟩⟩ := exists_nonempty_hoObj_iso
    ((E Z).obj ((DerivedCategory.singleFunctor _ m).obj N))
  rw [← sheafClass_eq_dModuleClass_iff.2 ⟨a⟩, ← sheafClass_pullCrystal]
  have h := nonempty_partCrystal_obj_iso e'.hom (p := (d, d')) (m := m) (n := n)
    (by dsimp; omega) ((qcQuasiIso Z.obj).inverseImage (fromKFlat Z.obj)) (hp e').some hM hN a
  exact sheafClass_eq_dModuleClass_iff.2 h

end SatakeTheory

end
