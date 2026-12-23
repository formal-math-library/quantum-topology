import Canon.Lemmas.LanglandsSatake.Convolution.RelativeDimensionParts
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPairDimension
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionProductUnits
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LiftedPullback

/-!
# External products with the functions keep transposes

A smooth map with irreducible source has one relative dimension, so its inverse image keeps
transposes of classes.  The external product with the functions of an irreducible factor is the
inverse image along the projection to the other one, so it keeps them too.

## Main results

* `SatakeTheory.nonempty_lift_of_irreducibleSpace`: inverse images.
* `SatakeTheory.nonempty_lift_externalProduct_left`, `SatakeTheory.nonempty_lift_externalProduct_right`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom]

/-- A smooth map with irreducible source has one relative dimension. -/
theorem exists_smoothOfRelativeDimension_of_irreducibleSpace [IrreducibleSpace X.left] (f : X ⟶ Y)
    [Smooth f.left] : ∃ d, SmoothOfRelativeDimension d f.left := by
  obtain ⟨x⟩ : Nonempty X.left := inferInstance
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus x
  obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (f.left x)
  have h : dimensionPairLocus f (m, n) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨m', hm'⟩ := exists_mem_dimensionLocus y
    obtain ⟨n', hn'⟩ := exists_mem_dimensionLocus (f.left y)
    obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter (dimensionPairLocus f (m, n)).2
      (dimensionPairLocus f (m', n')).2 ⟨x, hm, hn⟩ ⟨y, hm', hn'⟩
    obtain rfl := dimensionLocus_unique hz.1 hz'.1
    obtain rfl := dimensionLocus_unique hz.2 hz'.2
    exact ⟨hm', hn'⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} (m - n)) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} (m - n))
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (m - n))) inferInstance
  exact ⟨m - n, (IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{u} (m - n)) (fun _ : Unit => dimensionPairLocus f (m, n))
      (by rw [h, ciSup_const])).2 fun _ => smoothOfRelativeDimension_dimensionPairLocus f (m, n)⟩

variable (X) in
/-- A smooth irreducible scheme has one dimension. -/
theorem exists_smoothOfRelativeDimension_hom [IrreducibleSpace X.left] :
    ∃ d, SmoothOfRelativeDimension d X.hom := by
  let f : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk X.hom (Category.comp_id _)
  have : Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := inferInstanceAs (Smooth (𝟙 _))
  have : Smooth f.left := ‹Smooth X.hom›
  exact exists_smoothOfRelativeDimension_of_irreducibleSpace f

variable [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The inverse image along a smooth map with irreducible source keeps transposes.** -/
theorem nonempty_lift_of_irreducibleSpace [IrreducibleSpace X.left] (f : X ⟶ Y) [Smooth f.left]
    [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)] :
    Nonempty ((dualTransposition Y).Lift (dualTransposition X) (modulePullback f)) := by
  obtain ⟨d, _⟩ := exists_smoothOfRelativeDimension_of_irreducibleSpace f
  exact nonempty_lift_modulePullback f d

/-- A functor isomorphic to the inverse image along a smooth map keeps transposes. -/
theorem nonempty_lift_of_iso {f : X ⟶ Y} {F : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X)} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (e : modulePullback f ≅ F) (d : ℕ)
    [SmoothOfRelativeDimension d f.left] :
    Nonempty ((dualTransposition Y).Lift (dualTransposition X) F) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  have := preservesFiniteLimits_of_natIso e.symm
  have := preservesFiniteColimits_of_natIso e.symm
  exact (nonempty_lift_modulePullback f d).map fun ℓ => ℓ.ofNatIso e.symm

variable (X Y) [Smooth (X ⨯ Y).hom]

/-- **The external product with the functions of an irreducible second factor keeps
transposes.** -/
theorem nonempty_lift_externalProduct_left [IrreducibleSpace Y.left] :
    Nonempty ((dualTransposition X).Lift (dualTransposition (X ⨯ Y))
      ((externalProduct X Y).flip.obj (structureModule Y))) := by
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_hom Y
  have := (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
    (isPullback_prod_left X Y).flip hd
  obtain ⟨e, -⟩ := exists_fstProductIso X Y (Iso.refl (structureModule Y))
  exact nonempty_lift_of_iso e d

/-- **The external product with the functions of an irreducible first factor keeps
transposes.** -/
theorem nonempty_lift_externalProduct_right [IrreducibleSpace X.left] :
    Nonempty ((dualTransposition Y).Lift (dualTransposition (X ⨯ Y))
      ((externalProduct X Y).obj (structureModule X))) := by
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_hom X
  have := (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
    (isPullback_prod_left X Y) hd
  obtain ⟨e, -⟩ := exists_sndProductIso X Y (Iso.refl (structureModule X))
  exact nonempty_lift_of_iso e d

end SatakeTheory

end
