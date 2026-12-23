import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ProjectionDualReduction

/-!
# Duality and inverse image along the map to the point

A smooth variety `X` is its product with the point, by a map smooth of relative dimension zero.
So if duality commutes with derived inverse images along maps smooth of pure relative dimension,
hence along all projections, it commutes with the derived inverse image along `X ⟶ pt`.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_pointDual`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

namespace SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)
  (hA3 : ∀ {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ),
    SmoothOfRelativeDimension d (toSchemeHom f) →
    Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
      (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj))

include P hA3 in
/-- If duality commutes with derived inverse images along a map `q` and along a projection `p`,
then it does along `q ≫ p`. -/
theorem nonempty_dual_comp_pullbackSnd {X Y U : SmoothVariety k} {d : ℕ}
    (q : U ⟶ pullbackVariety (toPoint X) (toPoint Y))
    (hq : SmoothOfRelativeDimension d (toSchemeHom q)) :
    Nonempty ((holonomicComplexes Y.obj).ι.op ⋙
        (derivedInverseImage (q ≫ pullbackSnd (toPoint X) (toPoint Y)).hom).op ⋙ duality U.obj ≅
      (holonomicComplexes Y.obj).ι.op ⋙ duality Y.obj ⋙
        derivedInverseImage (q ≫ pullbackSnd (toPoint X) (toPoint Y)).hom) := by
  let p := pullbackSnd (toPoint X) (toPoint Y)
  obtain ⟨c⟩ := P.nonempty_projectionDual X Y hA3
  obtain ⟨a⟩ := hA3 q d hq
  let F := P.holProjectionInverse X Y
  let e := P.holProjectionInverseιIso X Y
  let b := Functor.isoWhiskerLeft (ObjectProperty.ιOfLE (inf_le_left :
    holonomicComplexes Y.obj ≤ DerivedCategory.TStructure.t.bounded))
    (derivedInverseImageCompIso q.hom p.hom)
  exact ⟨Functor.isoWhiskerRight (NatIso.op b) (duality U.obj) ≪≫
    Functor.isoWhiskerRight (NatIso.op (Functor.isoWhiskerRight e
      (derivedInverseImage q.hom)).symm).symm (duality U.obj) ≪≫
    Functor.isoWhiskerLeft F.op a.symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (NatIso.op e.symm) (duality _) ≪≫ c)
      (derivedInverseImage q.hom) ≪≫
    Functor.isoWhiskerLeft (P.holDual Y) b⟩

include P hA3 in
/-- **Duality commutes with the derived inverse image along the map to the point.** -/
theorem nonempty_pointDual (X : SmoothVariety k) :
    Nonempty ((holonomicComplexes (point (k := k)).obj).ι.op ⋙
        (derivedInverseImage (toPoint X).hom).op ⋙ duality X.obj ≅
      (holonomicComplexes (point (k := k)).obj).ι.op ⋙ duality (point (k := k)).obj ⋙
        derivedInverseImage (toPoint X).hom) := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_lift (toPoint X) (toPoint point) (𝟙 X) (toPoint X)
    ((Category.id_comp _).trans
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Category.comp_id _).symm)))
  rw [← hq₂]
  refine P.nonempty_dual_comp_pullbackSnd hA3 (d := 0) q ?_
  have h₁ : IsIso (toSchemeHom (toPoint (point (k := k)))) :=
    inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of k))))
  have h₂ : IsIso (toSchemeHom (pullbackFst (toPoint X) (toPoint point))) :=
    (isPullback_pullbackVariety (toPoint X) (toPoint point)).isIso_fst_of_isIso
  have h₃ : IsIso (toSchemeHom q) :=
    have : IsIso (toSchemeHom q ≫ toSchemeHom (pullbackFst (toPoint X) (toPoint point))) := by
      rw [show toSchemeHom q ≫ toSchemeHom (pullbackFst (toPoint X) (toPoint point)) = 𝟙 _ from
        congrArg toSchemeHom hq₁]
      infer_instance
    IsIso.of_isIso_comp_right _ (toSchemeHom (pullbackFst (toPoint X) (toPoint point)))
  infer_instance

end SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation
