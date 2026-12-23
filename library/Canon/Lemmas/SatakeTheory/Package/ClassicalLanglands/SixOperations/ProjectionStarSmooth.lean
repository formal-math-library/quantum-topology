import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionAdjunction
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ProjectionDualReduction

/-!
# `p^* ⊣ p_*` for a projection with smooth factor of pure dimension

If `X` has pure dimension `n`, the projection `X × Y → Y` is smooth of relative dimension `n`, so
`Lp^*[-n] ⊣ p_*`, and `p^* ⊣ p_*` follows where duality commutes with derived inverse images
along smooth maps of pure relative dimension.

## Main results

* `ClassicalLanglands.ProperComparison.smoothOfRelativeDimension_pullbackSnd`.
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holStar_adj_holPush_of_pure`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

namespace SatakePackage.ClassicalLanglands.ProperComparison

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

open SixOperations

variable {k : Type u} [Field k] (X Y : SmoothVariety k)

/-- The projection from the product with a factor of pure dimension `n` is smooth of relative
dimension `n`. -/
theorem smoothOfRelativeDimension_pullbackSnd (n : ℕ) [SmoothOfRelativeDimension n X.obj.hom] :
    SmoothOfRelativeDimension n (toSchemeHom (pullbackSnd (toPoint X) (toPoint Y))) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := n)).of_isPullback
    (isPullback_pullbackVariety (toPoint X) (toPoint Y))
    (inferInstanceAs (SmoothOfRelativeDimension n X.obj.hom))

namespace HolonomicPreservation

variable [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)
  (hA3 : ∀ {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ),
    SmoothOfRelativeDimension d (toSchemeHom f) →
    Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
      (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj))

variable {X Y}

include hA3 in
/-- **`p^* ⊣ p_*` for a factor of pure dimension.** -/
theorem nonempty_holStar_adj_holPush_of_pure [IsAlgClosed k] (n : ℕ)
    [SmoothOfRelativeDimension n X.obj.hom] :
    Nonempty (P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      P.holPush (pullbackSnd (toPoint X) (toPoint Y))) := by
  have hcomm := P.nonempty_projectionDual X Y hA3
  have : SmoothOfRelativeDimension n (pullbackSnd (toPoint X) (toPoint Y)).hom.left :=
    smoothOfRelativeDimension_pullbackSnd X Y n
  obtain ⟨e⟩ := P.nonempty_starProjectionShiftIso n hcomm
  obtain ⟨adj⟩ := nonempty_inverseImage_adjunction_directImage
    (pullbackSnd (toPoint X) (toPoint Y)).hom n
    (P := holonomicComplexes Y.obj)
    (Q := holonomicComplexes (pullbackVariety (toPoint X) (toPoint Y)).obj)
    (fun _ h => h.1.2) (fun _ h => h.1.2)
    (fun N => (holonomicComplexes _).prop_of_iso (e.app N) (P.star _ N.obj N.property))
    (fun M => P.push _ M.obj M.property)
  exact P.nonempty_projectionStarAdjunction n hcomm le_rfl le_rfl adj (Iso.refl _) (Iso.refl _)

end HolonomicPreservation

end SatakePackage.ClassicalLanglands.ProperComparison
