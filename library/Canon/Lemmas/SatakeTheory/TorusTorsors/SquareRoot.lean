import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.CurveBridge.ThetaCount
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.Modules
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Cohomology

/-!
# Square roots of the canonical bundle of the projective line

The canonical bundle of the projective line has one square root up to isomorphism. It is not
trivial, and its dual is no square root.

## Main results

* `AlgebraicGeometry.projectiveLine.exists_squareRoot`
* `AlgebraicGeometry.projectiveLine.isEmpty_squareRoot_iso`
* `AlgebraicGeometry.projectiveLine.nonempty_squareRoot_iso`
* `AlgebraicGeometry.projectiveLine.isEmpty_tensorObj_dual_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands.CurveBridge

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

namespace AlgebraicGeometry.projectiveLine

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- The canonical bundle of the projective line has a square root. -/
theorem exists_squareRoot : ∃ θ : (projectiveLine k).left.Modules, IsLocallyFreeOfRank 1 θ ∧
    Nonempty (tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom) := by
  have := (isSmoothProjectiveCurve_hom k).connectedSpace
  have := isIntegral_of_connected (projectiveLine k).hom
  obtain ⟨L, hL, -⟩ := exists_thetaCharacteristics (projectiveLine k).hom
  exact ⟨L ⟨0, Nat.two_pow_pos _⟩, hL _⟩

/-- The canonical bundle of the projective line is not trivial. -/
theorem isEmpty_canonicalBundle_iso : IsEmpty
    (Scheme.canonicalBundle (projectiveLine k).hom ≅ structureModule (projectiveLine k).left) := by
  refine ⟨fun e => ?_⟩
  have := (isSmoothProjectiveCurve_hom k).connectedSpace
  have := isIntegral_of_connected (projectiveLine k).hom
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  let _ := HasDerivedCategory.standard (projectiveLine k).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨t, -⟩ := exists_trace_isPerfPair_cup (projectiveLine k).hom
  have : Subsingleton ((cohomologyFunctor (projectiveLine k).hom 1).obj (structureModule _)) :=
    subsingleton_cohomology_one_unit k
  have hs : Subsingleton (cohomologyModule (projectiveLine k).hom
      (Scheme.canonicalBundle (projectiveLine k).hom) 1) :=
    ((cohomologyFunctor (projectiveLine k).hom 1).mapIso e).toLinearEquiv.injective.subsingleton
  exact not_subsingleton k t.symm.injective.subsingleton

/-- No square root of the canonical bundle of the projective line is trivial. -/
theorem isEmpty_squareRoot_iso {θ : (projectiveLine k).left.Modules}
    (e : tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom) :
    IsEmpty (θ ≅ structureModule (projectiveLine k).left) :=
  ⟨fun φ => (isEmpty_canonicalBundle_iso k).false (e.symm ≪≫ tensorTriv φ φ)⟩

/-- The canonical bundle of the projective line has one square root up to isomorphism. -/
theorem nonempty_squareRoot_iso {θ θ' : (projectiveLine k).left.Modules}
    (hθ : IsLocallyFreeOfRank 1 θ) (hθ' : IsLocallyFreeOfRank 1 θ')
    (e : tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom)
    (e' : tensorObj θ' θ' ≅ Scheme.canonicalBundle (projectiveLine k).hom) :
    Nonempty (θ ≅ θ') := by
  have := (isSmoothProjectiveCurve_hom k).connectedSpace
  have := isIntegral_of_connected (projectiveLine k).hom
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  have : CompactSpace (projectiveLine k).left :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveLine k).hom
  have : AlgebraicGeometry.IsNoetherian (projectiveLine k).left := { }
  let _ := HasDerivedCategory.standard (projectiveLine k).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨L, -, -, hL⟩ := exists_thetaCharacteristics_cohomology (projectiveLine k).hom
  have := subsingleton_cohomology_one_unit k
  obtain ⟨i, ⟨a⟩⟩ := hL θ hθ ⟨e⟩
  obtain ⟨j, ⟨b⟩⟩ := hL θ' hθ' ⟨e'⟩
  have hs : Subsingleton (Fin (2 ^ (2 * Module.finrank k (cohomologyModule (projectiveLine k).hom
      (SheafOfModules.unit (projectiveLine k).left.ringCatSheaf) 1)))) :=
    Fin.subsingleton_iff_le_one.2 (by simp [Module.finrank_zero_of_subsingleton])
  exact ⟨a ≪≫ eqToIso (congrArg L (hs.elim i j)) ≪≫ b.symm⟩

/-- The dual of a square root of the canonical bundle of the projective line is no square root. -/
theorem isEmpty_tensorObj_dual_iso {θ : (projectiveLine k).left.Modules}
    (hθ : IsLocallyFreeOfRank 1 θ)
    (e : tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom) :
    IsEmpty (tensorObj (dual θ) (dual θ) ≅ Scheme.canonicalBundle (projectiveLine k).hom) := by
  refine ⟨fun e' => ?_⟩
  obtain ⟨a⟩ := nonempty_squareRoot_iso k hθ (isLocallyFreeOfRank_one_dual hθ) e e'
  have := isIso_dualEval (exists_frame_fin hθ)
  exact (isEmpty_canonicalBundle_iso k).false
    (e.symm ≪≫ tensorMapIso (Iso.refl θ) a ≪≫ asIso (dualEval θ))

end AlgebraicGeometry.projectiveLine

end
