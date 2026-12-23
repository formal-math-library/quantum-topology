import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.SatakeTheory.TorusTorsors.ProjectiveLine

/-!
# Line bundles that square to the canonical bundle

The line bundles in the sense of frames are the modules that are locally isomorphic to the structure
sheaf. On the projective line only one of them squares to the canonical bundle, up to isomorphism,
and the canonical class is not killed by two.

## Main results

* `SatakeTheory.isLocallyFreeOfRank_one_iff`
* `SatakeTheory.projectiveLine_nonempty_iso`
* `SatakeTheory.projectiveLine_isEmpty_tensorObj_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module
open AlgebraicGeometry.Scheme (canonicalBundle LineClass)
open ClassicalLanglands.CurveBridge

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

namespace SatakeTheory

/-- A module is locally free of rank one if and only if it is locally isomorphic to the structure
sheaf. -/
theorem isLocallyFreeOfRank_one_iff {X : Scheme.{u}} {L : X.Modules} :
    IsLocallyFreeOfRank 1 L ↔ L.IsInvertible :=
  ⟨IsLocallyFreeOfRank.isInvertible, fun h => isLocallyFreeOfRank_of_frames fun x => by
    obtain ⟨U, hxU, e, he⟩ := h.exists_isGenerator x
    exact ⟨U, _, hxU, isGenerator_iff_isFrame.1 he⟩⟩

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- Two line bundles on the projective line that square to the canonical bundle are isomorphic. -/
theorem projectiveLine_nonempty_iso {θ θ' : (projectiveLine k).left.Modules}
    (h : IsLocallyFreeOfRank 1 θ) (h' : IsLocallyFreeOfRank 1 θ')
    (e : tensorObj θ θ ≅ canonicalBundle (projectiveLine k).hom)
    (e' : tensorObj θ' θ' ≅ canonicalBundle (projectiveLine k).hom) : Nonempty (θ ≅ θ') := by
  have := (projectiveLine.isSmoothProjectiveCurve_hom k).connectedSpace
  have := isIntegral_of_connected (projectiveLine k).hom
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  have : CompactSpace (projectiveLine k).left :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveLine k).hom
  have : AlgebraicGeometry.IsNoetherian (projectiveLine k).left := ⟨⟩
  let _ := HasDerivedCategory.standard (projectiveLine k).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have : Subsingleton (cohomologyModule (projectiveLine k).hom
      (SheafOfModules.unit (projectiveLine k).left.ringCatSheaf) 1) :=
    projectiveLine.subsingleton_cohomology_one_unit k
  obtain ⟨L, -, -, hL⟩ := exists_thetaCharacteristics_cohomology (projectiveLine k).hom
  obtain ⟨i, ⟨a⟩⟩ := hL θ h ⟨e⟩
  obtain ⟨j, ⟨b⟩⟩ := hL θ' h' ⟨e'⟩
  have := Fin.subsingleton_iff_le_one.2 (show 2 ^ (2 * finrank k (cohomologyModule
    (projectiveLine k).hom (SheafOfModules.unit (projectiveLine k).left.ringCatSheaf) 1)) ≤ 1 by
      rw [finrank_zero_of_subsingleton, mul_zero, pow_zero])
  obtain rfl := Subsingleton.elim i j
  exact ⟨a ≪≫ b.symm⟩

/-- The square of the canonical bundle of the projective line is not trivial. -/
theorem projectiveLine_isEmpty_tensorObj_iso :
    IsEmpty (tensorObj (canonicalBundle (projectiveLine k).hom)
      (canonicalBundle (projectiveLine k).hom) ≅ structureModule (projectiveLine k).left) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨θ, hθ, ⟨a⟩⟩ := projectiveLine.exists_squareRoot k
  have hθ' := hθ.isInvertible
  have hω := (hθ'.tensorObj hθ').of_iso a
  have ha : LineClass.mk θ hθ' * LineClass.mk θ hθ' = LineClass.mk _ hω :=
    LineClass.mk_eq_mk_iff.2 ⟨a⟩
  have he : LineClass.mk _ hω * LineClass.mk _ hω = 1 := LineClass.mk_eq_one_iff.2 ⟨e⟩
  have key : LineClass.mk (tensorObj θ _) (hθ'.tensorObj hω) *
      LineClass.mk (tensorObj θ _) (hθ'.tensorObj hω) = LineClass.mk _ hω := by
    rw [← LineClass.mk_mul_mk hθ' hω, mul_mul_mul_comm, he, mul_one, ha]
  obtain ⟨b⟩ := LineClass.mk_eq_mk_iff.1 key
  obtain ⟨i⟩ := projectiveLine_nonempty_iso k hθ
    (isLocallyFreeOfRank_one_iff.2 (hθ'.tensorObj hω)) a b
  have hi := LineClass.mk_eq_mk_iff (hL := hθ') (hM := hθ'.tensorObj hω) |>.2 ⟨i⟩
  rw [← LineClass.mk_mul_mk hθ' hω, eq_comm, mul_eq_left] at hi
  obtain ⟨j⟩ := LineClass.mk_eq_one_iff.1 hi
  exact (projectiveLine.isEmpty_canonicalBundle_iso k).false j

end SatakeTheory

end
