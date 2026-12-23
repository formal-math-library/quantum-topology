import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.SatakeTheory.CanonicalSquareRoot

/-!
# The degree of the canonical bundle

On a smooth projective connected curve of genus `g` the canonical bundle has degree `2g - 2`, by
Serre duality and the theorem of Riemann and Roch. On the projective line its degree is `-2` and it
has no section but zero.

## Main results

* `ClassicalLanglands.CurveBridge.isLocallyFreeOfRank_one_canonicalBundle`
* `ClassicalLanglands.CurveBridge.nonempty_cohomology_zero_canonicalBundle_equiv`
* `ClassicalLanglands.CurveBridge.hasLineDegree_canonicalBundle`
* `AlgebraicGeometry.projectiveLine.hasLineDegree_canonicalBundle`
* `AlgebraicGeometry.projectiveLine.subsingleton_canonicalBundle_sections`
-/

universe w w' u

open CategoryTheory AlgebraicGeometry Opposite Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme (canonicalBundle LineClass)
open Scheme.Modules
open SatakeTheory (isLocallyFreeOfRank_one_iff)

section

variable {X : Scheme.{u}}

local instance sectionsCommRing (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    CommRing (X.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing Γ(X, U.unop))

/-- The first exterior power of a module is the module. -/
theorem nonempty_det_one_iso (M : X.Modules) : Nonempty (det M 1 ≅ M) := by
  let e : _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val 1 ≅ M.val :=
    _root_.PresheafOfModules.isoMk (fun U => ModuleCat.exteriorPower.iso₁ (M.val.obj U))
      fun U V i => ModuleCat.exteriorPower.hom_ext (M := M.val.obj U) <|
        ModuleCat.AlternatingMap.ext fun m => by
          refine (congrArg (ModuleCat.exteriorPower.iso₁ (M.val.obj V)).hom
            (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val 1 i m)).trans
              ?_
          refine (ModuleCat.exteriorPower.iso₁_hom_apply _).trans ?_
          exact (congrArg (M.val.map i) (ModuleCat.exteriorPower.iso₁_hom_apply m)).symm
  exact ⟨(_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    (asIso (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M⟩

end

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The canonical bundle of a smooth curve over a field is a line bundle. -/
theorem isLocallyFreeOfRank_one_canonicalBundle [SmoothOfRelativeDimension 1 f] :
    IsLocallyFreeOfRank 1 (canonicalBundle f) :=
  isLocallyFreeOfRank_of_frames fun x => by
    obtain ⟨U, hx, hU, ⟨b⟩⟩ := exists_omegaChart f x
    exact ⟨U, _, hx, isFrame_toOmega f hU (b.reindex (Equiv.ofUnique Unit (Fin 1)))⟩

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsIntegral X]
  [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- **Serre duality for the structure sheaf**: the sections of the canonical bundle are the dual of
the first cohomology of the structure sheaf. -/
theorem nonempty_cohomology_zero_canonicalBundle_equiv :
    Nonempty (cohomologyModule f (canonicalBundle f) 0 ≃ₗ[k]
      Dual k (cohomologyModule f (structureModule X) 1)) := by
  obtain ⟨t, ht⟩ := exists_trace_isPerfPair_cup f
  have hO : (structureModule X).IsInvertible := isInvertible_unit X
  have hω := isLocallyFreeOfRank_one_iff.1 (isLocallyFreeOfRank_one_canonicalBundle f)
  obtain ⟨-, B, hB, -⟩ := ht 1 (structureModule X) (isLocallyFreeOfRank_one_iff.2 hO)
  obtain ⟨e⟩ : Nonempty (tensorObj (dual (structureModule X)) (canonicalBundle f) ≅
      canonicalBundle f) := by
    rw [← LineClass.mk_eq_mk_iff (hL := hO.dual.tensorObj hω) (hM := hω),
      ← LineClass.mk_mul_mk hO.dual hω, ← LineClass.inv_mk hO,
      LineClass.mk_eq_one_iff.2 ⟨Iso.refl _⟩, inv_one, one_mul]
  exact ⟨((cohomologyFunctor f 0).mapIso e).toLinearEquiv.symm.trans
    (LinearEquiv.ofBijective B.flip hB.bijective_right)⟩

/-- The canonical bundle of a curve of genus `g` has degree `2g - 2`. -/
theorem hasLineDegree_canonicalBundle :
    (canonicalBundle f).HasLineDegree f
      (2 * finrank k (cohomologyModule f (structureModule X) 1) - 2) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hω := isLocallyFreeOfRank_one_canonicalBundle f
  obtain ⟨t, -⟩ := exists_trace_isPerfPair_cup f
  obtain ⟨e⟩ := nonempty_det_one_iso (canonicalBundle f)
  refine HasLineDegree.of_iso
    ⟨‹_›, ‹_›, (isLocallyFreeOfRank_one_iff.1 hω).of_iso e.symm, fun U s hs => ?_⟩ e
  have h1 := (chi_eq_sectionDegree_add f hω s hs).2.2
  obtain ⟨e₀⟩ := nonempty_cohomology_zero_canonicalBundle_equiv f
  rw [e₀.finrank_eq, Subspace.dual_finrank_eq, t.finrank_eq, finrank_self] at h1
  push_cast at h1
  linarith

end ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.projectiveLine

open ClassicalLanglands.CurveBridge
open Scheme.Modules

attribute [local instance] isSmoothProjectiveCurve_hom

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- The canonical bundle of the projective line has degree `-2`. -/
theorem hasLineDegree_canonicalBundle :
    (Scheme.canonicalBundle (projectiveLine k).hom).HasLineDegree (projectiveLine k).hom (-2) := by
  have := (isSmoothProjectiveCurve_hom k).connectedSpace
  have := isIntegral_of_connected (projectiveLine k).hom
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  let _ := HasDerivedCategory.standard (projectiveLine k).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have : Subsingleton (cohomologyModule (projectiveLine k).hom
      (structureModule (projectiveLine k).left) 1) := subsingleton_cohomology_one_unit k
  have h := ClassicalLanglands.CurveBridge.hasLineDegree_canonicalBundle (projectiveLine k).hom
  rwa [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, zero_sub] at h

/-- The canonical bundle of the projective line has no section but zero. -/
theorem subsingleton_canonicalBundle_sections :
    Subsingleton Γ(Scheme.canonicalBundle (projectiveLine k).hom, ⊤) := by
  have := (isSmoothProjectiveCurve_hom k).connectedSpace
  have := isIntegral_of_connected (projectiveLine k).hom
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  let _ := HasDerivedCategory.standard (projectiveLine k).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have : Subsingleton (cohomologyModule (projectiveLine k).hom
      (structureModule (projectiveLine k).left) 1) := subsingleton_cohomology_one_unit k
  obtain ⟨e⟩ := nonempty_cohomology_zero_canonicalBundle_equiv (projectiveLine k).hom
  exact (e.injective.comp (cohomologyZeroEquiv _ _).injective).subsingleton

end AlgebraicGeometry.projectiveLine

end
