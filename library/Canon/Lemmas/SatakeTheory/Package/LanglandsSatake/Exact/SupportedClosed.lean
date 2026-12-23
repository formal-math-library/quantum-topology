import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SectionTriangle
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# Complexes supported in a closed subvariety

By Kashiwara a holonomic complex which vanishes off the image of a closed immersion is the direct
image of its extraordinary inverse image: the counit becomes invertible after restriction to the
subvariety and to the complement, and points detect zero.

## Main results

* `LanglandsSatake.nonempty_push_pull_iso_of_vanishesOn`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A rational point whose image lies in the range of a closed immersion factors through it. -/
theorem exists_point_lift {X Y : SmoothVariety k} (g : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom g)] (y : point (k := k) ⟶ Y)
    (hy : pointImage y ∈ Set.range (toSchemeHom g)) :
    ∃ x : point ⟶ X, x ≫ g = y := by
  have := X.property.1
  have := Y.property.1
  obtain ⟨x₀, hx₀⟩ := hy
  have hy' : (pointEquivClosedPoint Y.obj.hom ⟨toSchemeHom y, Over.w y.hom⟩).1 = pointImage y :=
    congrArg (toSchemeHom y) (Subsingleton.elim (α := (point (k := k)).obj.left) _ _)
  have hclosed : IsClosed ({x₀} : Set X.obj.left) := by
    have h := (pointEquivClosedPoint Y.obj.hom ⟨toSchemeHom y, Over.w y.hom⟩).2
    rw [hy', ← hx₀] at h
    have h' := h.preimage (toSchemeHom g).continuous
    rwa [show (toSchemeHom g).base ⁻¹' {toSchemeHom g x₀} = {x₀} from
      Set.ext fun p => ⟨fun hp => (toSchemeHom g).isClosedEmbedding.injective hp,
        fun hp => congrArg (toSchemeHom g) hp⟩] at h'
  let x : point (k := k) ⟶ X :=
    ObjectProperty.homMk (Over.homMk (pointOfClosedPoint X.obj.hom x₀ hclosed)
      (pointOfClosedPoint_comp _ _ hclosed))
  refine ⟨x, ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq Y.obj.hom (Over.w (x ≫ g).hom) (Over.w y.hom) ?_))⟩
  exact (congrArg (toSchemeHom g) (pointOfClosedPoint_apply X.obj.hom x₀ hclosed
    (IsLocalRing.closedPoint k))).trans (hx₀.trans
      (congrArg (toSchemeHom y) (Subsingleton.elim (α := (point (k := k)).obj.left) _ _)))

variable (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include I in
/-- **A holonomic complex vanishing off the image of a closed immersion comes from it.** If `M`
vanishes on an open `U` which together with the image of `g` covers the variety, then `g_* g^! M`
is `M`. -/
theorem nonempty_push_pull_iso_of_vanishesOn {X Y : SmoothVariety k} (g : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom g)] (U : Y.obj.left.Opens)
    (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom g)) {M : Hol.{w} Y}
    (hM : I.operations.vanishesOn Y U M) :
    Nonempty ((P.holPush g).obj ((P.holPull g).obj M) ≅ M) := by
  let O := I.operations
  obtain ⟨adj, hu⟩ := I.closedAdj g ‹_›
  suffices IsIso (adj.counit.app M) from ⟨asIso (adj.counit.app M)⟩
  have hpush : O.vanishesOn Y U ((P.holPush g).obj ((P.holPull g).obj M)) :=
    O.vanishesOn_push g (O.vanishesOn_pull g hM)
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle (adj.counit.app M)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 ?_
  refine IsZero.of_full_of_faithful_of_isZero (holonomicComplexes Y.obj).ι _
    (isZero_of_shriekPullback_at_points C.property fun y => ?_)
  refine (holonomicComplexes (point (k := k)).obj).ι.map_isZero (X := (O.pull y).obj C) ?_
  rcases hU (pointImage y) with hy | hy
  · obtain ⟨y', rfl⟩ := exists_lift_openInclusion y hy
    exact ((O.pull y').map_isZero
        (Triangle.isZero₃_of_isIso₁ _ ((O.pull (openInclusion Y U)).map_distinguished _ hT)
      ⟨0, IsZero.eq_of_src hpush _ _, IsZero.eq_of_src hM _ _⟩)).of_iso
        ((O.pullComp y' (openInclusion Y U)).some.app C).symm
  · obtain ⟨x, rfl⟩ := exists_point_lift g y hy
    have hiso : IsIso ((O.pull g).map (adj.counit.app M)) := by
      have h : IsIso (adj.unit.app ((P.holPull g).obj M) ≫ (P.holPull g).map (adj.counit.app M)) :=
          by
        rw [adj.right_triangle_components]; exact IsIso.id _
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ (adj.unit.app ((P.holPull g).obj M))
        ((P.holPull g).map (adj.counit.app M)) inferInstance h
    exact ((O.pull x).map_isZero
      (Triangle.isZero₃_of_isIso₁ _ ((O.pull g).map_distinguished _ hT) hiso)).of_iso
        ((O.pullComp x g).some.app C).symm

end SatakePackage.LanglandsSatake

end
