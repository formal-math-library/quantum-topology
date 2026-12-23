import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BaseChangeClosedInputs.Conservative

/-!
# The inputs of base change along closed immersions on holonomic complexes

For a closed immersion `g` with open complement `U`, restriction to `U` kills the direct images
along `g` of holonomic complexes, and, once `g_*` is left adjoint to `g^!` with invertible unit,
the complexes it kills are these direct images: the cone of the counit has zero inverse images
along `g` and to `U`, so it is zero.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.isZero_holPull_holPush`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.essImage_holPush`
-/

universe w u t

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

/-- A componentwise shift reflects isomorphisms. -/
theorem isIso_of_isIso_componentShift_map {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X] {ι : Type t}
    {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] (d : ι → ℤ)
    {A B : DerivedCategory (SheafOfModules.{u} R)} (f : A ⟶ B)
    [IsIso ((componentShift R hdisj hcov d).map f)] : IsIso f := by
  have := fun i => HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing (W i) R))
  let e := componentShiftAddIso hdisj hcov d (fun i => -d i) ≪≫
    componentShiftCongr hdisj hcov (fun i _ => add_neg_cancel (d i)) ≪≫
    componentShiftZeroIso (R := R) hdisj hcov
  exact (NatIso.isIso_map_iff e f).1 (inferInstanceAs
    (IsIso ((componentShift R hdisj hcov fun i => -d i).map
      ((componentShift R hdisj hcov d).map f))))

namespace ProperComparison.HolonomicPreservation

open _root_.ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (g : X ⟶ Y) {U : Y.obj.left.Opens}

/-- **Restriction to the complement kills direct images.** -/
theorem isZero_holPull_holPush (hU : ∀ x, toSchemeHom g x ∉ U) (M : Hol.{w} X) :
    IsZero ((P.holPull (openInclusion Y U)).obj ((P.holPush g).obj M)) := by
  refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ?_)
  exact (IsZero.iff_id_eq_zero _).1 (isZero_shriekPullback_directImage (openInclusion Y U).hom g.hom
    (V := U) (fun x => x.2) hU M.obj)

/-- **The complexes killed by restriction to the complement are direct images.** -/
theorem essImage_holPush [IsAlgClosed k] [IsClosedImmersion (toSchemeHom g)]
    (adj : P.holPush g ⊣ P.holPull g) [IsIso adj.unit]
    (hU : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) {N : Hol.{w} Y}
    (hN : IsZero ((P.holPull (openInclusion Y U)).obj N)) : (P.holPush g).essImage N := by
  let ε : (directImage g.hom).obj ((shriekPullback g.hom).obj N.obj) ⟶ N.obj :=
    (adj.counit.app N).hom
  suffices IsIso ε by
    have : IsIso ((holonomicComplexes Y.obj).ι.map (adj.counit.app N)) := this
    have := isIso_of_reflects_iso (adj.counit.app N) (holonomicComplexes Y.obj).ι
    exact ⟨_, ⟨asIso (adj.counit.app N)⟩⟩
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle ε
  have hC : holonomicComplexes Y.obj C := (holonomicComplexes Y.obj).ext_of_isTriangulatedClosed₃ _
    hT ((P.holPush g).obj ((P.holPull g).obj N)).property N.property
  have hgε : IsIso ((derivedInverseImage g.hom).map ε) := by
    have h₁ : IsIso ((P.holPull g).map (adj.counit.app N)) :=
      IsIso.of_isIso_fac_left (adj.right_triangle_components N)
    have hiso : IsIso ((shriekPullback g.hom).map ε) :=
      inferInstanceAs (IsIso ((holonomicComplexes X.obj).ι.map
        ((P.holPull g).map (adj.counit.app N))))
    have : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
    exact @isIso_of_isIso_componentShift_map _ _ _ _ _ (pairwise_disjoint_dimensionPairLocus g.hom)
      (iSup_dimensionPairLocus g.hom) _ (fun p => (p.1 : ℤ) - p.2) _ _
      ((derivedInverseImage g.hom).map ε) hiso
  let V : Y.obj.left.Opens := (openInclusion Y U).hom.left.opensRange
  have hV : ∀ y, y ∈ V ↔ y ∈ U := fun y => by
    show y ∈ U.ι.opensRange ↔ _
    rw [Scheme.Opens.opensRange_ι]
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf Y.obj)))
  let W : X.obj.left.Opens := (Opens.map g.hom.left.base).obj V
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X.obj)))
  have hcompl : ∀ y, y ∈ V ↔ y ∉ Set.range (toSchemeHom g) := fun y =>
    (hV y).trans (Set.ext_iff.1 hU y)
  have hpush : IsZero ((restrictModules V (differentialOperatorSheaf Y.obj)).mapDerivedCategory.obj
      ((directImage g.hom).obj ((shriekPullback g.hom).obj N.obj))) := by
    let D : PEmpty.{1} → Opens ((Opens.toTopCat X.obj.left.toTopCat).obj W) := PEmpty.elim
    let : ∀ i, HasDerivedCategory.{u + 1} (SheafOfModules.{u}
        (restrictSheafRing (D i) (restrictSheafRing W (differentialOperatorSheaf X.obj)))) :=
      fun i => i.elim
    exact isZero_restrict_directImage g.hom V
      (isZero_derived_of_forall_isZero_restrictModules (D := D)
        (eq_top_iff.2 fun x _ => ((hcompl _).1 x.2 ⟨x.1, rfl⟩).elim) fun i => i.elim)
  obtain ⟨⟨⟨-, -⟩, bd, hbd⟩, -⟩ := N.property
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing (openInclusion Y U).hom.left.opensRange
        (differentialOperatorSheaf Y.obj))) := HasDerivedCategory.standard _
  have hN' := isZero_restrict_of_isZero_shriekPullback (openInclusion Y U).hom bd hbd
    ((holonomicComplexes (restrictOpen Y U).obj).ι.map_isZero hN)
  let V' : Opens Y.obj.left.toTopCat := V
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing V' (differentialOperatorSheaf Y.obj))) :=
    HasDerivedCategory.standard _
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_isZero_derivedInverseImage g.hom (V := V')
    (fun y hy => by_contra fun h => hy ((hcompl y).2 h)) hC ?_
    (Triangle.isZero₃_of_isIso₁ _ ((derivedInverseImage g.hom).map_distinguished _ hT) hgε))
  exact Triangle.isZero₃_of_isIso₁ _ ((restrictModules V
    (differentialOperatorSheaf Y.obj)).mapDerivedCategory.map_distinguished _ hT)
    ⟨0, hpush.eq_of_src _ _, hN'.eq_of_src _ _⟩

end ProperComparison.HolonomicPreservation

end SatakePackage.ClassicalLanglands
