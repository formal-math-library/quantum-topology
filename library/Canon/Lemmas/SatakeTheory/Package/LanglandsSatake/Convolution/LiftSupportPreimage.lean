import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.LanglandsSatake.Fibre.PointwiseSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftConcentration

/-!
# Sections with support over the preimage of a closed subvariety

Let `q : Z ⟶ B`, `E` closed in `Z` and `M` a holonomic module on `B` vanishing on an open `W`.
Where a smooth closed subvariety `X` inside `E` holds the points of `E` that do not lie over `W`,
the sections of `q^! M` with support on `E` are the direct image of the inverse image to `X`.

## Main results

* `LanglandsSatake.nonempty_sectionsSupport_iso_of_preimage`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {Z B : SmoothVariety k} (q : Z ⟶ B) (D : Z.obj.left.Opens)
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u}
    (restrictSheafRing D (differentialOperatorSheaf Z.obj)))]
  {J : DerivedCategory (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) ⥤
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
  (adjJ : (restrictModules D (differentialOperatorSheaf Z.obj)).mapDerivedCategory ⊣ J)
  (W : B.obj.left.Opens) {M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
  (hM : holonomicComplexes B.obj ((singleFunctor _ 0).obj M))
  (hW : IsZero ((restrictModules W (differentialOperatorSheaf B.obj)).obj M))
  {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
  (a : A ⟶ (shriekPullback q.hom).obj ((singleFunctor _ 0).obj M))
  (δ : J.obj ((restrictModules D (differentialOperatorSheaf Z.obj)).mapDerivedCategory.obj
      ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj M))) ⟶ A⟦(1 : ℤ)⟧)
  (hΔ : Triangle.mk a (adjJ.unit.app _) δ ∈ distTriang _)
  (hA : supportOutside D (differentialOperatorSheaf Z.obj) A)

include P I hM hW hΔ hA in
/-- **Sections with support over a closed subvariety of the base**: if `X` lies off `D` and holds
the closed points off `D` and off the preimage of `W`, then `RΓ q^! M = i_* (q|_X)^! M`. -/
theorem nonempty_sectionsSupport_iso_of_preimage {X : SmoothVariety k} (i : X ⟶ Z)
    [IsClosedImmersion (toSchemeHom i)] (hi : ∀ x, toSchemeHom i x ∉ D)
    (hpoints : ∀ y : point (k := k) ⟶ Z, pointImage y ∈ D ∨ pointImage (y ≫ q) ∈ W ∨
      pointImage y ∈ Set.range (toSchemeHom i)) :
    Nonempty (A ≅ (directImage i.hom).obj
      ((shriekPullback (i ≫ q).hom).obj ((singleFunctor _ 0).obj M))) := by
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf B.obj))) :=
    HasDerivedCategory.standard _
  let W' : Opens B.obj.left.toTopCat := W
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing W' (differentialOperatorSheaf B.obj))) :=
    HasDerivedCategory.standard _
  let O := I.operations
  let M' : Hol.{w} B := ⟨_, hM⟩
  let N : Hol.{w} Z := (P.holPull q).obj M'
  let A' : Hol.{w} Z := ⟨A, holonomicComplexes_of_distTriang_unit D adjJ a δ hΔ N.property⟩
  let a' : A' ⟶ N := ObjectProperty.homMk a
  have hA' : O.vanishesOn Z D A' := IsZero.of_full_of_faithful_of_isZero
    (holonomicComplexes _).ι _
    ((isZero_shriekPullback_openInclusion_iff Z D A'.property).2 hA)
  have hpull : ∀ {T : SmoothVariety k} (K : Hol.{w} T),
      (∀ x : point ⟶ T, IsZero ((O.pull x).obj K)) → IsZero K := fun {T} K h =>
    IsZero.of_full_of_faithful_of_isZero (holonomicComplexes T.obj).ι _
      (isZero_of_shriekPullback_at_points K.property fun x =>
        (holonomicComplexes (point (k := k)).obj).ι.map_isZero
          (X := (O.pull x).obj K) (h x))
  have hiso (y : point (k := k) ⟶ Z) (hy : pointImage y ∉ D) : IsIso ((P.holPull y).map a') := by
    have : IsClosedImmersion y.hom.left := inferInstanceAs (IsClosedImmersion (toSchemeHom y))
    have := isIso_shriekPullback_map_of_distTriang_unit D adjJ a δ hΔ N.property y fun o ho =>
      hy (by
        have h : o = (default : (point (k := k)).obj.left) :=
            Subsingleton.elim (α := (point (k := k)).obj.left) _ _
        subst h
        exact ho)
    exact @isIso_of_reflects_iso _ _ _ _ _ _ ((P.holPull y).map a')
      (holonomicComplexes _).ι this _
  let U : Z.obj.left.Opens := ⟨(Set.range (toSchemeHom i))ᶜ,
    (toSchemeHom i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hpts : ∀ y : point (k := k) ⟶ Z, pointImage y ∈ U → IsZero ((O.pull y).obj A') :=
    fun y hy => by
    by_cases hD : pointImage y ∈ D
    · exact isZero_pull_of_vanishesOn O hA' y hD
    · have hW' := ((hpoints y).resolve_left hD).resolve_right hy
      refine IsZero.of_iso ?_ (@asIso _ _ _ _ ((P.holPull y).map a') (hiso y hD))
      refine IsZero.of_iso ?_ ((O.pullComp y q).some.app M')
      exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        (isZero_shriekPullback_of_isZero_restrict (y ≫ q).hom (V := W)
          (fun o => Subsingleton.elim (α := (point (k := k)).obj.left) o default ▸ hW')
          (isZero_restrict_singleFunctor W hW))
  have hU : O.vanishesOn Z U A' := hpull _ fun x =>
    (hpts (x ≫ openInclusion Z U) (pointImage_comp_openInclusion x)).of_iso
      ((O.pullComp x (openInclusion Z U)).some.app A')
  obtain ⟨e⟩ := nonempty_iso_push_pull_of_points P I i U (fun p => (em _).symm) a' hU fun x =>
    hiso (x ≫ i) (hi _)
  exact ⟨(holonomicComplexes _).ι.mapIso
    (e ≪≫ (P.holPush i).mapIso ((O.pullComp i q).some.app M'))⟩

end SatakePackage.LanglandsSatake

end
