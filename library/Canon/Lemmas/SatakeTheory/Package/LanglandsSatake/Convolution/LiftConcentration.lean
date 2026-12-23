import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DegreeTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SupportedLocalForm
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SupportedPoints

/-!
# Sections of an inverse image with support on a smooth lift

Let `q : Z ⟶ B` be a map of smooth varieties, `E` the complement of an open `D` and `M` a
holonomic module on `B` vanishing on an open `W`. A chart is an open `V` of `Z` with a smooth
closed subvariety `X`, smooth of relative dimension `d` over `B`, that contains `E ∩ V` and lies
over `W` outside `E`. On a chart the sections of `q^! M` with support on `E` are the direct image
of the inverse image of `M` to `X`; so, if charts cover `E`, they live in degree `-d` alone.

## Main results

* `LanglandsSatake.isIso_pull_map_sectionsSupport`: the criterion at the points of a chart.
* `LanglandsSatake.nonempty_pull_sectionsSupport_iso`: the local form.
* `LanglandsSatake.isZero_homology_sectionsSupport`: concentration in degree `-d`.
-/

noncomputable section

universe t w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakePackage.LanglandsSatake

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

omit [IsAlgClosed k] [CharZero k] in
/-- A module vanishing on an open vanishes there as a complex in degree zero. -/
theorem isZero_restrict_singleFunctor
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing W (differentialOperatorSheaf B.obj)))]
    (hW : IsZero ((restrictModules W (differentialOperatorSheaf B.obj)).obj M)) :
    IsZero ((restrictModules W (differentialOperatorSheaf B.obj)).mapDerivedCategory.obj
      ((singleFunctor _ 0).obj M)) :=
  ((singleFunctor _ 0).map_isZero hW).of_iso
    (((restrictModules W (differentialOperatorSheaf B.obj)).mapDerivedCategorySingleFunctor 0).app
        M)

include P I hM hW hΔ hA in
/-- On a chart the extraordinary inverse images to the points of `X` invert the map from the
sections with support to `q^! M`. -/
theorem isIso_pull_map_sectionsSupport {X : SmoothVariety k} (V : Z.obj.left.Opens)
    (i : X ⟶ restrictOpen Z V) [IsClosedImmersion (toSchemeHom i)]
    (hover : ∀ x, toSchemeHom (i ≫ openInclusion Z V) x ∈ D →
      toSchemeHom ((i ≫ openInclusion Z V) ≫ q) x ∈ W) (x : point (k := k) ⟶ X) :
    IsIso ((P.holPull (x ≫ i)).map ((P.holPull (openInclusion Z V)).map (ObjectProperty.homMk a :
      (⟨A, holonomicComplexes_of_distTriang_unit D adjJ a δ hΔ (P.pull q _ hM)⟩ : Hol.{w} Z) ⟶
        (P.holPull q).obj ⟨_, hM⟩))) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf B.obj)))
  let D' : Opens Z.obj.left.toTopCat := D
  let W' : Opens B.obj.left.toTopCat := W
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing D' (differentialOperatorSheaf Z.obj))) := by assumption
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing W' (differentialOperatorSheaf B.obj))) :=
    HasDerivedCategory.standard _
  let O := I.operations
  let M' : Hol.{w} B := ⟨_, hM⟩
  let N : Hol.{w} Z := (P.holPull q).obj M'
  let A' : Hol.{w} Z := ⟨A, holonomicComplexes_of_distTriang_unit D adjJ a δ hΔ N.property⟩
  let a' : A' ⟶ N := ObjectProperty.homMk a
  let j := openInclusion Z V
  refine isIso_pull_map_point P I i j x a' ?_
  let z := (x ≫ i) ≫ j
  have hz : ∀ o, toSchemeHom z o = toSchemeHom z (IsLocalRing.closedPoint k) := fun o =>
    congrArg _ (Subsingleton.elim (α := (point (k := k)).obj.left) _ _)
  by_cases hD : toSchemeHom z (IsLocalRing.closedPoint k) ∈ D
  · have hzW : ∀ o, (z ≫ q).hom.left o ∈ W := fun o => by
      have h : toSchemeHom (i ≫ j) (toSchemeHom x o) ∈ D := (hz o).symm ▸ hD
      exact hover _ h
    refine Or.inr ⟨?_, ?_⟩
    · exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        (isZero_shriekPullback_of_isZero_restrict z.hom (V := D')
          (fun o => (hz o).symm ▸ hD) hA)
    · refine IsZero.of_iso ?_ ((O.pullComp z q).some.app M')
      exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        (isZero_shriekPullback_of_isZero_restrict (z ≫ q).hom (V := W') hzW
          (isZero_restrict_singleFunctor W hW))
  · have := Z.property.2.1
    have : IsClosedImmersion (z.hom.left ≫ Z.obj.hom) := by
      rw [Over.w z.hom]; exact inferInstanceAs (IsClosedImmersion (𝟙 _))
    have : IsClosedImmersion z.hom.left := IsClosedImmersion.of_comp _ Z.obj.hom
    have := isIso_shriekPullback_map_of_distTriang_unit D adjJ a δ hΔ N.property z
      fun o ho => hD (hz o ▸ ho)
    exact Or.inl (@isIso_of_reflects_iso _ _ _ _ _ _ ((P.holPull z).map a')
      (holonomicComplexes _).ι this _)

include P I hM hW hΔ hA in
/-- **The local form**: on a chart the sections of `q^! M` with support on `E` are `i_* p^! M`,
`p = q|_X`. -/
theorem nonempty_pull_sectionsSupport_iso {X : SmoothVariety k} (V : Z.obj.left.Opens)
    (i : X ⟶ restrictOpen Z V) [IsClosedImmersion (toSchemeHom i)]
    (hrange : ∀ p : (restrictOpen Z V).obj.left, V.ι p ∈ D ∨ p ∈ Set.range (toSchemeHom i))
    (hover : ∀ x, toSchemeHom (i ≫ openInclusion Z V) x ∈ D →
      toSchemeHom ((i ≫ openInclusion Z V) ≫ q) x ∈ W) :
    Nonempty ((shriekPullback (openInclusion Z V).hom).obj A ≅
      (directImage i.hom).obj ((shriekPullback ((i ≫ openInclusion Z V) ≫ q).hom).obj
        ((singleFunctor _ 0).obj M))) := by
  let O := I.operations
  let M' : Hol.{w} B := ⟨_, hM⟩
  let N : Hol.{w} Z := (P.holPull q).obj M'
  let A' : Hol.{w} Z := ⟨A, holonomicComplexes_of_distTriang_unit D adjJ a δ hΔ N.property⟩
  let a' : A' ⟶ N := ObjectProperty.homMk a
  let j := openInclusion Z V
  have hA' : O.vanishesOn Z D A' := IsZero.of_full_of_faithful_of_isZero
    (holonomicComplexes _).ι _
    ((isZero_shriekPullback_openInclusion_iff Z D A'.property).2 hA)
  obtain ⟨e⟩ := nonempty_iso_push_pull_of_points P I i (toSchemeHom j ⁻¹ᵁ D) hrange
    ((P.holPull j).map a') (O.vanishesOn_pull j hA')
    (isIso_pull_map_sectionsSupport P I q D adjJ W hM hW a δ hΔ hA V i hover)
  exact ⟨(holonomicComplexes _).ι.mapIso (e ≪≫ (P.holPush i).mapIso
    (((O.pullComp i j).some.app N) ≪≫ (O.pullComp (i ≫ j) q).some.app M'))⟩

include P I hM hW hΔ hA in
/-- **Concentration**: if charts cover `E`, the sections of `q^! M` with support on `E` live in
degree `-d` alone. -/
theorem isZero_homology_sectionsSupport (d : ℕ) {ι : Type t} (V : ι → Z.obj.left.Opens)
    (hV : ∀ p, p ∈ D ∨ ∃ l, p ∈ V l) (X : ι → SmoothVariety k)
    (i : ∀ l, X l ⟶ restrictOpen Z (V l)) [∀ l, IsClosedImmersion (toSchemeHom (i l))]
    [∀ l, SmoothOfRelativeDimension d (toSchemeHom ((i l ≫ openInclusion Z (V l)) ≫ q))]
    (hrange : ∀ l (p : (restrictOpen Z (V l)).obj.left),
      (V l).ι p ∈ D ∨ p ∈ Set.range (toSchemeHom (i l)))
    (hover : ∀ l x, toSchemeHom (i l ≫ openInclusion Z (V l)) x ∈ D →
      toSchemeHom ((i l ≫ openInclusion Z (V l)) ≫ q) x ∈ W)
    {n : ℤ} (hn : n ≠ -d) : IsZero ((homologyFunctor _ n).obj A) := by
  have hhol := holonomicComplexes_of_distTriang_unit D adjJ a δ hΔ
    (P.pull q _ hM)
  let cover : Option ι → Z.obj.left.Opens := fun o => o.elim D V
  refine isZero_of_forall_isZero_restrictModules (D := cover) (eq_top_iff.2 fun p _ => ?_) ?_
  · rcases hV p with h | ⟨l, h⟩
    · exact Opens.mem_iSup.2 ⟨none, h⟩
    · exact Opens.mem_iSup.2 ⟨some l, h⟩
  rintro (_ | l)
  · exact ((homologyFunctor _ n).map_isZero hA).of_iso
      (((restrictModules D (differentialOperatorSheaf Z.obj)).mapDerivedHomologyIso n).app A).symm
  obtain ⟨e⟩ := nonempty_pull_sectionsSupport_iso P I q D adjJ W hM hW a δ hΔ hA (V l) (i l)
    (hrange l) (hover l)
  let j := (openInclusion Z (V l)).hom
  let p := ((i l ≫ openInclusion Z (V l)) ≫ q)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (V l).ι)
  have : SmoothOfRelativeDimension d p.hom.left :=
    inferInstanceAs (SmoothOfRelativeDimension d (toSchemeHom p))
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d p.hom.left
  have : IsClosedImmersion (i l).hom.left := inferInstanceAs (IsClosedImmersion (toSchemeHom (i l)))
  have hp : IsZero ((homologyFunctor _ n).obj ((shriekPullback j).obj A)) :=
    (isZero_homology_directImage_of_isClosedImmersion (i l).hom (P.pull p _ hM).1.2
      (isZero_homology_shriekPullback_single_of_smooth p.hom d M hn)).of_iso
        ((homologyFunctor _ n).mapIso e)
  suffices key : ∀ (U : Z.obj.left.Opens), j.left.opensRange = U →
      IsZero ((restrictModules U (differentialOperatorSheaf Z.obj)).obj
        ((homologyFunctor _ n).obj A)) from key (V l) (Scheme.Opens.opensRange_ι (V l))
  intro U hU
  subst hU
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing j.left.opensRange (differentialOperatorSheaf Z.obj)))
  exact isZero_restrict_homology_of_shriekPullback j hhol.1.2 hp

end SatakePackage.LanglandsSatake

end
