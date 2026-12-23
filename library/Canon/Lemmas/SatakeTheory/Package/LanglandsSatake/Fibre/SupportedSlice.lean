import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportedPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading

/-!
# Sections with support in a smooth slice

Let `γ` be a closed immersion whose image contains `E`, and let a complex be without costalks at
the points of the image off `E`: its sections with support in `E` are `γ_* γ^!` of it. So for maps
`q` and `e`, `e` a closed immersion, with `γ ≫ q = p ≫ e` and `p` smooth of relative dimension
`d`, those of `q^! e_* A` are `γ_* p^* A` in degree `-d` when `A` vanishes on the images of the
points off `E`; the square need not be cartesian.

## Main results

* `LanglandsSatake.nonempty_supportedSections_iso_push_pull`
* `LanglandsSatake.nonempty_supportedSections_pull_push_iso`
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

include I in
/-- **Sections with support inside a smooth closed subvariety**: where the image of `γ` contains
`E` and `M` has no costalks at its points off `E`, they are `γ_* γ^! M`. -/
theorem nonempty_supportedSections_iso_push_pull {Y Z : SmoothVariety k} (γ : Y ⟶ Z)
    [IsClosedImmersion (toSchemeHom γ)] (E : Closeds Z.obj.left.toTopCat)
    (hE : ∀ z, z ∈ E → z ∈ Set.range (toSchemeHom γ)) (M : Hol.{w} Z)
    (hM : ∀ x : point ⟶ Y, pointImage (x ≫ γ) ∉ E →
      IsZero ((P.holPull x).obj ((P.holPull γ).obj M))) :
    Nonempty ((P.holPush γ).obj ((P.holPull γ).obj M) ≅
      (⟨_, holonomicComplexes_derivedSupportedSections E M.property⟩ : Hol.{w} Z)) := by
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  let A : Hol.{w} Z := ⟨_, holonomicComplexes_derivedSupportedSections E M.property⟩
  let a : A ⟶ M := ObjectProperty.homMk
    ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app M.obj)
  have hA := supportOutside_derivedSupportedSections E (differentialOperatorSheaf Z.obj) M.obj
  obtain ⟨C, b, c, hT⟩ := distinguished_cocone_triangle a
  have hC : IsZero ((P.holPull γ).obj C) := by
    refine isZero_of_isZero_pull P fun x => ?_
    obtain ⟨e⟩ := P.nonempty_holPullComp x γ
    refine IsZero.of_iso ?_ (e.app C)
    refine Triangle.isZero₃_of_isIso₁ _ ((P.holPull (x ≫ γ)).map_distinguished _ hT) ?_
    by_cases hx : pointImage (x ≫ γ) ∈ E
    · exact isIso_holPull_map_supportedSectionsι P E M (x ≫ γ) hx
    · exact ⟨0, (isZero_holPull_of_supportOutside P E A hA _ hx).eq_of_src _ _,
        ((hM x hx).of_iso (e.app M).symm).eq_of_src _ _⟩
  have : IsIso ((P.holPull γ).map a) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((P.holPull γ).map_distinguished _ hT)).1 hC
  obtain ⟨s⟩ := nonempty_push_pull_iso_of_support P I γ A fun x hx =>
    isZero_holPull_of_supportOutside P E A hA x fun h => hx (hE _ h)
  exact ⟨(P.holPush γ).mapIso (asIso ((P.holPull γ).map a)).symm ≪≫ s⟩

variable {Z B Y V : SmoothVariety k} (γ : Y ⟶ Z) [IsClosedImmersion (toSchemeHom γ)] (q : Z ⟶ B)
  (e : V ⟶ B) [IsClosedImmersion (toSchemeHom e)] (p : Y ⟶ V) (d : ℕ)
  [SmoothOfRelativeDimension d (toSchemeHom p)] (sq : γ ≫ q = p ≫ e)
  (E : Closeds Z.obj.left.toTopCat) (hE : ∀ z, z ∈ E → z ∈ Set.range (toSchemeHom γ))
  (W : Opens V.obj.left.toTopCat) (hover : ∀ y, toSchemeHom γ y ∉ E → toSchemeHom p y ∈ W)
  {A : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  (hA : holonomicComplexes V.obj ((singleFunctor _ 0).obj A))
  (hW : IsZero ((restrictModules W (differentialOperatorSheaf V.obj)).obj A))

include P I sq hE hover hA hW in
/-- **Sections with support in a slice over `p`.** -/
theorem nonempty_supportedSections_pull_push_iso :
    Nonempty ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj ((pushforwardDModule e.hom).obj A))) ≅
      ((singleFunctor _ 0).obj ((pushforwardDModule γ.hom).obj
        ((transferBimodule p.hom).sheafTensorOnSheaves.obj A)))⟦(d : ℤ)⟧) := by
  have := V.property.1
  have := Y.property.1
  have := Z.property.1
  have := B.property.1
  have := (point (k := k)).property.2.2
  have : IsClosedImmersion e.hom.left := ‹IsClosedImmersion (toSchemeHom e)›
  have : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
  let K : Hol.{w} V := ⟨_, hA⟩
  let N : Hol.{w} Z := (P.holPull q).obj ((P.holPush e).obj K)
  obtain ⟨se⟩ := nonempty_directImage_singleObj_iso e.hom A
  obtain ⟨adj, hu⟩ := I.closedAdj e ‹_›
  obtain ⟨c₁⟩ := P.nonempty_holPullComp γ q
  obtain ⟨c₂⟩ := P.nonempty_holPullComp p e
  let y : (P.holPull γ).obj N ≅ (P.holPull p).obj K :=
    c₁.app _ ≪≫ eqToIso (by rw [sq]) ≪≫ (c₂.app _).symm ≪≫
      (P.holPull p).mapIso (asIso (adj.unit.app K)).symm
  have hN : ∀ x : point ⟶ Y, pointImage (x ≫ γ) ∉ E →
      IsZero ((P.holPull x).obj ((P.holPull γ).obj N)) := fun x hx => by
    let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
        (restrictSheafRing W (differentialOperatorSheaf V.obj))) := HasDerivedCategory.standard _
    obtain ⟨e'⟩ := P.nonempty_holPullComp x p
    refine IsZero.of_iso ?_ ((P.holPull x).mapIso y ≪≫ e'.app K)
    refine IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      (isZero_shriekPullback_of_isZero_restrict (x ≫ p).hom (V := W) (fun o => ?_) ?_)
    · rw [Subsingleton.elim (α := (point (k := k)).obj.left) o default]
      exact hover _ hx
    · exact ((singleFunctor (SheafOfModules.{u}
        (restrictSheafRing W (differentialOperatorSheaf V.obj))) 0).map_isZero hW).of_iso
        (((restrictModules W (differentialOperatorSheaf V.obj)).mapDerivedCategorySingleFunctor
          0).app A)
  obtain ⟨x⟩ := nonempty_supportedSections_iso_push_pull P I γ E hE N hN
  obtain ⟨ep⟩ := nonempty_shriekPullback_single_shift_iso p d A
  obtain ⟨sγ⟩ := nonempty_directImage_singleObj_iso γ.hom
    ((transferBimodule p.hom).sheafTensorOnSheaves.obj A)
  exact ⟨(derivedSupportedSections E (differentialOperatorSheaf Z.obj)).mapIso
      ((shriekPullback q.hom).mapIso se.symm) ≪≫
    (holonomicComplexes Z.obj).ι.mapIso (x.symm ≪≫ (P.holPush γ).mapIso y) ≪≫
      (directImage γ.hom).mapIso ep ≪≫ ((directImage γ.hom).commShiftIso (d : ℤ)).app _ ≪≫
        (shiftFunctor _ (d : ℤ)).mapIso sγ⟩

end SatakePackage.LanglandsSatake

end
