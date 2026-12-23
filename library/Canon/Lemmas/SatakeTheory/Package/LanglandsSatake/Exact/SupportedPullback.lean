import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DerivedSupportedSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SupportedPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkPoints

/-!
# Sections with support and extraordinary inverse images

For a map `g : Z' ⟶ Z` of smooth varieties, a closed `E ⊆ Z` with preimage `E'` and a holonomic
complex `N`, the sections of `g^! N` with support on `E'` are `g^!` of those of `N` with support
on `E`: both map to `g^! N`, and at every rational point both are either zero or `g^! N`.

## Main results

* `LanglandsSatake.nonempty_shriekPullback_supportedSections_iso`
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

omit [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A rational point of a smooth variety is a closed immersion. -/
theorem isClosedImmersion_point {Z : SmoothVariety k} (z : point ⟶ Z) :
    IsClosedImmersion z.hom.left := by
  have := Z.property.2.1
  have : IsClosedImmersion (z.hom.left ≫ Z.obj.hom) := by
    rw [Over.w z.hom]; exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact IsClosedImmersion.of_comp _ Z.obj.hom

omit [IsAlgClosed k] in
/-- The sections with support of a holonomic complex are holonomic. -/
theorem holonomicComplexes_derivedSupportedSections {Z : SmoothVariety k}
    (E : Closeds Z.obj.left.toTopCat)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hN : holonomicComplexes Z.obj N) :
    holonomicComplexes Z.obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj N) := by
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  obtain ⟨J, adjJ, _, -⟩ := exists_derived_restrictModules_adjunction E.compl
    (differentialOperatorSheaf Z.obj)
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections (Z := E) adjJ N
  let D : Z.obj.left.Opens := E.compl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) := by assumption
  exact holonomicComplexes_of_distTriang_unit (Y := Z) D adjJ _ δ hΔ hN

/-- At a rational point of `E` the sections with support on `E` are the complex. -/
theorem isIso_holPull_map_supportedSectionsι {Z : SmoothVariety k}
    (E : Closeds Z.obj.left.toTopCat) (N : Hol.{w} Z) (z : point ⟶ Z) (hz : pointImage z ∈ E) :
    IsIso ((P.holPull z).map (ObjectProperty.homMk
      ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N.obj) :
        (⟨_, holonomicComplexes_derivedSupportedSections E N.property⟩ : Hol.{w} Z) ⟶ N)) := by
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  obtain ⟨J, adjJ, _, -⟩ := exists_derived_restrictModules_adjunction E.compl
    (differentialOperatorSheaf Z.obj)
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections (Z := E) adjJ N.obj
  have := isClosedImmersion_point z
  let D : Z.obj.left.Opens := E.compl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) := by assumption
  have := isIso_shriekPullback_map_of_distTriang_unit (Y := Z) D adjJ _ δ hΔ N.property z
    fun o ho => ho (by
      rw [show o = default from Subsingleton.elim (α := (point (k := k)).obj.left) _ _]
      exact hz)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ ((P.holPull z).map _) (holonomicComplexes _).ι this _

omit [IsAlgClosed k] in
/-- At a rational point outside `E` a complex supported on `E` vanishes. -/
theorem isZero_holPull_of_supportOutside {Z : SmoothVariety k}
    (E : Closeds Z.obj.left.toTopCat) (M : Hol.{w} Z)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj)))]
    (hM : supportOutside E.compl (differentialOperatorSheaf Z.obj) M.obj)
    (z : point ⟶ Z) (hz : pointImage z ∉ E) : IsZero ((P.holPull z).obj M) :=
  IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
    (isZero_shriekPullback_of_isZero_restrict z.hom (V := E.compl) (fun o => by
      rw [show o = default from Subsingleton.elim (α := (point (k := k)).obj.left) _ _]
      exact hz) hM)

include I in
/-- **Sections with support commute with extraordinary inverse images.** -/
theorem nonempty_shriekPullback_supportedSections_iso {Z' Z : SmoothVariety k} (g : Z' ⟶ Z)
    (E : Closeds Z.obj.left.toTopCat) (E' : Closeds Z'.obj.left.toTopCat)
    (hE : ∀ p, p ∈ E' ↔ toSchemeHom g p ∈ E)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hN : holonomicComplexes Z.obj N) :
    Nonempty ((shriekPullback g.hom).obj
        ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj N) ≅
      (derivedSupportedSections E' (differentialOperatorSheaf Z'.obj)).obj
        ((shriekPullback g.hom).obj N)) := by
  let O := I.operations
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E'.compl (differentialOperatorSheaf Z'.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  let N₀ : Hol.{w} Z := ⟨N, hN⟩
  let A : Hol.{w} Z := ⟨_, holonomicComplexes_derivedSupportedSections E hN⟩
  let a : A ⟶ N₀ := ObjectProperty.homMk
    ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N)
  let N₁ : Hol.{w} Z' := (P.holPull g).obj N₀
  let A₁ : Hol.{w} Z' := ⟨_, holonomicComplexes_derivedSupportedSections E' N₁.property⟩
  let a₁ : A₁ ⟶ N₁ := ObjectProperty.homMk
    ((derivedSupportedSectionsι E' (differentialOperatorSheaf Z'.obj)).app N₁.obj)
  have hA : supportOutside E'.compl (differentialOperatorSheaf Z'.obj)
      ((P.holPull g).obj A).obj := by
    let U : Z'.obj.left.Opens := E'.compl
    let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
        (restrictSheafRing U (differentialOperatorSheaf Z'.obj))) := by assumption
    refine (isZero_shriekPullback_openInclusion_iff Z' U ((P.holPull g).obj A).property).1 ?_
    refine ((holonomicComplexes _).ι.map_isZero
      (X := (P.holPull (openInclusion Z' U)).obj ((P.holPull g).obj A)) ?_)
    refine IsZero.of_iso ?_ ((O.pullComp (openInclusion Z' U) g).some.app A)
    exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      (isZero_shriekPullback_of_isZero_restrict (openInclusion Z' U ≫ g).hom (V := E.compl)
        (fun x hx => x.2 ((hE _).2 hx))
        (supportOutside_derivedSupportedSections E (differentialOperatorSheaf Z.obj) N))
  obtain ⟨v, hv⟩ := (bijective_comp_derivedSupportedSectionsι hA N₁.obj).2
    ((P.holPull g).map a).hom
  let v' : (P.holPull g).obj A ⟶ A₁ := ObjectProperty.homMk v
  have hv' : v' ≫ a₁ = (P.holPull g).map a := ObjectProperty.hom_ext _ hv
  obtain ⟨C, b, c, hT⟩ := distinguished_cocone_triangle v'
  have hC : IsZero C := isZero_of_isZero_pull P fun x => by
    refine Triangle.isZero₃_of_isIso₁ _ ((P.holPull x).map_distinguished _ hT) ?_
    show IsIso ((P.holPull x).map v')
    obtain ⟨e⟩ := O.pullComp x g
    by_cases hx : pointImage x ∈ E'
    · have := isIso_holPull_map_supportedSectionsι P E' N₁ x hx
      have : IsIso ((P.holPull x).map v' ≫ (P.holPull x).map a₁) := by
        rw [← Functor.map_comp, hv']
        exact (NatIso.isIso_map_iff e a).2 (isIso_holPull_map_supportedSectionsι P E N₀ (x ≫ g)
          ((hE _).1 hx))
      exact IsIso.of_isIso_comp_right _ ((P.holPull x).map a₁)
    · refine ⟨0, IsZero.eq_of_src ?_ _ _, IsZero.eq_of_src ?_ _ _⟩
      · exact isZero_holPull_of_supportOutside P E' _ hA x hx
      · exact isZero_holPull_of_supportOutside P E' _
          (supportOutside_derivedSupportedSections E' (differentialOperatorSheaf Z'.obj) N₁.obj) x
          hx
  have : IsIso v' := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC
  exact ⟨(holonomicComplexes Z'.obj).ι.mapIso (asIso v')⟩

end SatakePackage.LanglandsSatake

end
