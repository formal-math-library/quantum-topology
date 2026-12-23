import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeClosedInputs.Conservative
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.SatakeTheory.CompactDeRham.SupportedPart

/-!
# Extension by zero and the operations along an immersion

Let `i : S ⟶ X` be an immersion of smooth varieties with image `Z`. For a holonomic complex `B` the
complex `i_* i^! B` is its part supported in `Z`. So for every D-module `M` the maps from the
extension by zero `M_Z` to `B` are the maps `M ⟶ i_* i^! B`.

## Main results

* `SatakeTheory.isSupportedPart_holonomic`: the part of a complex supported in `Z`.
* `SatakeTheory.exists_extendByZero_homEquiv`: maps out of `M_Z`.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace DerivedCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

noncomputable section

namespace SatakeTheory

section Coborder

variable {k : Type u} [Field k] {X S : SmoothVariety k} {Z : Set X.obj.left.toTopCat}
  (hZ : IsLocallyClosed Z)

/-- The coborder of a locally closed subset, as an open of the scheme. -/
abbrev coborderScheme : X.obj.left.Opens := coborderOpens hZ

/-- An immersion is closed in the coborder of its image. -/
theorem exists_lift_coborderScheme (i : S ⟶ X) [IsImmersion (toSchemeHom i)]
    (hi : Set.range (toSchemeHom i) = Z) :
    ∃ c : S ⟶ restrictOpen X (coborderScheme hZ), IsClosedImmersion (toSchemeHom c) ∧
      c ≫ openInclusion X (coborderScheme hZ) = i := by
  suffices h : ∀ V, (toSchemeHom i).coborderRange = V → ∃ c : S ⟶ restrictOpen X V,
      IsClosedImmersion (toSchemeHom c) ∧ c ≫ openInclusion X V = i from
    h _ (TopologicalSpace.Opens.ext (congrArg coborder hi))
  rintro _ rfl
  exact ⟨ObjectProperty.homMk (Over.homMk (toSchemeHom i).liftCoborder
      ((Scheme.Hom.liftCoborder_ι_assoc (toSchemeHom i) X.obj.hom).trans (Over.w i.hom))),
    inferInstanceAs (IsClosedImmersion (toSchemeHom i).liftCoborder),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Scheme.Hom.liftCoborder_ι (toSchemeHom i)))⟩

end Coborder

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} {X S : SmoothVariety k}

/-- Direct images from an open receive no maps from the complexes vanishing on it. -/
theorem rightOrthogonal_directImage (j : S ⟶ X) [IsOpenImmersion (toSchemeHom j)]
    {U : Opens X.obj.left.toTopCat} (hj : ∀ y, toSchemeHom j y ∈ U)
    [HasDerivedCategory.{w'}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj)))]
    (N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf S.obj))) :
    (supportOutside U (differentialOperatorSheaf X.obj)).rightOrthogonal
      ((directImage j.hom).obj N) := fun A f hA => by
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  have h := isZero_shriekPullback_of_isZero_restrict j.hom (V := U) hj hA
  exact ((shriekPullbackDirectImageAdjunction j.hom).homEquiv _ _).symm.injective
    (h.eq_of_src _ _)

/-- Direct images along a map that misses an open vanish on it. -/
theorem isZero_holPull_holPush (s : S ⟶ X) {U : X.obj.left.Opens} (hs : ∀ y, toSchemeHom s y ∉ U)
    (N : Hol.{w} S) : IsZero ((P.holPull (openInclusion X U)).obj ((P.holPush s).obj N)) :=
  IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
    (isZero_shriekPullback_directImage (openInclusion X U).hom s.hom (V := U) (fun x => x.2) hs
      N.obj)

variable (P) in
/-- The unit to the extension from an open is invertible on the open. -/
theorem isIso_holPull_unit (U : X.obj.left.Opens) (T : Hol.{w} X) :
    IsIso ((P.holPull (openInclusion X U)).map
      ((P.holOpenAdjunction (openInclusion X U)).unit.app T)) := by
  let adj := P.holOpenAdjunction (openInclusion X U)
  have : IsIso adj.counit := P.isIso_counit_holOpenAdjunction _
  have h : IsIso (adj.counit.app ((P.holPull (openInclusion X U)).obj T)) :=
    NatIso.isIso_app_of_isIso adj.counit _
  have h' : IsIso ((P.holPull (openInclusion X U)).map (adj.unit.app T) ≫
      adj.counit.app ((P.holPull (openInclusion X U)).obj T)) := by
    rw [adj.left_triangle_components T]
    exact IsIso.id _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h h'

/-- The cone of the unit to the extension from an open vanishes there. -/
theorem trW_openUnit (V : Opens X.obj.left.toTopCat)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf X.obj)))]
    (B : Hol.{w} X) :
    (supportOutside V (differentialOperatorSheaf X.obj)).trW
      ((holonomicComplexes X.obj).ι.map
        ((P.holOpenAdjunction (openInclusion X V)).unit.app B)) := by
  let U : X.obj.left.Opens := V
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj))) := by assumption
  let j := openInclusion X V
  let adj := P.holOpenAdjunction j
  obtain ⟨C, f, d, hΔ⟩ := distinguished_cocone_triangle (adj.unit.app B)
  refine ObjectProperty.trW.mk _ ((holonomicComplexes X.obj).ι.map_distinguished _ hΔ) ?_
  have h : IsZero ((P.holPull j).obj C) :=
    Triangle.isZero₃_of_isIso₁ _ ((P.holPull j).map_distinguished _ hΔ) (isIso_holPull_unit P V B)
  exact (isZero_shriekPullback_openInclusion_iff X U C.property).1
    ((holonomicComplexes _).ι.map_isZero h)

variable (I : HolonomicInputs P)

include I in
/-- Direct images from a subvariety of an open vanish off it. -/
theorem supportOutside_closedDirectImage {V : X.obj.left.Opens} (c : S ⟶ restrictOpen X V)
    {E : Opens X.obj.left.toTopCat}
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing E (differentialOperatorSheaf X.obj)))]
    (hc : ∀ y, (toSchemeHom c y).1 ∉ E) (N : Hol.{w} S) :
    supportOutside E (differentialOperatorSheaf X.obj)
      ((P.holPush (openInclusion X V)).obj ((P.holPush c).obj N)).obj := by
  let U : X.obj.left.Opens := E
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj))) := by assumption
  have h : IsZero ((P.holPull (openInclusion X E)).obj
      ((P.holPush (openInclusion X V)).obj ((P.holPush c).obj N))) :=
    (isZero_holPull_holPush (P := P) (c ≫ openInclusion X V) (U := E) hc N).of_iso
      ((P.holPull _).mapIso ((I.nonempty_pushComp c (openInclusion X V)).some.app N))
  exact (isZero_shriekPullback_openInclusion_iff X U (ObjectProperty.FullSubcategory.property _)).1
    ((holonomicComplexes _).ι.map_isZero h)

section Complement

variable (s : S ⟶ X) [IsClosedImmersion (toSchemeHom s)] {U : X.obj.left.Opens}

include I in
/-- Extensions from the complement have no extraordinary inverse image on a closed subvariety. -/
theorem isZero_holPull_openDirectImage (hs : ∀ y, toSchemeHom s y ∉ U)
    (N : Hol.{w} (restrictOpen X U)) :
    IsZero ((P.holPull s).obj ((P.holPush (openInclusion X U)).obj N)) := by
  obtain ⟨adj, -⟩ := I.closedAdj s ‹_›
  refine (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv _ _).symm.injective
    (((P.holOpenAdjunction (openInclusion X U)).homEquiv _ _).symm.injective ?_))
  exact (isZero_holPull_holPush s hs _).eq_of_src _ _

variable [IsAlgClosed k] (hU : ∀ x, x ∉ U → x ∈ Set.range (toSchemeHom s))

include hU in
/-- A closed subvariety and its complement detect holonomic complexes. -/
theorem isZero_of_isZero_holPull {M : Hol.{w} X} (h₁ : IsZero ((P.holPull s).obj M))
    (h₂ : IsZero ((P.holPull (openInclusion X U)).obj M)) : IsZero M := by
  let U' : Opens X.obj.left.toTopCat := U
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U' (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj))) := by assumption
  have : IsClosedImmersion s.hom.left := ‹IsClosedImmersion (toSchemeHom s)›
  refine IsZero.of_full_of_faithful_of_isZero (holonomicComplexes X.obj).ι _ ?_
  refine isZero_of_isZero_derivedInverseImage s.hom (V := U') hU M.property
    ((isZero_shriekPullback_openInclusion_iff X U M.property).1
      ((holonomicComplexes _).ι.map_isZero h₂)) ?_
  exact (isZero_shriekPullback_iff s.hom M.obj).1 ((holonomicComplexes _).ι.map_isZero h₁)

include I hU in
/-- A holonomic complex without extraordinary inverse image on a closed subvariety is extended from
its complement. -/
theorem isIso_unit_of_isZero_holPull (hs : ∀ y, toSchemeHom s y ∉ U) {T : Hol.{w} X}
    (hT : IsZero ((P.holPull s).obj T)) :
    IsIso ((P.holOpenAdjunction (openInclusion X U)).unit.app T) := by
  obtain ⟨C, f, d, hΔ⟩ :=
    distinguished_cocone_triangle ((P.holOpenAdjunction (openInclusion X U)).unit.app T)
  refine (Triangle.isZero₃_iff_isIso₁ _ hΔ).1 (isZero_of_isZero_holPull (P := P) s hU ?_ ?_)
  · exact Triangle.isZero₃_of_isIso₁ _ ((P.holPull s).map_distinguished _ hΔ)
      (hT.isIso (isZero_holPull_openDirectImage I s hs _) _)
  · exact Triangle.isZero₃_of_isIso₁ _ ((P.holPull (openInclusion X U)).map_distinguished _ hΔ)
      (isIso_holPull_unit P U T)

end Complement

variable [IsAlgClosed k]

include I in
/-- The sections of a complex on an open supported in a closed subvariety differ from all its
sections by a complex extended from the complement. -/
theorem trW_closedCounit {V : X.obj.left.Opens} (c : S ⟶ restrictOpen X V)
    [IsClosedImmersion (toSchemeHom c)] {E : Opens X.obj.left.toTopCat}
    [HasDerivedCategory.{w'}
      (SheafOfModules.{u} (restrictSheafRing E (differentialOperatorSheaf X.obj)))]
    (hc : ∀ y, (toSchemeHom c y).1 ∉ E)
    (hE : ∀ x : V.toScheme, x.1 ∉ E → x ∈ Set.range (toSchemeHom c))
    (adj : P.holPush c ⊣ P.holPull c) [IsIso adj.unit] (N : Hol.{w} (restrictOpen X V)) :
    (supportOutside E (differentialOperatorSheaf X.obj)).rightOrthogonal.trW
      ((holonomicComplexes X.obj).ι.map
        ((P.holPush (openInclusion X V)).map (adj.counit.app N))) := by
  let j := openInclusion X V
  let U : (restrictOpen X V).obj.left.Opens := toSchemeHom j ⁻¹ᵁ E
  obtain ⟨T, f, d, hΔ⟩ := distinguished_cocone_triangle (adj.counit.app N)
  refine ObjectProperty.trW.mk _ ((holonomicComplexes X.obj).ι.map_distinguished _
    ((P.holPush j).map_distinguished _ hΔ)) ?_
  have hT : IsZero ((P.holPull c).obj T) := by
    refine Triangle.isZero₃_of_isIso₁ _ ((P.holPull c).map_distinguished _ hΔ) ?_
    have h : IsIso (adj.unit.app ((P.holPull c).obj N)) := NatIso.isIso_app_of_isIso adj.unit _
    have h' : IsIso (adj.unit.app ((P.holPull c).obj N) ≫
        (P.holPull c).map (adj.counit.app N)) := by
      rw [adj.right_triangle_components N]
      exact IsIso.id _
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h h'
  have := isIso_unit_of_isZero_holPull I c (U := U) hE hc hT
  let e := (P.holPush j).mapIso (asIso ((P.holOpenAdjunction (openInclusion _ U)).unit.app T)) ≪≫
    (I.nonempty_pushComp (openInclusion _ U) j).some.app _
  have : IsOpenImmersion (toSchemeHom (openInclusion (restrictOpen X V) U ≫ j)) :=
    inferInstanceAs (IsOpenImmersion (toSchemeHom (openInclusion (restrictOpen X V) U) ≫
      toSchemeHom (openInclusion X V)))
  exact ObjectProperty.prop_of_iso _ ((holonomicComplexes X.obj).ι.mapIso e).symm
    (rightOrthogonal_directImage (openInclusion (restrictOpen X V) U ≫ j) (fun y => y.2) _)

variable {Z : Set X.obj.left.toTopCat} (hZ : IsLocallyClosed Z)

include I in
/-- **The part of a holonomic complex supported in a smooth locally closed subset.** -/
theorem isSupportedPart_holonomic
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing (coborderOpens hZ) (differentialOperatorSheaf X.obj)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing (exteriorOpens Z) (differentialOperatorSheaf X.obj)))]
    (c : S ⟶ restrictOpen X (coborderScheme hZ))
    [IsClosedImmersion (toSchemeHom c)] (hc : ∀ y, (toSchemeHom c y).1 ∈ Z)
    (hc' : ∀ x : (coborderScheme hZ).toScheme, x.1 ∈ Z → x ∈ Set.range (toSchemeHom c))
    (adj : P.holPush c ⊣ P.holPull c) [IsIso adj.unit] (B : Hol.{w} X) :
    IsSupportedPart hZ
      ((holonomicComplexes X.obj).ι.map
        ((P.holOpenAdjunction (openInclusion X (coborderScheme hZ))).unit.app B))
      ((holonomicComplexes X.obj).ι.map ((P.holPush (openInclusion X (coborderScheme hZ))).map
        (adj.counit.app ((P.holPull (openInclusion X (coborderScheme hZ))).obj B)))) where
  trW_left := trW_openUnit (coborderOpens hZ) B
  trW_right := trW_closedCounit I c (E := exteriorOpens Z)
    (fun y h => h (subset_closure (hc y)))
    (fun x hx => hc' x ((mem_iff_mem_coborder_not_mem_exterior hZ).2 ⟨x.2, hx⟩)) adj _
  supportOutside := supportOutside_closedDirectImage I c (E := exteriorOpens Z)
    (fun y h => h (subset_closure (hc y))) _
  rightOrthogonal := rightOrthogonal_directImage (openInclusion X (coborderScheme hZ))
    (fun y => y.2) _

include I in
/-- **Maps out of an extension by zero.** For an immersion `i` with image `Z` the maps from `M_Z` to
a holonomic complex `B` are the maps `M ⟶ i_* i^! B`, naturally in both. -/
theorem exists_extendByZero_homEquiv (i : S ⟶ X) [IsImmersion (toSchemeHom i)]
    (hi : Set.range (toSchemeHom i) = Z) :
    ∃ Λ : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) (B : Hol.{w} X),
        ((singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B.obj) ≃
          ((singleFunctor _ 0).obj M ⟶ ((P.holPush i).obj ((P.holPull i).obj B)).obj),
      (∀ ⦃M M' : SheafOfModules.{u} (differentialOperatorSheaf X.obj)⦄ (φ : M ⟶ M')
        (B : Hol.{w} X) (f : (singleFunctor _ 0).obj ((extendByZero hZ).obj M') ⟶ B.obj),
        Λ M B ((singleFunctor _ 0).map ((extendByZero hZ).map φ) ≫ f) =
          (singleFunctor _ 0).map φ ≫ Λ M' B f) ∧
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) ⦃B B' : Hol.{w} X⦄
        (g : B ⟶ B') (f : (singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶ B.obj),
        Λ M B' (f ≫ g.hom) = Λ M B f ≫ ((P.holPush i).map ((P.holPull i).map g)).hom := by
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (coborderOpens hZ) (differentialOperatorSheaf X.obj)))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (exteriorOpens Z) (differentialOperatorSheaf X.obj)))
  let j := openInclusion X (coborderScheme hZ)
  obtain ⟨c, _, hc⟩ := exists_lift_coborderScheme hZ i hi
  have hcy : ∀ y, (toSchemeHom c y).1 = toSchemeHom i y := fun y =>
    congrArg (fun m : S ⟶ X => toSchemeHom m y) hc
  obtain ⟨adj, _⟩ := I.closedAdj c ‹_›
  have h := fun B : Hol.{w} X => isSupportedPart_holonomic I hZ c
    (fun y => hi.le ⟨y, (hcy y).symm⟩) (fun x hx => by
      obtain ⟨y, hy⟩ := hi.ge hx
      exact ⟨y, Subtype.ext ((hcy y).trans hy)⟩) adj B
  obtain ⟨τ⟩ : Nonempty ((P.holPull j ⋙ P.holPull c) ⋙ P.holPush c ⋙ P.holPush j ≅
      P.holPull i ⋙ P.holPush i) :=
    ⟨Functor.isoWhiskerRight ((P.nonempty_holPullComp c j).some ≪≫
        eqToIso (congrArg (fun m : S ⟶ X => P.holPull m) hc)) _ ≪≫
      Functor.isoWhiskerLeft _ ((I.nonempty_pushComp c j).some ≪≫
        eqToIso (congrArg (fun m : S ⟶ X => P.holPush m) hc))⟩
  let ι := (holonomicComplexes X.obj).ι
  exact IsSupportedPart.exists_natural_homEquiv (X := X.obj.left.toTopCat) (hZ := hZ) (B := ι)
    (J := (P.holPull j ⋙ P.holPush j) ⋙ ι)
    (Q := ((P.holPull j ⋙ P.holPull c) ⋙ P.holPush c ⋙ P.holPush j) ⋙ ι)
    (Q' := (P.holPull i ⋙ P.holPush i) ⋙ ι)
    (u := { app := fun B => ι.map ((P.holOpenAdjunction j).unit.app B)
            naturality := fun B B' g => (ι.map_comp _ _).symm.trans
              ((congrArg ι.map ((P.holOpenAdjunction j).unit.naturality g)).trans
                (ι.map_comp _ _)) })
    (a := { app := fun B => ι.map ((P.holPush j).map (adj.counit.app ((P.holPull j).obj B)))
            naturality := fun B B' g => (ι.map_comp _ _).symm.trans
              ((congrArg ι.map (((P.holPush j).map_comp _ _).symm.trans
                ((congrArg (P.holPush j).map (adj.counit.naturality ((P.holPull j).map g))).trans
                  ((P.holPush j).map_comp _ _)))).trans (ι.map_comp _ _)) })
    h (Functor.isoWhiskerRight τ ι)

end SatakeTheory
