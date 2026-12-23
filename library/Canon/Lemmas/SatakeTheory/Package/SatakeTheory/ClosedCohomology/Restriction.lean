import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.FundamentalClass
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ClosedPart

/-!
# Restriction of classes along a closed immersion

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties of one codimension with a
fundamental class `γ`, carrying the closed `Z` into the closed `Z'`. Every class on `Z'` has exactly
one restriction to `Z`.

## Main results

* `SatakeTheory.existsUnique_isRestriction`: the restriction of classes.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

section Generic

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [Category* D] [Abelian D]
  [HasExt D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {d : ℕ}

/-- A class into an image, followed by the image of a map out of its target. -/
def extendedClass {A : C} {B : D} (γ : Ext B (F.obj A) d) {K : DerivedCategory C}
    (t : (singleFunctor C 0).obj A ⟶ K) :
    ShiftedHom ((singleFunctor D 0).obj B) (F.mapDerivedCategory.obj K) (d : ℤ) :=
  γ.hom ≫ ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫ F.mapDerivedCategory.map t)⟦(d : ℤ)⟧'

variable {F} {A : C} {B : D} {γ : Ext B (F.obj A) d} {K : DerivedCategory C}
  {K' : DerivedCategory D} {t : (singleFunctor C 0).obj A ⟶ K}
  {t' : (singleFunctor D 0).obj B ⟶ K'}
  {r : ShiftedHom K' (F.mapDerivedCategory.obj K) (d : ℤ)}

/-- What holds for all maps that extend a class, with the class written out. -/
theorem forall_eq_extendedClass {P : ShiftedHom K' (F.mapDerivedCategory.obj K) (d : ℤ) → Prop}
    (h : ∀ r, t' ≫ r = γ.hom ≫ ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫
      F.mapDerivedCategory.map t)⟦(d : ℤ)⟧' → P r) :
    ∀ r, t' ≫ r = extendedClass F γ t → P r :=
  h

/-- The same with the class written out. -/
theorem eq_extendedClass_iff : t' ≫ r = extendedClass F γ t ↔ t' ≫ r = γ.hom ≫
    ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫ F.mapDerivedCategory.map t)⟦(d : ℤ)⟧' :=
  Iff.rfl

/-- A map that extends a class, followed by the image of a map. -/
theorem comp_comp_map_of_eq_extendedClass (hr : t' ≫ r = extendedClass F γ t)
    {N : DerivedCategory C} {j i : ℤ} (x : ShiftedHom K N j) (h : j + d = i) :
    t' ≫ r.comp (x.map F.mapDerivedCategory) h =
      (CupTransfer.overImage F γ).comp (ShiftedHom.map (t ≫ x) F.mapDerivedCategory) h :=
  comp_shiftedHom_map _ (hr.trans (by simp [extendedClass, CupTransfer.overImage])) x h

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] {g : X ⟶ Y}
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [IsClosedImmersion g.left] {Z : Set X.left} (hZ : IsClosed Z) {Z' : Set Y.left}
  (hZ' : IsClosed Z') (hsub : ∀ x ∈ Z, g.left x ∈ Z') {d : ℕ}

include hsub in
/-- The image of the constant sheaf on `Z` is a holonomic complex that vanishes off `Z'`. -/
theorem image_constantComplex [IsAlgClosed k] (i : ℤ) :
    holonomicComplexes Y
        (((pushforwardDModule g).mapDerivedCategory.obj (constantComplex X hZ))⟦i⟧) ∧
      supportOutside (Closeds.compl ⟨Z', hZ'⟩) (differentialOperatorSheaf Y)
        (((pushforwardDModule g).mapDerivedCategory.obj (constantComplex X hZ))⟦i⟧) := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z', hZ'⟩) (differentialOperatorSheaf Y)
  exact ⟨(holonomicComplexes Y).le_shift _ _
      (holonomicComplexes_map g (holonomicComplexes_constantComplex X hZ)),
    (supportOutside (Closeds.compl ⟨Z', hZ'⟩) (differentialOperatorSheaf Y)).le_shift _ _
      (supportOutside_map (U := Closeds.compl ⟨Z, hZ⟩) (fun x hx hxZ => hx (hsub x hxZ))
        (supportOutside_constantComplex X hZ))⟩

include hsub in
/-- The same as `SatakeTheory.existsUnique_restriction`. -/
theorem existsUnique_comp_eq_extendedClass [IsAlgClosed k]
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d) :
    ∃! r : ShiftedHom (constantComplex Y hZ')
        ((pushforwardDModule g).mapDerivedCategory.obj (constantComplex X hZ)) (d : ℤ),
      toConstantComplex Y hZ' ≫ r =
        extendedClass (pushforwardDModule g) γ (toConstantComplex X hZ) :=
  (bijective_toConstantComplex_comp (image_constantComplex hZ hZ' hsub (d : ℤ)).1
    (image_constantComplex hZ hZ' hsub (d : ℤ)).2).existsUnique _

omit [IsClosedImmersion g.left] in
/-- The restriction of the constant sheaf on `Z'` to that on `Z`, followed by a class on `Z`, read
on the structure sheaf. -/
theorem toConstantComplex_comp_map {γ : Ext (structureModule Y)
      ((pushforwardDModule g).obj (structureModule X)) d}
    {r : ShiftedHom (constantComplex Y hZ')
      ((pushforwardDModule g).mapDerivedCategory.obj (constantComplex X hZ)) (d : ℤ)}
    (hr : toConstantComplex Y hZ' ≫ r = γ.hom ≫
      (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).inv.app _ ≫
        (pushforwardDModule g).mapDerivedCategory.map (toConstantComplex X hZ))⟦(d : ℤ)⟧' )
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} {j i : ℤ}
    (x : ShiftedHom (constantComplex X hZ) N j) (h : j + d = i) :
    toConstantComplex Y hZ' ≫ r.comp (x.map (pushforwardDModule g).mapDerivedCategory) h =
      (shiftedClass g γ).comp (ShiftedHom.map (toConstantComplex X hZ ≫ x)
        (pushforwardDModule g).mapDerivedCategory) h :=
  comp_comp_map_of_eq_extendedClass (eq_extendedClass_iff.2 hr) x h

include hsub in
/-- **Every class on `Z'` has exactly one restriction to `Z`.** -/
theorem existsUnique_isRestriction [IsAlgClosed k]
    (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + d))
    {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}
    (hγ : IsFundamentalClass γ) {a : ℕ} (x' : closedCohomology Y hZ' a) :
    ∃! x : closedCohomology X hZ a, IsRestriction γ x' x := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  have hK := (holonomicComplexes X).le_shift (a : ℤ) _ (holonomicComplexes_constantComplex X hZ)
  have hK' := (supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift
    (a : ℤ) _ (supportOutside_constantComplex X hZ)
  obtain ⟨hM, hM'⟩ := image_constantComplex (g := g) hZ hZ' hsub ((d : ℤ) + a)
  obtain ⟨r, hr, hur⟩ := existsUnique_comp_eq_extendedClass hZ hZ' hsub γ
  have hφ : Function.Bijective fun x : ShiftedHom (constantComplex X hZ) (constantComplex X hZ)
      (a : ℤ) => ShiftedHom.comp r (x.map (pushforwardDModule g).mapDerivedCategory)
        (add_comm (a : ℤ) d) := by
    refine ((bijective_toConstantComplex_comp hM hM').of_comp_iff' _).1 ?_
    have h := (bijective_shiftedClass_comp hc hγ (holonomicComplexes_constantComplex X hZ)
      (add_comm (a : ℤ) d)).comp (bijective_toConstantComplex_comp hK hK')
    convert h using 1
    funext x
    exact toConstantComplex_comp_map hZ hZ' hr x _
  obtain ⟨x, hx, hux⟩ := hφ.existsUnique (ShiftedHom.comp x' r rfl)
  refine ⟨x, fun r' hr' => ?_, fun y hy => ?_⟩
  · have h := eq_extendedClass_iff.2 hr'
    obtain rfl : r' = r := hur r' h
    exact hx.symm
  · have h := forall_eq_extendedClass hy
    exact hux y (h r hr).symm

end SatakePackage.SatakeTheory

end
