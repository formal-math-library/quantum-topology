import Canon.Lemmas.SatakeTheory.ClosedCohomology.FundamentalClass
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.ClosedPart

/-!
# Restriction of classes along a closed immersion

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties of one codimension with a
fundamental class `γ`, carrying the closed `Z` into the closed `Z'`. Every class on `Z'` has exactly
one restriction to `Z`.

## Main results

* `SatakeTheory.existsUnique_restriction`: the restriction of the constant sheaves.
* `SatakeTheory.existsUnique_isRestriction`: the restriction of classes.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] {g : X ⟶ Y}
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [IsClosedImmersion g.left] {Z : Set X.left} (hZ : IsClosed Z) {Z' : Set Y.left}
  (hZ' : IsClosed Z') (hsub : ∀ x ∈ Z, g.left x ∈ Z') {d : ℕ}

theorem comp_map_comp {C D : Type*} [Category C] [Category D] (S : C ⥤ D) {A : D} {B B' B'' : C}
    (c : A ⟶ S.obj B) (f : B ⟶ B') (f' : B' ⟶ B'') :
    c ≫ S.map (f ≫ f') = (c ≫ S.map f) ≫ S.map f' := by
  simp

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
/-- **The constant sheaf on `Z'` restricts to that on `Z`** in exactly one way that extends a given
class of the immersion. -/
theorem existsUnique_restriction [IsAlgClosed k]
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d) :
    ∃! r : ShiftedHom (constantComplex Y hZ')
        ((pushforwardDModule g).mapDerivedCategory.obj (constantComplex X hZ)) (d : ℤ),
      toConstantComplex Y hZ' ≫ r = γ.hom ≫
        (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).inv.app _ ≫
          (pushforwardDModule g).mapDerivedCategory.map (toConstantComplex X hZ))⟦(d : ℤ)⟧' :=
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
  comp_shiftedHom_map _ (hr.trans (comp_map_comp _ _ _ _)) x h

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
  obtain ⟨r, hr, hur⟩ := existsUnique_restriction hZ hZ' hsub γ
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
  refine ⟨x, fun r' hr' => ?_, fun y hy => hux y (hy r hr).symm⟩
  obtain rfl : r' = r := hur r' hr'
  exact hx.symm

end SatakeTheory

end
