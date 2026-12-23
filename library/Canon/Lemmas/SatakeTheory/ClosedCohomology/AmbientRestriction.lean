import Canon.Lemmas.SatakeTheory.ClosedCohomology.AmbientCup
import Canon.Lemmas.SatakeTheory.ClosedCohomology.CupProduct
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Restriction

/-!
# Restrictions of classes on the varieties

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties with a class `γ`, and let the class
`c` on `X` be the restriction of the class `c'` on `Y`. Then the restriction of `c` to a closed
subset of `X` is that of the restriction of `c'` to a closed subset of `Y` that contains its image.

## Main results

* `SatakeTheory.isRestriction_of_comp_eq`: the restrictions restrict to each other.
* `SatakeTheory.isCupProduct_iff_cupInDegree`: their cup products.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

/-- Two classes that agree with given ones after a map, composed with a map that extends a class. -/
theorem comp_comp_eq_of_intertwine {C : Type*} [Category C] [HasShift C ℤ] {A B K L : C}
    {a d s : ℤ} {t : B ⟶ K} {w : A ⟶ L} {g : ShiftedHom B A d} {r : ShiftedHom K L d}
    {c : ShiftedHom B B a} {x : ShiftedHom K K a} {e : ShiftedHom A A a} {z : ShiftedHom L L a}
    (hr : t ≫ r = g ≫ w⟦d⟧' ) (hx : t ≫ x = c ≫ t⟦a⟧' ) (hz : w ≫ z = e ≫ w⟦a⟧' )
    (hs : d + a = s) (hs' : a + d = s) (h : c.comp g hs = g.comp e hs') :
    t ≫ x.comp r hs = t ≫ r.comp z hs' := by
  have h₁ : t ≫ x.comp r hs = c.comp g hs ≫ w⟦s⟧' := by
    simp only [ShiftedHom.comp, Category.assoc]
    rw [reassoc_of% hx, ← Functor.map_comp_assoc, hr, Functor.map_comp_assoc]
    congr 2
    exact (shiftFunctorAdd' C d a s hs).inv.naturality w
  have h₂ : t ≫ r.comp z hs' = g.comp e hs' ≫ w⟦s⟧' := by
    simp only [ShiftedHom.comp, Category.assoc]
    rw [reassoc_of% hr, ← Functor.map_comp_assoc, hz, Functor.map_comp_assoc]
    congr 2
    exact (shiftFunctorAdd' C a d s hs').inv.naturality w
  rw [h₁, h₂, h]

section Generic

variable {C D : Type*} [Category C] [Abelian C] [HasExt C] [HasDerivedCategory C] [Category D]
  [Abelian D] [HasExt D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- The image of a map which agrees with a class after a map. -/
theorem map_comp_map_eq {A : C} {K : DerivedCategory C} {a : ℕ} {c : Ext A A a}
    {t : (singleFunctor C 0).obj A ⟶ K} {x : ShiftedHom K K (a : ℤ)}
    (hx : t ≫ x = c.hom ≫ t⟦(a : ℤ)⟧' ) :
    ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫ F.mapDerivedCategory.map t) ≫
        x.map F.mapDerivedCategory = (c.mapExactFunctor F).hom ≫
      ((F.mapDerivedCategorySingleFunctor 0).inv.app A ≫ F.mapDerivedCategory.map t)⟦(a : ℤ)⟧' := by
  have h := congrArg (fun z => ShiftedHom.map (a := (a : ℤ)) z F.mapDerivedCategory) hx
  have hi : ((F.mapDerivedCategorySingleFunctor 0).hom.app A)⟦(a : ℤ)⟧' ≫
      ((F.mapDerivedCategorySingleFunctor 0).inv.app A)⟦(a : ℤ)⟧' = 𝟙 _ :=
    ((shiftFunctor _ (a : ℤ)).mapIso ((F.mapDerivedCategorySingleFunctor 0).app A)).hom_inv_id
  rw [Ext.mapExactFunctor_hom]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc] at h ⊢
  rw [h, Functor.commShiftIso_hom_naturality, reassoc_of% hi]

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] {g : X ⟶ Y}
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [IsClosedImmersion g.left] {Z : Set X.left} {hZ : IsClosed Z} {Z' : Set Y.left}
  {hZ' : IsClosed Z'} {d a : ℕ}
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}

/-- **Restrictions of classes on the varieties restrict to each other.** -/
theorem isRestriction_of_comp_eq (hsub : ∀ x ∈ Z, g.left x ∈ Z')
    {c : Ext (structureModule X) (structureModule X) a}
    {c' : Ext (structureModule Y) (structureModule Y) a}
    (h : c'.comp γ (rfl : a + d = a + d) =
      γ.comp (c.mapExactFunctor (pushforwardDModule g)) (add_comm d a))
    {x : closedCohomology X hZ a}
    (hx : toConstantComplex X hZ ≫ x = c.hom ≫ (toConstantComplex X hZ)⟦(a : ℤ)⟧' )
    {x' : closedCohomology Y hZ' a}
    (hx' : toConstantComplex Y hZ' ≫ x' = c'.hom ≫ (toConstantComplex Y hZ')⟦(a : ℤ)⟧' ) :
    IsRestriction γ x' x := fun r hr => by
  obtain ⟨hM, hM'⟩ := image_constantComplex (g := g) hZ hZ' hsub ((d : ℤ) + a)
  refine (bijective_toConstantComplex_comp hM hM').1 ?_
  have h' : ∀ (s : ℤ) (hs : (d : ℤ) + a = s) (hs' : (a : ℤ) + d = s),
      ShiftedHom.comp c'.hom γ.hom hs =
        ShiftedHom.comp γ.hom (c.mapExactFunctor (pushforwardDModule g)).hom hs' := by
    intro s hs hs'
    obtain rfl : s = ((a + d : ℕ) : ℤ) := by omega
    have h' := congrArg Ext.hom h
    rwa [Ext.comp_hom, Ext.comp_hom] at h'
  exact comp_comp_eq_of_intertwine hr hx' (map_comp_map_eq (pushforwardDModule g) hx) rfl
    (add_comm _ _) (h' _ _ _)

omit [IsAlgClosed k] in
/-- **The cup products with the restriction of a class on the variety**, for a holonomic module
that lives on the closed subset, are the products with the class. -/
theorem isCupProduct_iff_cupInDegree
    {c : Ext (structureModule X) (structureModule X) a} {x : closedCohomology X hZ a}
    (hx : toConstantComplex X hZ ≫ x = c.hom ≫ (toConstantComplex X hZ)⟦(a : ℤ)⟧' )
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) {e : ℤ}
    (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M) :
    IsCupProduct x h h' ↔
      h' = fun n => cupInDegree X (classOfDim X c n) _ _ (add_assoc _ _ _) M (h n) := by
  refine ⟨fun H => funext fun n => ?_, fun H n => ⟨exists_ambientClass hM hsupp n (h n),
    fun g hg => ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, H⟩ := H n
    rw [← H g hg, ambientClass_closedCup hx, hg]
  · rw [ambientClass_closedCup hx, hg, H]

end SatakeTheory
