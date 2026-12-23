import Canon.Lemmas.SatakeTheory.ClosedCohomology.IntegerDegrees
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal
import Canon.Lemmas.SatakeTheory.PushforwardCup

/-!
# Cup products with the restriction of a class on the variety

The restriction of a class on the variety to a closed subset multiplies as the class does.

## Main results

* `SatakeTheory.existsUnique_classRestriction`: the restriction of a class.
* `SatakeTheory.ambientClass_closedCup`: its cup products.
-/

universe w v u t

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

section Generic

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] [HasDerivedCategory C] {O O' M : C} {K : DerivedCategory C}

/-- Composition with a class on the left, for maps that come from a complex. -/
theorem map_comp_comp_eq {a : ℕ} {i l : ℤ} {c : Ext O O a} {c' : Ext O' O' a} {ι : O' ⟶ O}
    (hc : (Ext.mk₀ ι).comp c (zero_add a) = c'.comp (Ext.mk₀ ι) (add_zero a))
    {t : (singleFunctor C 0).obj O ⟶ K} {x : ShiftedHom K K (a : ℤ)}
    (hx : t ≫ x = c.hom ≫ t⟦(a : ℤ)⟧' ) (g : ShiftedHom K ((singleFunctor C 0).obj M) i)
    (h : i + a = l) :
    (singleFunctor C 0).map ι ≫ t ≫ x.comp g h =
      ShiftedHom.comp c'.hom ((singleFunctor C 0).map ι ≫ t ≫ g) h := by
  have h₁ := congrArg Ext.hom hc
  rw [Ext.comp_hom, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at h₁
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hx, reassoc_of% h₁]

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [CharZero k] in
/-- A class commutes with the inclusions of the parts. -/
theorem ι_comp_class {a : ℕ} (c : Ext (structureModule X) (structureModule X) a) (n : ℕ) :
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp c (zero_add a) =
      (classOfDim X c n).comp (Ext.mk₀ (sectionsSupportedInι (structureModule X)
        (dimensionLocus X n))) (add_zero a) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_structureModule (dimensionProjection X n)
  have hc : c.comp (Ext.mk₀ (dimensionProjection X n)) (add_zero a) =
      (Ext.mk₀ (dimensionProjection X n)).comp c (zero_add a) := hθ ▸ comp_app_eq_app_comp θ c
  unfold classOfDim
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    retraction_comp_ι, hc, Ext.mk₀_comp_mk₀_assoc, ← retraction_comp_ι, ← Category.assoc,
    ι_comp_retraction, Category.id_comp]

omit [CharZero k] [Smooth X.hom] in
/-- Cup product by a class in a degree that adds is the composite. -/
theorem cupInDegree_add {a : ℕ} {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (c : Ext O O a) (i l : ℤ) (hl : i + a = l)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : IntExt O M i) (j : ℕ)
    (hj : (j : ℤ) = i) :
    cupInDegree X c i l hl M x ⟨a + j, by omega⟩ = c.comp (x ⟨j, hj⟩) rfl := by
  simp only [cupInDegree, LinearMap.pi_apply]
  rw [dif_pos (Nat.le_add_right a j)]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Ext.precompOfLinear,
    Ext.bilinearCompOfLinear, LinearMap.coe_mk, AddHom.coe_mk]
  have hja : a + j - a = j := Nat.add_sub_cancel_left a j
  have key : ∀ (t : ℕ) (ht : (t : ℤ) = i) (h₁ : a + t = a + j), t = j →
      c.comp (x ⟨t, ht⟩) h₁ = c.comp (x ⟨j, hj⟩) rfl := by
    rintro t ht h₁ rfl
    rfl
  exact key _ _ _ hja

variable [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}

variable (hZ) in
/-- **Every class on the variety has exactly one restriction to a closed subset.** -/
theorem existsUnique_classRestriction {a : ℕ}
    (c : Ext (structureModule X) (structureModule X) a) : ∃! x : closedCohomology X hZ a,
      toConstantComplex X hZ ≫ x = c.hom ≫ (toConstantComplex X hZ)⟦(a : ℤ)⟧' := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  have : (holonomicComplexes X).IsTriangulated :=
    inferInstanceAs (boundedHomologyIn (IsHolonomicDModule (X := X))).IsTriangulated
  exact (bijective_toConstantComplex_comp
    ((holonomicComplexes X).le_shift (a : ℤ) _ (holonomicComplexes_constantComplex X hZ))
    ((supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift (a : ℤ) _
      (supportOutside_constantComplex X hZ))).existsUnique _

/-- **The cup product with the restriction of a class on the variety** is the product with the
class. -/
theorem ambientClass_closedCup {a : ℕ} {c : Ext (structureModule X) (structureModule X) a}
    {x : closedCohomology X hZ a}
    (hx : toConstantComplex X hZ ≫ x = c.hom ≫ (toConstantComplex X hZ)⟦(a : ℤ)⟧' )
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {i l : ℤ} (h : i + a = l)
    (g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) i) (n : ℕ) :
    ambientClass n (closedCup x g l h) =
      cupInDegree X (classOfDim X c n) i l h M (ambientClass n g) := by
  refine funext fun ⟨m, hm⟩ => ?_
  subst hm
  by_cases ha : a ≤ m
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain rfl : i = j := by push_cast at h; omega
    refine Eq.trans (Ext.homEquiv.injective ((Ext.homEquiv.apply_symm_apply _).trans ?_))
      (cupInDegree_add _ _ _ h M (ambientClass n g) j rfl).symm
    refine (map_comp_comp_eq (ι_comp_class c n) hx g h).trans
      (Eq.trans ?_ (Ext.comp_hom _ _ rfl).symm)
    exact congrArg (fun z => ShiftedHom.comp _ z _) (Ext.homEquiv.apply_symm_apply _).symm
  · have h₀ : (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X)
        (dimensionLocus X n)) ≫ toConstantComplex X hZ ≫ g = 0 :=
      (subsingleton_hom_shift_of_neg (structureModuleOfDim X n) M (by omega)).elim _ _
    have h₁ := (map_comp_comp_eq (ι_comp_class c n) hx g h).trans
      ((congrArg (fun z => ShiftedHom.comp _ z _) h₀).trans (ShiftedHom.comp_zero _ _ _))
    simp only [cupInDegree, LinearMap.pi_apply, dif_neg ha]
    exact (congrArg Ext.homEquiv.symm h₁).trans (Ext.homAddEquiv.symm.map_zero)

end SatakeTheory

end
