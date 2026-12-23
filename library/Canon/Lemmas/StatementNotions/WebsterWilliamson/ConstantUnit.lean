import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClassParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LerayHirsch

/-!
# The map from the constant sheaf to a direct image

The map from the constant sheaf to the direct image of the constant sheaf is compatible with inverse
images of classes. A class that splits the direct image of the constant sheaf splits it by this map
as well.
-/

universe w

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

/-- If an object is split by a morphism of degree `d`, so is its shift by `d`. -/
theorem isIso_desc_of_lower {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [HasBinaryBiproducts C] [∀ n : ℤ, (shiftFunctor C n).Additive] {B D G : C} {d : ℤ} {v : B ⟶ G}
    {h : ShiftedHom D G d} (hv : IsIso (biprod.desc v (lower h))) :
    IsIso (biprod.desc ((shiftFunctor C d).map v) h) := by
  let S := shiftFunctor C d
  have := preservesBinaryBiproducts_of_preservesBiproducts S
  have h₁ := biprod.mapBiprod_inv_map_desc S _ _ v (lower h)
  let t : D ≅ S.obj (D⟦-d⟧) := (shiftFunctorCompIsoId C (-d) d (neg_add_cancel d)).symm.app D
  have ht : t.hom ≫ S.map (lower h) = h := by
    rw [comp_map_lower t.hom h (neg_add_cancel d) (add_zero d)]
    refine Eq.trans ?_ (h.mk₀_id_comp 0 rfl)
    congr 1
    simp [t, shiftFunctorCompIsoId, ShiftedHom.mk₀, shiftFunctorZero']
  have h₂ : biprod.desc (S.map v) h = (biprod.mapIso (Iso.refl _) t).hom ≫
      (S.mapBiprod _ _).inv ≫ S.map (biprod.desc v (lower h)) := by
    rw [h₁]
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp
    · simp [ht]
  rw [h₂]
  infer_instance

variable {k : Type} [CommRing k] {X Y : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

attribute [local instance] directImagePlusCommShift

theorem commShift_directImageAdjunction (f : X ⟶ Y) : (directImageAdjunction k f).CommShift ℤ :=
  (directImageAdjunction k f).commShift_of_leftAdjoint ℤ

attribute [local instance] commShift_directImageAdjunction

variable (k) in
/-- The map from the constant sheaf to the direct image of the constant sheaf. -/
abbrev constantUnit (f : X ⟶ Y) : constantPlus k Y ⟶ (directImagePlus k f).obj (constantPlus k X) :=
  unitMap (directImageAdjunction k f) (pullConstantIso f)

/-- The inverse image of a class lies over the class. -/
theorem isOver_pullClass (f : X ⟶ Y) {n : ℤ} (a : CohomologyClass k Y n) :
    IsOver (directImagePlus k f) (constantUnit k f) a (pullClass f a) :=
  isOver_transport (directImageAdjunction k f) (pullConstantIso f) a

/-- A splitting of the direct image of the constant sheaf by a class. -/
theorem isIso_desc_constantUnit {f : X ⟶ Y} {d : ℤ} {c : CohomologyClass k X d}
    (h : IsIso (biprod.desc ((directImageAdjunction k f).unit.app (constantPlus k Y))
      (lower (classEquiv f d c)))) :
    IsIso (biprod.desc ((shiftFunctor _ d).map (constantUnit k f))
      (constantUnit k f ≫ c.map (directImagePlus k f))) := by
  let P := directImagePlus k f
  let S := shiftFunctor (DPlus k Y) d
  let e := pullConstantIso (k := k) f
  have h₁ := isIso_desc_of_lower h
  have h₂ : classEquiv f d c ≫ S.map (P.map e.hom) = constantUnit k f ≫ c.map P := by
    simp [classEquiv, shiftedHomEquiv, Iso.homCongr, Adjunction.homEquiv_unit, constantUnit,
      unitMap, ShiftedHom.map, S, P, e]
  have h₃ : biprod.desc (S.map (constantUnit k f)) (constantUnit k f ≫ c.map P) =
      biprod.desc (S.map ((directImageAdjunction k f).unit.app (constantPlus k Y)))
        (classEquiv f d c) ≫ S.map (P.map e.hom) := by
    rw [← h₂]
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp [constantUnit, unitMap, P, e]
    · simp
  rw [h₃]
  infer_instance

/-- The unit of a composite of maps and the composite of their adjunctions. -/
theorem isIso_unit_comp {Z : TopCat.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsIso (directImageAdjunction k (f ≫ g)).unit) :
    IsIso ((directImageAdjunction k g).comp (directImageAdjunction k f)).unit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun E ↦
    isIso_unit_app_of_leftAdjoint_iso (directImageAdjunction k (f ≫ g)) _
      (inverseImagePlusCompIso f g).symm E

end StatementNotions.WebsterWilliamson
