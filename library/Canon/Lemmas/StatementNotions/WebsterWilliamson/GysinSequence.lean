import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.EulerClass

/-!
# The Gysin sequence

For a map `p : P ⟶ X` with an Euler class `c` in degree two, the pull-back of cohomology classes
and the multiplication by `c` form a long exact sequence.  Euler classes pull back along squares
with base change.
-/

universe w u

open CategoryTheory Limits Pretriangulated TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {L : C ⥤ D}
  {R : D ⥤ C} (adj : L ⊣ R)

/-- Morphisms of degree `n` between images under a left adjoint. -/
def shiftedHomEquiv [R.CommShift ℤ] (X : C) (Y : D) (n : ℤ) :
    ShiftedHom (L.obj X) Y n ≃ ShiftedHom X (R.obj Y) n :=
  (adj.homEquiv X (Y⟦n⟧)).trans (Iso.homToEquiv ((R.commShiftIso n).app Y))

/-- The image of a morphism under a left adjoint is the composite with the unit. -/
theorem shiftedHomEquiv_map [L.CommShift ℤ] [R.CommShift ℤ] [adj.CommShift ℤ] {X Y : C} {n : ℤ}
    (a : ShiftedHom X Y n) :
    shiftedHomEquiv adj X (L.obj Y) n (a.map L) = a ≫ (adj.unit.app Y)⟦n⟧' := by
  simp [shiftedHomEquiv, ShiftedHom.map, Adjunction.homEquiv_unit, Adjunction.shift_unit_app]

/-- The bijection between morphisms takes zero to zero. -/
theorem shiftedHomEquiv_zero [R.CommShift ℤ] [Preadditive C] [Preadditive D] [R.Additive]
    (X : C) (Y : D) (n : ℤ) : shiftedHomEquiv adj X Y n 0 = 0 := by
  simp [shiftedHomEquiv, Adjunction.homEquiv_unit]

end Adjunction

variable {k : Type u} [CommRing k] {P X P' X' : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

attribute [local instance] directImagePlusCommShift

/-- Cohomology classes of `P` are morphisms of the constant sheaf of `X` into the direct image of
the constant sheaf of `P`. -/
def classEquiv (p : P ⟶ X) (n : ℤ) :
    CohomologyClass k P n ≃ ShiftedHom (constantPlus k X)
      ((directImagePlus k p).obj ((inverseImagePlus k p).obj (constantPlus k X))) n :=
  (Iso.homCongr (pullConstantIso p).symm ((shiftFunctor _ n).mapIso (pullConstantIso p).symm)).trans
    (shiftedHomEquiv (directImageAdjunction k p) _ _ n)

/-- Inverse images of cohomology classes are composites with the unit. -/
theorem classEquiv_pullClass (p : P ⟶ X) {n : ℤ} (a : CohomologyClass k X n) :
    classEquiv p n (pullClass p a) =
      a ≫ ((directImageAdjunction k p).unit.app (constantPlus k X))⟦n⟧' := by
  have := (directImageAdjunction k p).commShift_of_leftAdjoint ℤ
  refine Eq.trans ?_ (shiftedHomEquiv_map (directImageAdjunction k p) a)
  refine congrArg (shiftedHomEquiv (directImageAdjunction k p) _ _ n) ?_
  simp [pullClass, transport, Iso.homCongr]

theorem classEquiv_zero (p : P ⟶ X) (n : ℤ) : classEquiv (k := k) p n 0 = 0 := by
  refine Eq.trans ?_ (shiftedHomEquiv_zero (directImageAdjunction k p) _ _ n)
  refine congrArg (shiftedHomEquiv (directImageAdjunction k p) _ _ n) ?_
  simp [Iso.homCongr]

/-- The class `c` is the Euler class of `p`: it is the boundary map of a triangle on the unit of `p`
at the constant sheaf, whose third object is the constant sheaf in degree one. -/
abbrev HasEulerClass (p : P ⟶ X) (c : CohomologyClass k X 2) : Prop :=
  IsEulerClass ((directImageAdjunction k p).unit.app (constantPlus k X)) c

namespace HasEulerClass

variable {p : P ⟶ X} {c : CohomologyClass k X 2} (h : HasEulerClass p c)
include h

/-- The Euler class vanishes on `P`. -/
theorem pullClass_eq_zero : pullClass p c = 0 :=
  (classEquiv p 2).injective
    ((classEquiv_pullClass p c).trans (h.comp_eq_zero.trans (classEquiv_zero p 2).symm))

/-- A class that vanishes on `P` is a multiple of the Euler class. -/
theorem exists_comp {m n : ℤ} (hmn : 2 + m = n) {a : CohomologyClass k X n}
    (ha : pullClass p a = 0) : ∃ b : CohomologyClass k X m, a = b.comp c hmn :=
  IsEulerClass.exists_comp h hmn a (by rw [← classEquiv_pullClass, ha, classEquiv_zero])

/-- The Euler class is injective where the cohomology of `P` vanishes. -/
theorem eq_zero {l m n : ℤ} (hl : 1 + m = l) (hn : 2 + m = n)
    (hP : ∀ x : CohomologyClass k P l, x = 0) {b : CohomologyClass k X m} (hb : b.comp c hn = 0) :
    b = 0 :=
  IsEulerClass.eq_zero h hl hn (fun x ↦ by
    rw [← (classEquiv p l).apply_symm_apply x, hP ((classEquiv p l).symm x), classEquiv_zero]) b hb

/-- **Base change of Euler classes.** -/
theorem baseChange {p' : P' ⟶ X'} {g : X' ⟶ X} {g' : P' ⟶ P} (w : p' ≫ g = g' ≫ p)
    (hw : IsIso ((Microlocal.baseChange k w).app ((inverseImagePlus k p).obj (constantPlus k X)))) :
    HasEulerClass p' (pullClass g c) := by
  refine IsEulerClass.map h (inverseImagePlus k g) (pullConstantIso g)
    (asIso ((Microlocal.baseChange k w).app ((inverseImagePlus k p).obj (constantPlus k X))) ≪≫
      (directImagePlus k p').mapIso ((conjugateSquareIso k w).symm.app (constantPlus k X) ≪≫
        (inverseImagePlus k p').mapIso (pullConstantIso g))) ?_
  have e := map_unit_comp_baseChange k w (constantPlus k X)
  have e' := (directImageAdjunction k p').unit.naturality (pullConstantIso (k := k) g).hom
  dsimp at e e' ⊢
  rw [reassoc_of% e, e', ← Functor.map_comp]
  simp

end HasEulerClass

end StatementNotions.WebsterWilliamson
