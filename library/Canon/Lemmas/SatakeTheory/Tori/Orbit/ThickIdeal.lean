import Canon.Lemmas.CategoryTheory.Triangulated.AdjunctionDevissage
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Basic
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Objects that generate the unit as a tensor ideal

In a triangulated monoidal category a family of objects generates the unit if the unit lies in
every thick tensor ideal that contains the family.  This is kept by exact monoidal functors.  If
`I i ⊣ S i` are adjunctions with monoidal left adjoint and projection formula such that the
objects `S i 𝟙` generate the unit, then a triangulated property closed under direct summands that
holds at all `S i N` holds everywhere.

See more: Mathew, *The Galois group of a stable homotopy theory*, Section 3.3.

## Main definitions and results

* `SatakeTheory.IsThickIdeal`, `SatakeTheory.GeneratesUnit`;
* `SatakeTheory.GeneratesUnit.map`: images under exact monoidal functors;
* `SatakeTheory.GeneratesUnit.prop`: the values of the right adjoints generate;
* `SatakeTheory.generatesUnit_of_unitTriangle`: the closed point of a derived point;
* `SatakeTheory.generatesUnit_of_cover`: finitely many localisations that detect zero objects.
-/

universe v₁ v₂ u₁ u₂ w

open CategoryTheory Category Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ZeroObject
open LanglandsSpectral.RankOne (UnitTriangle)

noncomputable section

namespace SatakeTheory

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A thick tensor ideal: a triangulated property closed under direct summands and under tensor
products with any object. -/
structure IsThickIdeal (Q : ObjectProperty D) : Prop where
  isTriangulated : Q.IsTriangulated
  isStableUnderRetracts : Q.IsStableUnderRetracts
  tensor : ∀ (X : D) {Y : D}, Q Y → Q (X ⊗ Y)

variable {ι : Type w}

/-- A family of objects generates the unit if the unit lies in every thick tensor ideal that
contains the family. -/
def GeneratesUnit (A : ι → D) : Prop :=
  ∀ Q : ObjectProperty D, IsThickIdeal Q → (∀ i, Q (A i)) → Q (𝟙_ D)

/-- A family that contains a direct sum with the unit generates it. -/
theorem generatesUnit_of_retract {A : ι → D} (i : ι) (r : Retract (𝟙_ D) (A i)) :
    GeneratesUnit A := fun Q hQ h =>
  have := hQ.isStableUnderRetracts
  Q.prop_of_retract r (h i)

section Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (F : D ⥤ C) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated]

include F in
/-- The inverse image of a thick tensor ideal. -/
theorem IsThickIdeal.inverseImage {Q : ObjectProperty C} (hQ : IsThickIdeal Q) :
    IsThickIdeal (Q.inverseImage F) where
  isTriangulated :=
    have := hQ.isTriangulated
    have := hQ.isStableUnderRetracts
    inferInstance
  isStableUnderRetracts :=
    have := hQ.isStableUnderRetracts
    ⟨fun r h => Q.prop_of_retract (r.map F) h⟩
  tensor X Y h :=
    have := hQ.isStableUnderRetracts
    Q.prop_of_iso (Functor.Monoidal.μIso F X Y) (hQ.tensor (F.obj X) h)

/-- **Exact monoidal functors keep families that generate the unit.** -/
theorem GeneratesUnit.map {A : ι → D} (h : GeneratesUnit A) {B : ι → C}
    (e : ∀ i, F.obj (A i) ≅ B i) : GeneratesUnit B := fun Q hQ hB =>
  have := hQ.isStableUnderRetracts
  Q.prop_of_iso (Functor.Monoidal.εIso F).symm
    (h _ (hQ.inverseImage F) fun i => Q.prop_of_iso (e i).symm (hB i))

end Functor

section Adjunction

variable {C : ι → Type u₁} [∀ i, Category.{v₁} (C i)] [∀ i, MonoidalCategory (C i)]
  {I : ∀ i, D ⥤ C i} [∀ i, (I i).Monoidal] {S : ∀ i, C i ⥤ D} (adj : ∀ i, I i ⊣ S i)

omit [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- By the projection formula a value of the right adjoint is a direct summand of its tensor
product with the value at the unit. -/
theorem nonempty_retract_tensor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {I : D ⥤ C}
    [I.Monoidal] {S : C ⥤ D} (adj : I ⊣ S) (N : C)
    (h : IsIso (adj.projectionMap (S.obj N) (𝟙_ C))) :
    Nonempty (Retract (S.obj N) (S.obj N ⊗ S.obj (𝟙_ C))) :=
  let r : Retract (S.obj N) (S.obj (I.obj (S.obj N))) :=
    { i := adj.unit.app (S.obj N)
      r := S.map (adj.counit.app N)
      retract := adj.right_triangle_components N }
  ⟨r.trans (Retract.ofIso (S.mapIso (ρ_ _).symm ≪≫ (@asIso _ _ _ _ _ h).symm))⟩

include adj in
/-- A thick tensor ideal that contains the value of a right adjoint at the unit contains all its
values. -/
theorem IsThickIdeal.prop_obj {Q : ObjectProperty D} (hQ : IsThickIdeal Q) (i : ι)
    (hproj : ∀ M B, IsIso ((adj i).projectionMap M B)) (h : Q ((S i).obj (𝟙_ (C i)))) (N : C i) :
    Q ((S i).obj N) :=
  have := hQ.isStableUnderRetracts
  Q.prop_of_retract (nonempty_retract_tensor (adj i) N (hproj _ _)).some (hQ.tensor _ h)

variable [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorLeft X).IsTriangulated]

include adj in
/-- **The values of the right adjoints generate** when their values at the units generate the
unit. -/
theorem GeneratesUnit.prop (h : GeneratesUnit fun i => (S i).obj (𝟙_ (C i)))
    (hproj : ∀ i M B, IsIso ((adj i).projectionMap M B)) (Q : ObjectProperty D) [Q.IsTriangulated]
    [Q.IsStableUnderRetracts] (hQ : ∀ i N, Q ((S i).obj N)) (M : D) : Q M := by
  let P : ObjectProperty D := fun A => ∀ X, Q (X ⊗ A)
  have hP : IsThickIdeal P :=
    { isTriangulated :=
        { exists_zero := ⟨0, isZero_zero D, fun X =>
            Q.prop_of_isZero ((tensorLeft X).map_isZero (isZero_zero D))⟩
          isStableUnderShiftBy := fun n => ⟨fun A hA X => Q.prop_of_iso
            (((tensorLeft X).commShiftIso n).app A).symm (Q.le_shift n _ (hA X))⟩
          ext₂' := fun T hT h₁ h₃ => ObjectProperty.le_isoClosure _ _ fun X =>
            Q.ext_of_isTriangulatedClosed₂ _ ((tensorLeft X).map_distinguished T hT) (h₁ X)
              (h₃ X) }
      isStableUnderRetracts := ⟨fun r hA X => Q.prop_of_retract (r.map (tensorLeft X)) (hA X)⟩
      tensor := fun X {A} hA Y => Q.prop_of_iso (α_ Y X A) (hA (Y ⊗ X)) }
  refine Q.prop_of_iso (ρ_ M) (h P hP (fun i X => ?_) M)
  exact Q.prop_of_iso (@asIso _ _ _ _ _ (hproj i X (𝟙_ _))).symm (hQ i _)

end Adjunction

section UnitTriangle

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {I : D ⥤ C} [I.Monoidal]
  {S : C ⥤ D} {adj : I ⊣ S}

/-- **The closed point of a derived point generates the unit.** -/
theorem generatesUnit_of_unitTriangle (T : UnitTriangle adj)
    (hproj : ∀ M B, IsIso (adj.projectionMap M B)) :
    GeneratesUnit fun _ : Unit => S.obj (𝟙_ C) := fun Q hQ h => by
  have := hQ.isTriangulated
  have := hQ.isStableUnderRetracts
  have h₁ : Q (T.fibre⟦(1 : ℤ)⟧) := Q.prop_of_iso T.cofibreIso.symm
    (hQ.prop_obj (fun _ : Unit => adj) ⟨⟩ hproj (h ⟨⟩) T.degree)
  exact Q.ext_of_isTriangulatedClosed₂ _ T.mem ((Q.prop_shift_iff_of_isStableUnderShift T.fibre
    (1 : ℤ)).1 h₁) (h ⟨⟩)

end UnitTriangle

section Cover

variable [Finite ι] {C : ι → Type u₁} [∀ i, Category.{v₁} (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, Preadditive (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, HasShift (C i) ℤ]
  [∀ i, HasZeroObject (C i)] [∀ i (n : ℤ), (shiftFunctor (C i) n).Additive]
  [∀ i, Pretriangulated (C i)] {I : ∀ i, D ⥤ C i} [∀ i, (I i).Monoidal]
  [∀ i, (I i).CommShift ℤ] [∀ i, (I i).IsTriangulated] {S : ∀ i, C i ⥤ D}
  [∀ i, (S i).Full] [∀ i, (S i).Faithful] (adj : ∀ i, I i ⊣ S i)

include adj in
/-- **Finitely many localisations that detect zero objects generate the unit**, as restrictions to
the members of a finite affine cover. -/
theorem generatesUnit_of_cover (hproj : ∀ i M B, IsIso ((adj i).projectionMap M B))
    (hzero : ∀ X : D, (∀ i, IsZero ((I i).obj X)) → IsZero X) :
    GeneratesUnit fun i => (S i).obj (𝟙_ (C i)) := fun Q hQ h => by
  have := hQ.isTriangulated
  have := hQ.isStableUnderRetracts
  refine Triangulated.prop_of_jointly_zero_detecting adj (fun i j X hX => ?_) hzero Q
    (fun i Y => hQ.prop_obj adj i (hproj i) (h i) Y) _
  let e : (S i).obj ((I i).obj X) ≅ X ⊗ (S i).obj (𝟙_ (C i)) :=
    (S i).mapIso (ρ_ _).symm ≪≫ (@asIso _ _ _ _ _ (hproj i X (𝟙_ _))).symm
  exact (((tensorRight _).map_isZero hX).of_iso (Functor.Monoidal.μIso (I j) X _).symm).of_iso
    ((I j).mapIso e)

end Cover

end SatakeTheory

end
