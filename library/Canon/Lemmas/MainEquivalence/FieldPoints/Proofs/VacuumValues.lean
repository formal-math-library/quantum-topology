import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LeviImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.NoetherianGenerators

/-!
# Values of a left adjoint

Let a functor `c` from a stable infinity-category to the sheaves on a perfect Artin stack preserve
colimits, with a left adjoint `e` on homotopy categories.  The *values* of `e` at a sheaf `E` are
the maps from the image of the structure sheaf to the image of `E`, in all degrees.  They are
homological in `E` and preserve coproducts, also after direct images.

## Main definitions

* `CategoryTheory.Functor.FullyFaithful.shiftHomNatIso`: the values of a fully faithful functor.
* `SatakeTheory.MainEquivalence.vacuumValues`: the values.

## Main results

* `SatakeTheory.MainEquivalence.isHomological_vacuumValues`
* `SatakeTheory.MainEquivalence.isHomological_directImage_comp`
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Triangulated Limits Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

/-- The maps between images of a fully faithful functor, in each degree. -/
def CategoryTheory.Functor.FullyFaithful.shiftHomNatIso {T D : Type*} [Category.{v} T]
    [Category.{v} D] [Preadditive T] [Preadditive D] [HasShift T ℤ] [HasShift D ℤ] {e : T ⥤ D}
    (h : e.FullyFaithful) [e.Additive] [e.CommShift ℤ] (O : T) (n : ℤ) :
    e ⋙ shiftFunctor D n ⋙ preadditiveCoyoneda.obj (op (e.obj O)) ≅
      shiftFunctor T n ⋙ preadditiveCoyoneda.obj (op O) :=
  Functor.isoWhiskerRight (e.commShiftIso n).symm (preadditiveCoyoneda.obj (op (e.obj O))) ≪≫
    Functor.isoWhiskerLeft (shiftFunctor T n)
      (NatIso.ofComponents (fun N => (AddEquiv.mk' h.homEquiv fun _ _ => e.map_add).toAddCommGrpIso)
        fun f => by
          ext g
          exact e.map_comp g _ : preadditiveCoyoneda.obj (op O) ≅
            e ⋙ preadditiveCoyoneda.obj (op (e.obj O))).symm

namespace SatakeTheory.MainEquivalence

/-- Maps out of a compact object preserve coproducts. -/
theorem preservesCoproducts_preadditiveCoyoneda {C : Type*} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{w} C] [UnivLE.{max w v, v}] {X : C} (hX : factorsFiniteSums.{w} C X)
    (J : Type w) :
    Limits.PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op X)) := by
  have (Y : J → C) :=
    CoarseFunctor.Vanishing.preservesColimit_preadditiveCoyonedaObj (Y := Y) (hX Y)
  have : Limits.PreservesColimitsOfShape (Discrete J) (preadditiveCoyonedaObj X) :=
    preservesColimitsOfShape_of_discrete _
  exact inferInstanceAs
    (Limits.PreservesColimitsOfShape _ (preadditiveCoyonedaObj X ⋙ forget₂ _ _))

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Values**: the maps from the image of the structure sheaf, in degree `i`. -/
abbrev vacuumValues {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C) (i : ℤ) :
    StableHomotopy (isStableCategory_qcoh Y) ⥤ AddCommGrpCat :=
  e ⋙ shiftFunctor C i ⋙ preadditiveCoyoneda.obj (op (e.obj (hoObj (structureSheaf Y))))

/-- **The values of a left adjoint** are homological and preserve coproducts. -/
theorem isHomological_vacuumValues (hY : IsPerfectArtinStack Y) {D : SSet.{u + 1}}
    {hD : IsStableCategory D} (hD' : SSet.IsCocomplete.{u} D) {c : D ⟶ QCoh Y}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy hD}
    (adj : e ⊣ StableHomotopy.map hD (isStableCategory_qcoh Y) c) (i : ℤ) :
    (vacuumValues e i).IsHomological ∧
      ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) (vacuumValues e i) := by
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD) hD'
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh Y)
    hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD)
    (hD := isStableCategory_qcoh Y) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD)
    (hD := isStableCategory_qcoh Y) hD' hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := isHomological_shift (preadditiveCoyoneda.obj (op (e.obj (hoObj (structureSheaf Y))))) i
  refine ⟨inferInstance, fun J => ?_⟩
  have : Limits.PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  have := preservesCoproducts_preadditiveCoyoneda
    (factorsFiniteSums_obj adj (factorsFiniteSums_structureSheaf hY)) J
  infer_instance

/-- Homological functors that preserve coproducts, after direct images along a map of perfect Artin
stacks. -/
theorem isHomological_directImage_comp (hY : IsPerfectArtinStack Y) {Z : Prestack k}
    (hZ : IsPerfectArtinStack Z) {f : Y ⟶ Z} {R : _} (a : inverseImage f ⊣ R) {A : Type*}
    [Category* A] [Abelian A] {F : StableHomotopy (isStableCategory_qcoh Z) ⥤ A}
    (hF : F.IsHomological ∧ ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) F) :
    (R ⋙ F).IsHomological ∧
      ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) (R ⋙ F) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field f)
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have := a.isTriangulated_rightAdjoint
  obtain ⟨_, hF⟩ := hF
  refine ⟨inferInstance, fun J => ?_⟩
  have := preservesCoproducts_of_underlyingPullback hY hZ f a J
  have := hF J
  infer_instance

end SatakeTheory.MainEquivalence

end
