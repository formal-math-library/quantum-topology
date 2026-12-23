import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointUnit
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointDegrees
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Colimits
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# The degrees of products of crystals over a point

Over the spectrum of a field all crystals are coproducts of translates of the unit.  So the degrees
of the cohomology of a product are the sums of those of the factors.

## Main results

* `SatakeTheory.MainEquivalence.exists_isColimit_unitShifts_base`: the coproducts.
* `SatakeTheory.MainEquivalence.pointDegrees_tensor`: the products.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial DerivedGeometry LanglandsSpectral
  InfinityCat InfinityCat.Operators SatakeTheory.OneLabel
open DerivedGeometry.Prestack (point toPoint underlyingPullback isStableCategory_qcoh
  isCocomplete_qcoh preservesSmallColimits_underlyingPullback_field structureSheaf)
open SSet (hoObj)
open scoped Pointwise

namespace SatakeTheory.MainEquivalence

/-- A coproduct is zero exactly when all its members are. -/
theorem isZero_pt_iff_of_cofan {C J : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {N : J → C} {c : Cofan N} (hc : IsColimit c) : IsZero c.pt ↔ ∀ j, IsZero (N j) := by
  classical
  refine ⟨fun h j => ?_, fun h => hc.isZero_pt (Functor.isZero _ fun j => h j.as)⟩
  let r : c.pt ⟶ N j :=
    Cofan.IsColimit.desc hc fun j' => if h : j' = j then eqToHom (by rw [h]) else 0
  have hr : c.inj j ≫ r = 𝟙 (N j) := (Cofan.IsColimit.fac hc _ j).trans (by simp)
  rw [IsZero.iff_id_eq_zero, ← hr, h.eq_of_src r 0, comp_zero]

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals over a point** are coproducts of translates of the unit. -/
theorem exists_isColimit_unitShifts_base
    (M : StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham)) :
    ∃ (U : StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham)) (J : Type u)
      (n : J → ℤ) (i : ∀ j, U⟦n j⟧ ⟶ M), Nonempty ((toSheafColours _).obj U ≅ 𝟙_ _) ∧
        Nonempty (IsColimit (Cofan.mk M i)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨O, hO, hs, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (point k))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (point k))) := hs
  let f := toPoint (ClassicalPrestack.base k).deRham
  let P := StableHomotopy.map (isStableCategory_qcoh (point k)) (isStableCategory_qcoh
    (ClassicalPrestack.base k).deRham) (underlyingPullback f)
  have : P.IsEquivalence := StableHomotopy.isEquivalence_map
    (LanglandsSpectral.RK1.isEquivalence_underlyingPullback_toPoint_base k)
  obtain ⟨J, n, i, ⟨hi⟩⟩ := exists_isColimit_shifts
    (C := StableHomotopy (isStableCategory_qcoh (point k))) hρ hc hgen hsh (P.objPreimage M)
  have hS := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh (point k))
    (hD := isStableCategory_qcoh (ClassicalPrestack.base k).deRham)
    (preservesSmallColimits_underlyingPullback_field f)
  let : P.CommShift ℤ := hS.choose
  let a (j) : (P.obj O)⟦n j⟧ ≅ P.obj (O⟦n j⟧) := ((P.commShiftIso (n j)).app O).symm
  obtain ⟨h⟩ := nonempty_isColimit_cofan_of_iso a (isColimitCofanMkObjOfIsColimit P _ i hi)
  obtain ⟨b⟩ := nonempty_objColour_iso_unit (C := sheafTensor (ClassicalPrestack.base k).deRham)
    ((Prestack.isUnitVertex_structureSheaf _).isUnitObject (sheafTensor _).isSymmetricMonoidal)
  have hf : (underlyingPullback f).app _ (structureSheaf (point k)) =
      structureSheaf (ClassicalPrestack.base k).deRham :=
    Subtype.ext (Prestack.pullback_structureSheaf f)
  have hP : P.obj O = hoObj (structureSheaf (ClassicalPrestack.base k).deRham) :=
    (congrArg P.obj hO).trans (congrArg hoObj hf)
  exact ⟨P.obj O, J, n, fun j => ((a j).hom ≫ P.map (i j)) ≫ (P.objObjPreimageIso M).hom,
    ⟨(toSheafColours _).mapIso (eqToIso hP) ≪≫ b⟩,
    ⟨h.ofIsoColimit (Cofan.ext (P.objObjPreimageIso M) fun _ => rfl)⟩⟩

attribute [local instance] smooth_base pointShifts

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The degrees of the image of a coproduct of translates. -/
theorem degrees_map_of_isColimit {X : Prestack k} {U M : StableHomotopy (isStableCategory_qcoh X)}
    {J : Type u} {n : J → ℤ} {i : ∀ j, U⟦n j⟧ ⟶ M} (hi : IsColimit (Cofan.mk M i))
    {T : (Prestack.QCoh X : SSet.{u + 1}) ⟶ Prestack.QCoh (ClassicalPrestack.base k).deRham}
    (hT : SSet.PreservesSmallColimits.{u} T) :
    degrees pointModule ((StableHomotopy.map _ (isStableCategory_qcoh _) T).obj M) =
      {m | ∃ j, n j + m ∈ degrees pointModule
        ((StableHomotopy.map (isStableCategory_qcoh X) (isStableCategory_qcoh _) T).obj U)} := by
  let F := StableHomotopy.map (isStableCategory_qcoh X)
    (isStableCategory_qcoh (ClassicalPrestack.base k).deRham) T
  have hS := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh X)
    (hD := isStableCategory_qcoh (ClassicalPrestack.base k).deRham) hT
  let : F.CommShift ℤ := hS.choose
  have : PreservesColimitsOfShape (Discrete J) F :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _) hT J
  have : PreservesColimitsOfShape (Discrete J) (pointModule (k := k)) :=
    CoarseFunctor.Joint.preservesCoproducts_chartModule (X := ClassicalPrestack.base k)
      (CommAlgCat.of k k) J
  ext m
  let G := F ⋙ shiftFunctor (StableHomotopy _) m ⋙ pointModule
  have h := isZero_pt_iff_of_cofan (isColimitCofanMkObjOfIsColimit G _ i hi)
  refine (not_congr h).trans (not_forall.trans (exists_congr fun j => not_congr
    (Iso.isZero_iff ((pointModule (k := k)).mapIso ?_))))
  exact (shiftFunctor (StableHomotopy _) m).mapIso ((F.commShiftIso (n j)).app U) ≪≫
    ((shiftFunctorAdd (StableHomotopy _) (n j) m).app _).symm

/-- **The degrees of a product** are the sums of those of the factors. -/
theorem pointDegrees_tensor (A B : sheafColours (ClassicalPrestack.base k).deRham) :
    pointDegrees (A ⊗ B) = pointDegrees A + pointDegrees B := by
  let T := toSheafColours (ClassicalPrestack.base k).deRham
  have : T.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨U, J, n, i, ⟨u⟩, ⟨hi⟩⟩ := exists_isColimit_unitShifts_base (T.objPreimage A)
  have key (C : sheafColours (ClassicalPrestack.base k).deRham) :
      pointDegrees (A ⊗ C) = {m | ∃ j, n j + m ∈ pointDegrees C} := by
    obtain ⟨Φ, hΦ, ⟨θ⟩⟩ := exists_tensorRight_iso C
    let F := StableHomotopy.map (isStableCategory_qcoh (ClassicalPrestack.base k).deRham)
      (isStableCategory_qcoh (ClassicalPrestack.base k).deRham) Φ
    have e₁ := pointDegrees_congr
      (whiskerRightIso (T.objObjPreimageIso A).symm C ≪≫ θ.app (T.objPreimage A))
    have e₂ := pointDegrees_congr ((θ.app U).symm ≪≫ whiskerRightIso u C ≪≫ λ_ C)
    rw [e₁, ← e₂]
    exact (pointDegrees_obj (F.obj (T.objPreimage A))).trans
      ((degrees_map_of_isColimit hi hΦ).trans (by rw [← pointDegrees_obj]; rfl))
  have h₁ : pointDegrees (𝟙_ (sheafColours (ClassicalPrestack.base k).deRham)) = {0} :=
    (pointDegrees_congr u.symm).trans ((pointDegrees_obj U).trans (degrees_pointModule u))
  have h₂ := key (𝟙_ _)
  rw [pointDegrees_congr (ρ_ A), h₁] at h₂
  rw [key, h₂]
  ext m
  refine ⟨fun ⟨j, hj⟩ => ⟨-n j, ⟨j, by simp⟩, n j + m, hj, by simp⟩, ?_⟩
  rintro ⟨a, ⟨j, hj⟩, b, hb, rfl⟩
  refine ⟨j, ?_⟩
  rw [Set.mem_singleton_iff] at hj
  simpa [← add_assoc, hj] using hb

end SatakeTheory.MainEquivalence

end
