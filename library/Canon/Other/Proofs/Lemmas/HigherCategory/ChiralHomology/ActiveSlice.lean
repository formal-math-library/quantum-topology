import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SubDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceRetraction

/-!
# The active discs over a tuple

In the slice over a tuple of framed members the families of discs with a map forgetting no disc
form a right anodyne part of all families of discs: forgetting the discs without a target is a
deformation onto it.

## Main definitions

* `Canon.DiscsAndFamilies.tupleVertex`
* `Canon.DiscsAndFamilies.discSlice`
* `Canon.DiscsAndFamilies.activeSlice`

## Main results

* `Canon.DiscsAndFamilies.rightAnodyne_activeSlice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.DiscsAndFamilies

open coherentNerve

variable {n : ℕ}

/-- The families of discs among discs and families. -/
def IsDiscs (B : DiscsAndFamilies n) : Prop := B.obj.isLeft

/-- A tuple as a vertex. -/
noncomputable def tupleVertex (T : FamilyTuple n) : (nerve n).obj (op ⦋0⦌) :=
  (ofFamilies n).ofNerve.app _ (ComposableArrows.mk₀ T)

/-- The points kept by a map of pointed sets, by position. -/
noncomputable def keptPoints {B : DiscsAndFamilies n} {Z : SegalGamma}
    (φ : index B.obj ⟶ Z) :
    Fin (Finset.univ.filter fun i : Fin (index B.obj).card ↦ φ.toFun i ≠ none).card →
      Fin (index B.obj).card :=
  (Finset.univ.filter fun i : Fin (index B.obj).card ↦ φ.toFun i ≠ none).orderEmbOfFin rfl

theorem keptPoints_injective {B : DiscsAndFamilies n} {Z : SegalGamma}
    (φ : index B.obj ⟶ Z) : Function.Injective (keptPoints φ) :=
  (Finset.orderEmbOfFin _ rfl).injective

theorem keptPoints_ne_none {B : DiscsAndFamilies n} {Z : SegalGamma}
    (φ : index B.obj ⟶ Z) (a) : φ.toFun (keptPoints φ a) ≠ none :=
  (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl a)).2

theorem exists_keptPoints {B : DiscsAndFamilies n} {Z : SegalGamma}
    {φ : index B.obj ⟶ Z} {i : Fin (index B.obj).card} (h : φ.toFun i ≠ none) :
    ∃ a, keptPoints φ a = i := by
  have h' : i ∈ Set.range (keptPoints φ) := by
    rw [keptPoints, Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩
  exact h'

open scoped Classical in
/-- The retract on the points kept by a map of pointed sets; all of the object if none is
forgotten. -/
noncomputable def keptRetract {B : DiscsAndFamilies n} {Z : SegalGamma}
    (φ : index B.obj ⟶ Z) : Retract B :=
  if ∀ i, φ.toFun i ≠ none then Retract.refl B else part B (keptPoints_injective φ)

theorem keptRetract_proj_eq_none {B : DiscsAndFamilies n} {Z : SegalGamma}
    {φ : index B.obj ⟶ Z} {j : Fin (index B.obj).card} (h : φ.toFun j = none) :
    (indexMap (keptRetract φ).proj).toFun j = none := by
  have key : ∀ (D : Retract B), D = part B (keptPoints_injective φ) →
      (indexMap D.proj).toFun j = none := by
    rintro _ rfl
    exact indexMap_part_proj_eq_none _ fun a ha ↦ keptPoints_ne_none φ a (ha ▸ h)
  exact key _ (if_neg fun hall ↦ hall j h)

/-- A map which forgets the points forgotten by `φ` does not change under their idempotent. -/
theorem idem_keptRetract_comp {A B : DiscsAndFamilies n} {Z : SegalGamma}
    {L : SimplexCategoryᵒᵖ} (φ : index A.obj ⟶ Z) (h : (A ⟶[SSet.{0}] B).obj L)
    (hh : ∀ i, φ.toFun i = none → (indexMap h).toFun i = none) :
    compAt ((keptRetract φ).idem L) h = h := by
  by_cases hall : ∀ i, φ.toFun i ≠ none
  · rw [show keptRetract φ = Retract.refl A from if_pos hall, Retract.idem_refl]
    exact coherentTriangle.eId_comp_apply _
  · rw [show keptRetract φ = part A (keptPoints_injective φ) from if_neg hall]
    refine idem_part_comp _ h fun i hi ↦ hh i ?_
    by_contra hne
    obtain ⟨a, ha⟩ := exists_keptPoints hne
    exact hi a ha

/-- Forgetting the discs and members without a target retracts the slice over a vertex. -/
noncomputable def activeRetraction (v : (nerve n).obj (op ⦋0⦌)) :
    SliceRetraction (toGamma n) v where
  Fixed φ := ∀ i, φ.toFun i ≠ none
  retract φ := keptRetract φ
  retract_eq_refl h := if_pos h
  fixed_retract {B} φ := by
    by_cases hall : ∀ i, φ.toFun i ≠ none
    · have key : ∀ D : Retract B, D = Retract.refl B →
          ∀ i, ((toGamma n).map D.incl ≫ φ).toFun i ≠ none := by
        rintro _ rfl
        intro i
        have h : (toGamma n).map (Retract.refl B).incl ≫ φ = φ :=
          (congrArg (· ≫ φ) ((toGamma n).map_id B (op ⦋0⦌))).trans (Category.id_comp φ)
        exact (congrArg (fun g ↦ g.toFun i) h).trans_ne (hall i)
      exact key _ (if_pos hall)
    · have key : ∀ D : Retract B, D = part B (keptPoints_injective φ) →
          ∀ i, ((toGamma n).map D.incl ≫ φ).toFun i ≠ none := by
        rintro _ rfl
        exact indexMap_part_incl_ne_none _ φ (keptPoints_ne_none φ)
      exact key _ (if_neg hall)
  fixed_point i := Option.some_ne_none i
  absorb {A B L} f φ := by
    refine idem_keptRetract_comp _ _ fun i hi ↦ ?_
    have e : indexMap (compAt f (constAt (keptRetract φ).proj L)) =
        indexMap f ≫ indexMap (keptRetract φ).proj :=
      ((toGamma n).map_comp _ _).trans
        (congrArg (indexMap f ≫ ·) ((toGamma n).map_restrict _ _))
    change ((indexMap f).toFun i).bind φ.toFun = none at hi
    rw [e]
    show ((indexMap f).toFun i).bind (indexMap (keptRetract φ).proj).toFun = none
    rcases hf : (indexMap f).toFun i with - | j
    · rfl
    · rw [hf] at hi
      exact keptRetract_proj_eq_none hi

/-- The families of discs in the slice over a tuple. -/
noncomputable abbrev discSlice (T : FamilyTuple n) : (SSet.overVertex (tupleVertex T)).Subcomplex :=
  SliceRetraction.objSlice IsDiscs (tupleVertex T)

/-- The families of discs with a map forgetting no disc in the slice over a tuple. -/
noncomputable abbrev activeSlice (T : FamilyTuple n) :
    (SSet.overVertex (tupleVertex T)).Subcomplex :=
  (activeRetraction (tupleVertex T)).fixedSlice IsDiscs

theorem activeSlice_le (T : FamilyTuple n) : activeSlice T ≤ discSlice T :=
  SliceRetraction.fixedSlice_le _

/-- The active discs over a tuple are right anodyne in all discs over it. -/
theorem rightAnodyne_activeSlice (T : FamilyTuple n) :
    SSet.rightAnodyne (SSet.Subcomplex.homOfLE (activeSlice_le T)) :=
  (activeRetraction (tupleVertex T)).rightAnodyne_fixedSlice fun {B} φ hB ↦ by
    show IsDiscs (keptRetract φ).obj
    unfold keptRetract
    split_ifs
    · exact hB
    · rcases B with X | T'
      · rfl
      · exact hB

end Canon.DiscsAndFamilies
