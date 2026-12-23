import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.Tower

/-!
# Fibres over the colimit of a tower

The base change of a colimit of a sequence is the colimit of the base changes. For the chains
ending in a tower this presents each fibre, and each part over a simplex of vertices, as the colimit
of those of the stages.

## Main definitions

* `StableMappingClass.GroupCompletion.baseChangeCocone`: the base changes of a sequence over a base.
* `StableMappingClass.GroupCompletion.Tower.fibreCocone`: the parts of the stages over a map to the
  vertices.

## Main results

* `StableMappingClass.GroupCompletion.isColimitBaseChangeCocone`,
  `StableMappingClass.GroupCompletion.Tower.isColimitFibreCocone`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open SSet (baseChange.complex baseChange.map)
open CobordismProgram.Descent CobordismProgram.Bisimplicial

noncomputable section

namespace StableMappingClass.GroupCompletion

section BaseChange

variable {S : ℕ ⥤ SSet.{u}} (c : Cocone S) {B A : SSet.{u}} (p : c.pt ⟶ B)
  (π : ∀ i, S.obj i ⟶ B) (hπ : ∀ i, c.ι.app i ≫ p = π i) (a : A ⟶ B)

/-- The base changes of a sequence over a base. -/
def baseChangeSequence : ℕ ⥤ SSet.{u} where
  obj i := baseChange.complex a (π i)
  map {i j} u := baseChange.map a (S.map u) (by rw [← hπ i, ← hπ j, c.w_assoc])
  map_id i := by
    ext l z
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (S.map (𝟙 i)).app l z.1.1 = z.1.1
    rw [S.map_id]
    rfl
  map_comp u v := by
    ext l z
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (S.map (u ≫ v)).app l z.1.1 = (S.map v).app l ((S.map u).app l z.1.1)
    rw [S.map_comp]
    rfl

/-- The base changes of a sequence map to that of a cocone of it. -/
def baseChangeCocone : Cocone (baseChangeSequence c p π hπ a) where
  pt := baseChange.complex a p
  ι :=
    { app := fun i => baseChange.map a (c.ι.app i) (hπ i)
      naturality := fun i j u => by
        ext l z
        refine Subtype.ext (Prod.ext ?_ rfl)
        change (c.ι.app j).app l ((S.map u).app l z.1.1) = (c.ι.app i).app l z.1.1
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (c.w u) l) _ }

variable {c}

/-- A simplex of the base change of a colimit comes from a base change of the sequence. -/
theorem exists_baseChangeCocone_eq (hc : IsColimit c) {l : SimplexCategoryᵒᵖ}
    (z : (baseChange.complex a p : SSet.{u}).obj l) :
    ∃ i x, ((baseChangeCocone c p π hπ a).ι.app i).app l x = z := by
  obtain ⟨⟨x, t⟩, hx⟩ := z
  obtain ⟨i, y, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj l) hc) x
  have hy : (π i).app l y = a.app l t :=
    (congrArg (fun g : S.obj i ⟶ B => g.app l y) (hπ i)).symm.trans
      (show p.app l ((c.ι.app i).app l y) = a.app l t from hx)
  exact ⟨i, ⟨(y, t), hy⟩, rfl⟩

/-- Simplices of the base changes with the same image agree at a later stage. -/
theorem exists_baseChangeSequence_map_eq (hc : IsColimit c) {l : SimplexCategoryᵒᵖ} {i j : ℕ}
    (x : ((baseChangeSequence c p π hπ a).obj i).obj l)
        (y : ((baseChangeSequence c p π hπ a).obj j).obj l)
    (h : ((baseChangeCocone c p π hπ a).ι.app i).app l x =
      ((baseChangeCocone c p π hπ a).ι.app j).app l y) :
    ∃ (r : ℕ) (u : i ⟶ r) (v : j ⟶ r), ((baseChangeSequence c p π hπ a).map u).app l x =
      ((baseChangeSequence c p π hπ a).map v).app l y := by
  obtain ⟨r, u, v, huv⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves ((evaluation _ _).obj l) hc)).1
      (congrArg (fun w => w.1.1) h :)
  exact ⟨r, u, v, Subtype.ext (Prod.ext huv (congrArg (fun w => w.1.2) h))⟩

/-- **The base change of a colimit of a sequence is the colimit of the base changes.** -/
def isColimitBaseChangeCocone (hc : IsColimit c) : IsColimit (baseChangeCocone c p π hπ a) :=
  evaluationJointlyReflectsColimits _ fun l => Types.FilteredColimit.isColimitOf' _ _
    (fun z => (exists_baseChangeCocone_eq p π hπ a hc z).imp fun _ ⟨x, hx⟩ => ⟨x, hx.symm⟩)
    fun i x y h => by
      obtain ⟨r, u, v, huv⟩ := exists_baseChangeSequence_map_eq p π hπ a hc x y h
      obtain rfl : u = v := Subsingleton.elim _ _
      exact ⟨r, u, huv⟩

end BaseChange

namespace Tower

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (T : Tower Z) (hZ : HasExtensions Z)
  (n : SimplexCategoryᵒᵖ) {A : SSet.{u}} (a : A ⟶ Z.obj n)

/-- The chains in one degree, as a cocone of the stages. -/
abbrev degreeCocone : Cocone (T.sequence hZ ⋙ (evaluation _ _).obj n) :=
  ((evaluation _ SSet.{u}).obj n).mapCocone (colimit.cocone (T.sequence hZ))

/-- On a stage the projection to the base forgets the last vertex. -/
theorem degreeCocone_forget (i : ℕ) :
    (T.degreeCocone hZ n).ι.app i ≫ (T.forget hZ).app n = (T.stageForget i).app n :=
  NatTrans.congr_app (T.toTotal_forget hZ i) n

/-- The parts of the stages over a map to the chains of one degree. -/
abbrev fibreSequence : ℕ ⥤ SSet.{u} :=
  baseChangeSequence (T.degreeCocone hZ n) ((T.forget hZ).app n)
    (fun i => (T.stageForget i).app n) (T.degreeCocone_forget hZ n) a

/-- The parts of the stages over a map, under the part of the colimit. -/
abbrev fibreCocone : Cocone (T.fibreSequence hZ n a) :=
  baseChangeCocone (T.degreeCocone hZ n) ((T.forget hZ).app n)
    (fun i => (T.stageForget i).app n) (T.degreeCocone_forget hZ n) a

/-- **The part of the colimit over a map is the colimit of the parts of the stages.** -/
def isColimitFibreCocone : IsColimit (T.fibreCocone hZ n a) :=
  isColimitBaseChangeCocone _ _ _ _ (isColimitOfPreserves _ (colimit.isColimit _))

/-- Every simplex of a part of the colimit comes from a stage. -/
theorem exists_fibreCocone_eq {l : SimplexCategoryᵒᵖ}
    (z : (baseChange.complex a ((T.forget hZ).app n) : SSet.{u}).obj l) :
    ∃ i x, ((T.fibreCocone hZ n a).ι.app i).app l x = z :=
  exists_baseChangeCocone_eq (c := T.degreeCocone hZ n) _ _ _ _
    (isColimitOfPreserves _ (colimit.isColimit _)) z

/-- Simplices of the parts of the stages with the same image agree at a later stage. -/
theorem exists_fibreSequence_map_eq {l : SimplexCategoryᵒᵖ} {i j : ℕ}
    (x : ((T.fibreSequence hZ n a).obj i).obj l) (y : ((T.fibreSequence hZ n a).obj j).obj l)
    (h : ((T.fibreCocone hZ n a).ι.app i).app l x = ((T.fibreCocone hZ n a).ι.app j).app l y) :
    ∃ (r : ℕ) (u : i ⟶ r) (v : j ⟶ r), ((T.fibreSequence hZ n a).map u).app l x =
      ((T.fibreSequence hZ n a).map v).app l y :=
  exists_baseChangeSequence_map_eq (c := T.degreeCocone hZ n) _ _ _ _
    (isColimitOfPreserves _ (colimit.isColimit _)) x y h

/-- From one stage to the next the parts are joined by the link. -/
theorem fibreSequence_map_succ (i : ℕ) :
    (T.fibreSequence hZ n a).map (homOfLE (Nat.le_add_right i 1)) =
      baseChange.map a (π := (T.stageForget i).app n) (π' := (T.stageForget (i + 1)).app n)
        ((T.link hZ i).app n) (NatTrans.congr_app (link_stageForget hZ i) n) := by
  ext l z
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (Functor.ofSequence_map_homOfLE_succ (X := T.stage) (T.link hZ) i) n) l) z.1.1

end Tower

end StableMappingClass.GroupCompletion
