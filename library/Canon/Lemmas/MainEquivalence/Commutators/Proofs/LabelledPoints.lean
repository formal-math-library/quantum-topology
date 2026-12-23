import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.GysinOperators
import Canon.Lemmas.MainEquivalence.Deformations.PastedSquares
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.IdentifiedPullbacks
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.LabelIntegrals
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# A new point of a curve, and one of the others

Some labels are a new one and the others.  Sheaves for two labels have values at the new label and
at another one.  If these labels are equal, the local systems with points are those for the other
labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.newPair`: the new label and another one.
* `SatakeTheory.MainEquivalence.doubleLabel`: the map of labels that identifies them.
* `SatakeTheory.MainEquivalence.isPullback_doubleLabel`: local systems with two equal points.
* `SatakeTheory.MainEquivalence.atOnePoint`: the values of sheaves for one label.
* `SatakeTheory.MainEquivalence.exists_identifications`: inverse images along maps of labels.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack Limits
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section Labels

variable {m : ℕ} (i : Labels.{u} m)

/-- The point of a label twice, and then the others. -/
def doubleLabel : Labels.{u} (m + 1) → Labels.{u} m :=
  fun j => Fin.cases i (fun l => ⟨l⟩) j.down

/-- The new label and another one. -/
abbrev newPair (j : Labels.{u} 1) : Labels.{u} (m + 1) := ⟨![0, i.down.succ] j.down⟩

/-- The other labels. -/
abbrev laterLabel (j : Labels.{u} m) : Labels.{u} (m + 1) := ⟨j.down.succ⟩

theorem doubleLabel_comp_newPair :
    doubleLabel i ∘ newPair i = (fun _ : Labels.{u} 0 => i) ∘ fun _ => ⟨0⟩ := by
  funext ⟨j⟩
  match j with
  | 0 => rfl
  | 1 => rfl

theorem newPair_comp_one :
    newPair i ∘ (fun _ : Labels.{u} 0 => ⟨1⟩) = laterLabel ∘ fun _ => i :=
  rfl

end Labels

section Squares

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {ι κ κ' μ : Type u}

theorem spreadDiagonal_square {φ : ι → κ} {ψ : κ → μ} {φ' : ι → κ'} {ψ' : κ' → μ}
    (h : ψ ∘ φ = ψ' ∘ φ') : spreadDiagonal X W ψ ≫ spreadDiagonal X W φ =
      spreadDiagonal X W ψ' ≫ spreadDiagonal X W φ' := by
  rw [← spreadDiagonal_comp, ← spreadDiagonal_comp, h]

/-- The points of a local system with a tuple. -/
theorem restrictToTuple_spreadDiagonal_spreadProj (φ : ι → κ) :
    restrictToTuple X W κ ≫ spreadDiagonal X W φ ≫ spreadProj X W ι =
      withTuplesTuple X W κ ≫ tuplesDiagonal X φ := by
  have h (ι : Type u) : restrictToTuple X W ι ≫ spreadProj X W ι = withTuplesTuple X W ι :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (restrictToTuple_spreadProj X W ι))
  rw [← Category.assoc, restrictToTuple_spreadDiagonal, Category.assoc, h]
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_tupleChange X W φ).w)

/-- Tuples of points, for labels that are glued. -/
theorem isPullback_tuplesDiagonal_of_existsUnique (X : Over (Spec (CommRingCat.of k)))
    {φ : ι → κ} {ψ : ι → κ'} {φ' : κ → μ} {ψ' : κ' → μ} (w : φ' ∘ φ = ψ' ∘ ψ)
    (h : ∀ {Y : Type u} (x : κ → Y) (y : κ' → Y), x ∘ φ = y ∘ ψ →
      ∃! z : μ → Y, z ∘ φ' = x ∧ z ∘ ψ' = y) :
    IsPullback (Hom.points (tuplesDiagonal X φ')) (Hom.points (tuplesDiagonal X ψ'))
      (Hom.points (tuplesDiagonal X φ)) (Hom.points (tuplesDiagonal X ψ)) := by
  let P (α : Type u) := marks (Prestack.algebraPoints X) α
  let r {α β : Type u} (f : α → β) : P β ⟶ P α := { app _ := ↾fun x => x ∘ f }
  have sq : IsPullback (r φ') (r ψ') (r φ) (r ψ) := by
    refine IsPullback.of_forall_isPullback_app fun A => (Types.isPullback_iff _ _ _ _).2
      ⟨?_, fun x y hxy => ?_, fun x y hxy => ?_⟩
    · ext x
      exact congrArg (x ∘ ·) w
    · exact (h _ _ (congrArg (x ∘ ·) w)).unique ⟨rfl, rfl⟩ ⟨hxy.1.symm, hxy.2.symm⟩
    · exact (h x y hxy).exists
  let F : Prestack k ⥤ SSet.{u + 1} := ObjectProperty.ι _ ⋙ Over.forget _
  let e (α : Type u) : F.obj (tuplesDeRham X α) ≅ F.obj ((functorDeRham k).obj (P α)) :=
    F.mapIso (tuplesMarks X α)
  have he {α β : Type u} (f : α → β) : F.map ((functorDeRham k).map (r f)) ≫ (e α).inv =
      (e β).inv ≫ F.map (tuplesDiagonal X f) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (tuplesDiagonal_tuplesMarks X f).symm).trans
      (F.map_comp _ _))
  exact (isPullback_functorDeRham sq).of_iso (e _).symm (e _).symm (e _).symm (e _).symm
    (he _) (he _) (he _) (he _)

variable (X W) {m : ℕ} (i : Labels.{u} m)

/-- **The local systems with two equal points.** -/
theorem isPullback_doubleLabel : IsPullback
    (Hom.points (withTuplesTuple X W _ ≫ tuplesDiagonal X fun _ : Labels.{u} 0 => i))
    (Hom.points (tupleChange X W (doubleLabel i)))
    (Hom.points (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0)))
    (Hom.points (withTuplesTuple X W _ ≫ tuplesDiagonal X (newPair i))) := by
  refine (isPullback_tupleChange X W (doubleLabel i)).flip.paste_horiz
    (isPullback_tuplesDiagonal_of_existsUnique X (doubleLabel_comp_newPair i).symm fun x y h => ?_)
  have h₀ : x ⟨0⟩ = y ⟨0⟩ := congrFun h ⟨0⟩
  have h₁ : x ⟨0⟩ = y (laterLabel i) := congrFun h ⟨1⟩
  refine ⟨y ∘ laterLabel, ⟨?_, ?_⟩, fun z hz => ?_⟩
  · funext ⟨j⟩
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h₁.symm
  · funext ⟨j⟩
    refine Fin.cases ?_ (fun l => rfl) j
    exact h₁.symm.trans h₀
  · exact congrArg (· ∘ laterLabel) hz.2

variable (m)

/-- The first of the points, as a point of the curve. -/
abbrev firstPoint : localSystemsWithTuples X W (Labels.{u} (m + 1)) ⟶
    tuplesDeRham X (Labels.{u} 0) :=
  withTuplesTuple X W _ ≫ tuplesDiagonal X fun _ => ⟨0⟩

end Squares

section Identifications

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Sheaves for one label, on local systems with a point. -/
abbrev atOnePoint : sheafColours (spreadPrestack X W (Labels.{u} 0)) ⥤
    sheafColours (localSystemsWithTuples X W PUnit) :=
  colourPullback (restrictToTuple X W PUnit ≫ spreadDiagonal X W fun _ => PUnit.unit)

/-- The values at a point of a tuple, in two ways. -/
theorem areIdentified_atOnePoint {ι : Type u} (i : ι) : AreIdentified
    (atLabel i ⋙ colourPullback (restrictToTuple X W ι))
    (atOnePoint X W ⋙ colourPullback (tupleChange X W fun _ => i)) := by
  refine (areIdentified_colourPullback rfl).trans (areIdentified_colourPullback ?_).symm
  rw [← Category.assoc, ← restrictToTuple_spreadDiagonal, Category.assoc, ← spreadDiagonal_comp]
  rfl

theorem tupleChange_atOnePoint {ι : Type u} (i : ι)
    (B : sheafColours (spreadPrestack X W (Labels.{u} 0))) :
    (colourPullback (tupleChange X W fun _ => i)).obj ((atOnePoint X W).obj B) =
      (colourPullback (restrictToTuple X W ι)).obj ((atLabel i).obj B) :=
  ((areIdentified_atOnePoint X W i).obj_eq B).symm

variable {m : ℕ} (i : Labels.{u} m)

/-- The new label is the first one of the pair. -/
theorem areIdentified_newPair : AreIdentified
    (atLabel (X := X) (W := W) (⟨0⟩ : Labels.{u} 1) ⋙ atPair i) (atLabel ⟨0⟩) :=
  areIdentified_colourPullback (spreadDiagonal_comp X W _ _).symm

/-- Values at the new point, if it is another one. -/
theorem areIdentified_atFirstPoint : AreIdentified
    ((atLabel (X := X) (W := W) (⟨0⟩ : Labels.{u} (m + 1)) ⋙
      colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))) ⋙
        colourPullback (tupleChange X W (doubleLabel i)))
    (atLabel i ⋙ colourPullback (restrictToTuple X W (Labels.{u} m))) := by
  refine (AreIdentified.assoc _ _ _).trans ((areIdentified_colourPullback₃ ?_).trans
    (areIdentified_colourPullback rfl).symm)
  rw [← Category.assoc, ← restrictToTuple_spreadDiagonal, Category.assoc, ← spreadDiagonal_comp]
  rfl

/-- Crystals at the new point. -/
theorem areIdentified_firstPoint : AreIdentified
    (atPoint X ⟨0⟩ ⋙ colourPullback (spreadProj X W (Labels.{u} 1)) ⋙ atPair i ⋙
      colourPullback (restrictToTuple X W (Labels.{u} (m + 1))))
    (colourPullback (firstPoint X W m)) := by
  refine ((areIdentified_colourPullback₃ rfl).comp_left _).trans (areIdentified_colourPullback ?_)
  rw [restrictToTuple_spreadDiagonal_spreadProj, Category.assoc, ← tuplesDiagonal_comp]
  rfl

/-- Sheaves from the point. -/
theorem areIdentified_constantColour : AreIdentified
    (constantColour _ ⋙ colourPullback (spreadProj X W (Labels.{u} 0)) ⋙ atLabel i ⋙
      colourPullback (restrictToTuple X W (Labels.{u} m)))
    (constantColour _ ⋙ colourPullback (forgetTuple X W (Labels.{u} m))) :=
  ((areIdentified_colourPullback₃ rfl).comp_left _).trans
    ((areIdentified_colourPullback (toPoint_ext _ _)).trans
      (areIdentified_colourPullback (toPoint_ext _ (toPoint _))).symm)

/-- **Inverse images along maps of labels.** -/
theorem exists_identifications :
    ∃ (e : atLabel (X := X) (W := W) (⟨1⟩ : Labels.{u} 1) ⋙ atPair i ≅ atLabel i ⋙ afterLabel X W m)
      (a : (atPair (X := X) (W := W) i ⋙ colourPullback (restrictToTuple X W _)) ⋙
        colourPullback (tupleChange X W (doubleLabel i)) ≅
          atDiagonal X W ⋙ atLabel i ⋙ colourPullback (restrictToTuple X W _))
      (r : colourPullback (laterLabels X W m) ⋙
        colourPullback (tupleChange X W (doubleLabel i)) ≅ 𝟭 _)
      (p : atPoint X ⟨1⟩ ⋙ colourPullback (spreadProj X W (Labels.{u} 1)) ≅
        colourPullback (spreadProj X W (Labels.{u} 0)) ⋙ atLabel (⟨1⟩ : Labels.{u} 1)),
      NatTrans.IsMonoidal a.hom ∧ NatTrans.IsMonoidal r.hom ∧
        (∀ M, ∃ h, e.hom.app M = eqToHom h) ∧ (∀ M, ∃ h, a.hom.app M = eqToHom h) ∧
          (∀ M, ∃ h, r.hom.app M = eqToHom h) ∧ ∀ M, ∃ h, p.hom.app M = eqToHom h := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square
    (spreadDiagonal_square (X := X) (W := W) (newPair_comp_one i))
  obtain ⟨a₁, _, ha₁⟩ := exists_colourPullback_square
    (spreadDiagonal_square (X := X) (W := W) (doubleLabel_comp_newPair i))
  obtain ⟨a₂, _, ha₂⟩ := exists_colourPullback_square
    (restrictToTuple_spreadDiagonal X W (doubleLabel i)).symm
  have hr₀ : tupleChange X W (doubleLabel i) ≫ laterLabels X W m = 𝟙 _ :=
    (tupleChange_comp X W _ _).symm.trans (tupleChange_id X W)
  obtain ⟨r, _, hr⟩ := exists_colourPullback_id hr₀
  have hp₀ : spreadProj X W (Labels.{u} 1) ≫ tuplesDiagonal X (fun _ : Labels.{u} 0 => ⟨1⟩) =
      spreadDiagonal X W (fun _ => ⟨1⟩) ≫ spreadProj X W _ :=
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (InfinityCat.mappingFibration.pushBase
      (isDiscreteLeftFibration_tuplesDiagonal X _) (incidenceRestrict X _)
        (targetRestrict X W _))))).symm
  obtain ⟨p, _, hp⟩ := exists_colourPullback_square hp₀
  refine ⟨e, (pastedSquare a₁.symm a₂.symm).symm, r, p, ?_, inferInstance,
    fun M => ⟨_, he M⟩, fun M => ?_, fun M => ⟨_, hr M⟩, fun M => ⟨_, hp M⟩⟩
  · have : NatTrans.IsMonoidal a₁.symm.hom := inferInstanceAs (NatTrans.IsMonoidal a₁.inv)
    have : NatTrans.IsMonoidal a₂.symm.hom := inferInstanceAs (NatTrans.IsMonoidal a₂.inv)
    exact inferInstanceAs (NatTrans.IsMonoidal (pastedSquare a₁.symm a₂.symm).inv)
  · obtain ⟨_, h⟩ := exists_pastedSquare_hom_app (e := a₁.symm) (e' := a₂.symm)
      (fun M => ⟨_, inv_app_eq_eqToHom a₁ (ha₁ M)⟩) (fun M => ⟨_, inv_app_eq_eqToHom a₂ (ha₂ M)⟩) M
    exact ⟨_, inv_app_eq_eqToHom _ h⟩

end Identifications

end SatakeTheory.MainEquivalence
