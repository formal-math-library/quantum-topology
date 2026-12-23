import Canon.Lemmas.MainEquivalence.MovingDivisors.PartClasses
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedFunctions
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ZerosMap

/-!
# The part where a section has no zeros, after changes of the base

Let the zeros of a section of a line be the graphs of points of the curve after a change of the
base. Then the part where the section has no zeros is the complement of these graphs.

## Main results

* `MainEquivalence.SectionOfLine.exists_iso_familyPullback`: this part after a change of the base.
* `MainEquivalence.SectionOfLine.HasZeros.isOffPoints`: it is the complement of the graphs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence.SectionOfLine

section Change

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {S A : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {f : S ⟶ A}
  {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}

/-- **The part where a section has no zeros**, after a change of the base. -/
theorem exists_iso_familyPullback (m : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ)
    (hm : m.hom ≫ s.toFun = s'.toFun) : ∃ e : s'.part ≅ familyPullback s.partToBase f,
      e.hom ≫ s.partMap f = lift s'.partToCurve s'.partToBase := by
  have := s.mono_partMap f
  have := s'.mono_lift_part
  have hw : Limits.pullback.fst _ _ ≫ L.proj = lift s'.partToCurve s'.partToBase := by
    ext1 <;> simp
  obtain ⟨a, ha⟩ := exists_partMap_eq m hm (l := Limits.pullback.fst s'.toFun η) (u := 1)
    (Limits.pullback.condition.trans ((congrArg (· ≫ η) (toUnit_unique _ _)).trans
      (one_comp_lineUnitsInclusion _).symm))
  let l := m.isPullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _) (s.partMap f)
    ((Category.assoc _ _ _).trans (s.partMap_whiskerLeft f).symm)
  have hl : l ≫ s'.toFun = toUnit _ ≫ η := by
    rw [← hm, m.isPullback.lift_fst_assoc, Category.assoc, Limits.pullback.condition]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) (toUnit_unique _ _))
  let c : familyPullback s.partToBase f ⟶ s'.part := Limits.pullback.lift l (toUnit _) hl
  have hc : c ≫ lift s'.partToCurve s'.partToBase = s.partMap f := by
    rw [← hw, Limits.pullback.lift_fst_assoc]
    exact m.isPullback.lift_snd _ _ _
  refine ⟨⟨a, c, ?_, ?_⟩, ha.trans hw⟩
  · rw [← cancel_mono (lift s'.partToCurve s'.partToBase), Category.assoc, hc, ha, hw,
      Category.id_comp]
  · rw [← cancel_mono (s.partMap f), Category.assoc, ha, hw, hc, Category.id_comp]

end Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {S R : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {I : Type u} [Fintype I] {f : S ⟶ R}
  {x : I → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (h : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros x)

include h

/-- The part where a section has no zeros is the complement of the graphs of its zeros. -/
theorem HasZeros.isComplement : IsComplement s.partToBase s.partToCurve f x := by
  obtain ⟨e, he⟩ := h.exists_iso_part
  obtain ⟨e', he'⟩ := exists_iso_familyPullback (.ofPullback ℓ _) rfl
    (s' := s.pullback (X ◁ (algSpec (.of k)).map f.op))
  exact ⟨e.hom ≫ e'.hom, inferInstance, (Category.assoc _ _ _).trans
    ((congrArg (e.hom ≫ ·) he').trans he)⟩

/-- **The part where a section has no zeros is the complement of the graphs** of its zeros, also
after all changes of the base. -/
theorem HasZeros.isOffPoints : IsOffPoints s.partToBase s.partToCurve f x := fun _ g =>
  have e : algHomEquivSpec g.hom = (algSpec (.of k)).map g.op := Over.OverMorphism.ext rfl
  (h.comp ((congrArg (· ≫ (algSpec (.of k)).map f.op) e).trans
    ((algSpec (.of k)).map_comp g.op f.op).symm)).isComplement

end MainEquivalence.SectionOfLine

end
