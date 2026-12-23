import Canon.Lemmas.MainEquivalence.Push.TypeDegree
import Canon.Lemmas.MainEquivalence.Zeros.DivisorSums
import Canon.Lemmas.MainEquivalence.Zeros.TupleDegree

/-!
# The classes of the lines of divisors

The line of a sum of divisors is the product of their lines, and the line of a section with `n`
zeros on a curve has degree `n`. Both are in terms of classes of lines.

## Main results

* `MainEquivalence.SectionOfLine.mk_characterLine_mul`: sums of divisors.
* `MainEquivalence.SectionOfLine.HasZeros.isDegreeClass`: the degree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands SatakeTheory.Tori
open AlgebraicGeometry.Autoduality (IsDegreeClass)
open AlgebraicGeometry.Scheme (LineClass)
open scoped MonObj

namespace MainEquivalence.SectionOfLine

/-- **The line of a sum of divisors**: its class is the product of their classes. -/
theorem mk_characterLine_mul {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    {L L₁ L₂ : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {s₁ : SectionOfLine L₁}
    {s₂ : SectionOfLine L₂} {I J : Y.left.IdealSheafData} (hr : HasRegularEquations (I * J))
    (h : (I * J).comap L.proj.left = (lineZero k).comap s.toFun.left)
    (h₁ : I.comap L₁.proj.left = (lineZero k).comap s₁.toFun.left)
    (h₂ : J.comap L₂.proj.left = (lineZero k).comap s₂.toFun.left) :
    LineClass.mk _ L.isInvertible_characterLine =
      LineClass.mk _ L₁.isInvertible_characterLine *
        LineClass.mk _ L₂.isInvertible_characterLine := by
  let p : lineUnits k ⊗ lineUnits k ⟶ lineUnits k := MonObj.mul
  obtain ⟨e, hp, -, he⟩ := SectionOfLine.exists_equivariant p (s := s)
    (act_productFun s₁ s₂) hr (comap_productFun h₁ h₂) h
  have h₃ : fst (lineUnits k) (lineUnits k) * snd (lineUnits k) (lineUnits k) = p := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  refine (lineClassAlong_eq_of_equivariant _ e hp he).symm.trans ((lineClassAlong_mul h₃ _).trans
    (congrArg₂ _ ?_ ?_))
  · exact lineClassAlong_eq_of_equivariant _ _ rfl (L₁.act_prodFst L₂)
  · exact lineClassAlong_eq_of_equivariant _ _ (L₁.isPullback_prodFst L₂).w.symm
      (L₁.act_prodSnd L₂)


variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The line of a section with `n` zeros has degree `n`. -/
theorem HasZeros.isDegreeClass {n : ℕ}
    {y : Fin n → ((algSpec (.of k)).obj (op (.of k k)) ⟶ X)}
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {s : SectionOfLine L} (hs : s.HasZeros y) :
    IsDegreeClass (LineClass.mk _ L.isInvertible_characterLine) n := by
  have h := hasFibreDegree_of_hasLineDegree (hasLineDegree_divisorLine (y ∘ Equiv.ulift.{u}))
  have hs' : s.HasZeros (y ∘ Equiv.ulift.{u}) :=
    (congrArg (Scheme.IdealSheafData.comap · _) (graphsIdeal_comp_equiv _ y)).trans hs
  obtain ⟨m, -, -⟩ := hs'.existsUnique_mapOver (hasZeros_divisorSection _)
  rw [Fintype.card_ulift, Fintype.card_fin] at h
  exact ⟨_, _, ((mk_characterLine_of_mapOver m).trans
    (LineClass.pullback_id _)).symm, h⟩

end MainEquivalence.SectionOfLine

end
