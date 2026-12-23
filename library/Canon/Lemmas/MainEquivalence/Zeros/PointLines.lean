import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetTranslate
import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.LineFunctor
import Canon.Lemmas.MainEquivalence.Zeros.DivisorMap
import Canon.Lemmas.MainEquivalence.Zeros.LineOfZeros

/-!
# The lines of single points

A point of a curve is a divisor with one point, and the line of this divisor is inverse to the ideal
of the point. So the lines of single points form an Abel–Jacobi map.

## Main definitions

* `MainEquivalence.singleTuple`: the tuples with one entry.

## Main results

* `MainEquivalence.graphsIdeal_point`, `graphsIdeal_option`: the ideals of the divisor with one
  point, and with one point more.
* `MainEquivalence.hasPointValues_divisorMap`: the lines of single points form an Abel–Jacobi map.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- A point of a scheme as a tuple with one entry. -/
def singleTuple : (schemePrestack X).toBasedCategory ⥤ᵇ (pointsStack X PUnit).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (F := (Scheme.schemePoints (CommRingCat.of k)).obj X)
    (F' := (algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X PUnit) { app _ := ↾fun x _ => x }

/-- The ideal of a divisor with one point. -/
theorem graphsIdeal_point {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ X) :
    graphsIdeal (fun _ : PUnit.{u + 1} => x) = (lift x (𝟙 S)).left.ker :=
  Fintype.prod_unique _

/-- The ideal of a divisor with one point more. -/
theorem graphsIdeal_option {S : Over (Spec (CommRingCat.of k))} {κ : Type u} [Fintype κ]
    (x : Option κ → (S ⟶ X)) : graphsIdeal x =
      graphsIdeal (fun _ : PUnit.{u + 1} => x none) * graphsIdeal fun i => x (some i) := by
  rw [graphsIdeal_point]
  exact Fintype.prod_option _

/-- **The lines of single points** form an Abel–Jacobi map. -/
theorem hasPointValues_divisorMap [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] :
    HasPointValues (((singleTuple X).comp (divisorMap X PUnit)).comp (bunLineMap X)) := by
  intro p
  let x : (algSpec (CommRingCat.of k)).obj (op p.1) ⟶ X := p.2
  have hi := Autoduality.lift_left_snd x
  have := DetCohomology.isClosedImmersion_section hi
  have hI : (Scheme.Modules.idealModule (lift x (𝟙 _)).left).IsInvertible :=
    DetCohomology.isInvertible_idealModule_section hi
  have hx : (lift x (𝟙 _)).left.ker.comap (divisorLine fun _ : PUnit.{u + 1} => x).proj.left =
      (lineZero k).comap (divisorSection fun _ : PUnit.{u + 1} => x).toFun.left :=
    graphsIdeal_point X x ▸ hasZeros_divisorSection fun _ : PUnit => x
  obtain ⟨e⟩ := SectionOfLine.nonempty_tensorObj_idealModule_iso hI hx
  refine ⟨Scheme.Modules.tensorMapIso (Iso.refl _) (eqToIso ?_) ≪≫ e⟩
  exact congrArg (fun z : (algSpec (CommRingCat.of k)).obj (op p.1) ⟶ X =>
    Scheme.Modules.idealModule (lift z (𝟙 ((algSpec (CommRingCat.of k)).obj (op p.1)))).left)
    (Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj X) p.1 p.2)

end MainEquivalence

end
