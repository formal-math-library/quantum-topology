import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerInduction
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme

/-!
# Powers of a smooth curve and the graphs of the tautological point

Let `X` be a connected separated smooth curve over an algebraically closed field.  Its powers and
the products `X × X^I` are integral, and on `X × X^I` the complement of the graphs of the
tautological point is not empty: on the slice through a rational point `p` of `X^I` it is the
complement of the coordinates of `p`.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.isIntegral_power`, `isIntegral_tensor_power`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace SatakeTheory.RankOne.AlgebraicGeometry.BeilinsonDrinfeld

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- The powers of a connected smooth curve are smooth and connected. -/
theorem smooth_and_connectedSpace_power :
    Smooth (power X I).hom ∧ ConnectedSpace (power X I).left := by
  have hX := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  refine power_induction (P := fun T : Over _ => Smooth T.hom ∧ ConnectedSpace T.left)
    (fun {a b} e h => ?_) ?_ (fun {T} h => ?_) I
  · have := h.1
    have := h.2
    let el : a.left ≅ b.left := (Over.forget _).mapIso e
    have hb : b.hom = el.inv ≫ a.hom := (Over.w e.inv).symm
    exact ⟨hb ▸ inferInstance, el.hom.homeomorph.surjective.connectedSpace
      el.hom.homeomorph.continuous⟩
  · exact ⟨inferInstanceAs (Smooth (𝟙 (Spec (CommRingCat.of k)))),
      inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of k)))⟩
  · have := h.1
    have := h.2
    exact ⟨inferInstanceAs (Smooth (pullback.fst X.hom T.hom ≫ X.hom)),
      connectedSpace_pullback_of_isAlgClosed X.hom T.hom⟩

/-- The powers of a connected smooth curve are integral. -/
theorem isIntegral_power : AlgebraicGeometry.IsIntegral (power X I).left := by
  obtain ⟨_, _⟩ := smooth_and_connectedSpace_power (X := X) (I := I)
  have := LocallyOfFiniteType.isLocallyNoetherian (power X I).hom
  exact Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk
    (Scheme.isDomain_stalk_of_smooth (power X I).hom)

end SatakeTheory.RankOne.AlgebraicGeometry.BeilinsonDrinfeld
