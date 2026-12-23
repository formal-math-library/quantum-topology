import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorEquiv
import Canon.Lemmas.MainEquivalence.Truncation.LocalisedChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates

/-!
# The zero section of a contracting chart

The base of a contracting chart is the quotient by the ideal of the zero section. Coordinates of the
base and the variables are coordinates of the chart.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.ContractingChart.zeroSection`
* `DerivedGeometry.ClassicalPrestack.ContractingChart.ker_zeroSection`
* `DerivedGeometry.ClassicalPrestack.ContractingChart.nonempty_coordinateSystem`
-/

noncomputable section

universe u

open CategoryTheory SatakeTheory.CoarseFunctor

namespace DerivedGeometry.ClassicalPrestack.ContractingChart

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth

variable {k : Type u} [Field k] {X : ClassicalPrestack k} (c : X.ContractingChart)

/-- The map from a contracting chart to its base, on functions. -/
def zeroSection : X.p.obj c.point →ₐ[k] c.base :=
  ((MvPolynomial.aeval (R := c.base) fun _ => (0 : c.base)).restrictScalars k).comp
    c.coordinates.toAlgHom

theorem zeroSection_apply (a : X.p.obj c.point) :
    c.zeroSection a = MvPolynomial.constantCoeff (c.coordinates a) :=
  MvPolynomial.aeval_zero' _

theorem surjective_zeroSection : Function.Surjective c.zeroSection := fun b =>
  ⟨c.coordinates.symm (MvPolynomial.C b), by simp [zeroSection_apply]⟩

/-- The functions that vanish on the zero section. -/
theorem ker_zeroSection : RingHom.ker c.zeroSection = c.zeroIdeal :=
  Ideal.ext fun a => (Iff.of_eq (congrArg (· = 0) (c.zeroSection_apply a))).trans
    (c.mem_zeroIdeal_iff a).symm

/-- A map that vanishes on the zero section factors through the base. -/
theorem exists_comp_zeroSection {B : Type*} [CommRing B] [Algebra k B]
    (f : X.p.obj c.point →ₐ[k] B) (hf : c.zeroIdeal ≤ RingHom.ker f) :
    ∃ g : c.base →ₐ[k] B, g.comp c.zeroSection = f :=
  ⟨_, AlgHom.liftOfSurjective_comp _ c.surjective_zeroSection f (c.ker_zeroSection.le.trans hf)⟩

/-- Coordinates of the base and the variables are coordinates of a contracting chart. -/
theorem nonempty_coordinateSystem {d : ℕ} (x : CoordinateSystem k c.base (Fin d)) :
    Nonempty (CoordinateSystem k (X.p.obj c.point) (Fin (d + c.n))) := by
  have : Algebra.Smooth c.base (MvPolynomial (Fin c.n) c.base) := ⟨inferInstance, inferInstance⟩
  let y : CoordinateSystem c.base (MvPolynomial (Fin c.n) c.base) (Fin c.n) :=
    ⟨MvPolynomial.X, KaehlerDifferential.mvPolynomialBasis c.base (Fin c.n),
      KaehlerDifferential.mvPolynomialBasis_apply c.base (Fin c.n)⟩
  exact ((Spencer.compCoordinates x y).reindex finSumFinEquiv).nonempty_of_algEquiv
    c.coordinates.symm

end DerivedGeometry.ClassicalPrestack.ContractingChart

end
