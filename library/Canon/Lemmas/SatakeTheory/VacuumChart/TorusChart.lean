import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.TorusReductive
import Canon.Lemmas.SatakeTheory.VacuumChart.SmoothFamily

/-!
# Smooth families of torsors of a split torus

Split tori are connected and reductive, so each of their torsors lies in a smooth family with onto
Kodaira–Spencer map.

## Main result

* `SatakeTheory.CoarseFunctor.exists_torusChart`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCover)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Every torsor of a split torus lies in a family over a smooth algebra with onto
Kodaira–Spencer map**, at the point where the coordinates vanish. -/
theorem exists_torusChart (C : TwoChartCover X.hom)
    (U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (m : ℕ) (c : CoordinateSystem k B (Fin m))
      (z : B →ₐ[k] k) (U : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve B)
      (h : TwoChartTorsor.Hom z U U₀),
      Algebra.Smooth k B ∧ RingHom.ker z = Ideal.span (Set.range c.coord) ∧ IsSubmersiveAt h :=
  have := HopfAlgebra.finiteType_addMonoidAlgebra k Λ
  have := HopfAlgebra.connectedSpace_addMonoidAlgebra k Λ
  exists_submersiveFamily (HopfAlgebra.isReductive_addMonoidAlgebra k Λ) U₀

end SatakeTheory.CoarseFunctor
