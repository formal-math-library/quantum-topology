import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.MainEquivalence.GenusOne.ChartGenus
import Canon.Lemmas.MainEquivalence.GenusZero.HorizontalSections
import Canon.Lemmas.MainEquivalence.LocalSystems.SpreadingOut
import Canon.Lemmas.MainEquivalence.Separated.HorizontalLines

/-!
# Irreducible local systems in genus zero

## Main result

* `SatakeTheory.MainEquivalence.subsingleton_pointDerivation_of_isIrreducible`: a semisimple group
  with an irreducible local system on a curve of genus zero is finite.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CurveField HopfAlgebra MainEquivalence TensorProduct
open ClassicalLanglands ClassicalLanglands.Picard

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- **In genus zero a semisimple group with an irreducible local system is finite.** -/
theorem subsingleton_pointDerivation_of_isIrreducible (hG : IsReductive k H)
    [LieAlgebra.IsKilling k (PointDerivation k H)] (hX : curveGenus X = 0)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) (hA' : A.IsIrreducible) :
    Subsingleton (PointDerivation k H) := by
  by_contra hcon
  have := not_subsingleton_iff_nontrivial.1 hcon
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  have : FiniteDimensional k (PointDerivation k H) := (adjointComodule k H).isFinite
  let K := A.toBunPoint.algebra
  let i := RingEquiv.ofBijective (algebraMap k K) hA
  let _ := (i.symm.toMulEquiv.isField (Field.toIsField k)).toField
  have : IsAlgClosed K := IsAlgClosed.of_ringEquiv k _ i
  obtain ⟨C, E, hE⟩ := exists_cover_isDual X
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have := C.toTwoChartCurve.isDomain (K := K)
  have := C.toTwoChartCurve.isDomain (K := k)
  have : IsDomain C.toTwoChartCurve.A :=
    (Algebra.TensorProduct.lid k C.toTwoChartCurve.A).symm.toMulEquiv.isDomain
  let ψ := IsScalarTower.toAlgHom K (K ⊗[k] C.toTwoChartCurve.A)
    (FractionRing (K ⊗[k] C.toTwoChartCurve.A))
  have hψ : TwoChartCurve.IsFunctionField ψ := ⟨IsFractionRing.injective _ _, fun z ↦ by
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (K ⊗[k] C.toTwoChartCurve.A) z
    exact ⟨a, b, h.symm⟩⟩
  have hg : genus K (FractionRing (K ⊗[k] C.toTwoChartCurve.A)) = 0 :=
    (hψ.genus_eq (FractionRing C.toTwoChartCurve.A)).trans
      ((genus_eq_curveGenus C (FractionRing C.toTwoChartCurve.A)).trans hX)
  obtain ⟨N, hN⟩ := exists_isConnectionOf E
    (SatakeTheory.CoarseFunctor.Presentation.restriction C A.toBunPoint) A.connection
  let e : Module.Basis (Fin (Module.finrank k (PointDerivation k H))) k (adjointComodule k H) :=
    Module.finBasis k (PointDerivation k H)
  obtain ⟨φ₀, -, hy₀⟩ := hE.exists₀
  obtain ⟨φ₁, -, hy₁⟩ := hE.exists₁
  obtain ⟨s, hs0, hs, h, -⟩ := N.exists_horizontal_of_genus_eq_zero hψ
    (hG.det_coeff_adjointComodule e) hy₀ hy₁ hg Module.finrank_pos
  refine hs0 (eq_zero_of_horizontal_line hG hA hA' hy₀ hN hs (a := 0) fun i ↦ ?_)
  exact (congrFun (congrArg Subtype.val h) i).trans (zero_smul _ _).symm

end SatakeTheory.MainEquivalence
