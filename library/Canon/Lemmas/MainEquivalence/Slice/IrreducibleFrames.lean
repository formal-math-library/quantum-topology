import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.MainEquivalence.Separated.CosetReduction
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary
import Canon.Lemmas.MainEquivalence.Separated.SpecialReduction
import Canon.MainEquivalence.IrreducibleLocalSystem
import Canon.MainEquivalence.SliceDatum

/-!
# Irreducible local systems at a rational point

At a rational point of its torsor a connection on a curve is an element of the Lie algebra over the
field of functions. If a gauge transformation carries it into a proper parabolic subgroup, the local
system is reducible.

## Main results

* `MainEquivalence.injective_of_gauge`: irreducible local systems at a rational point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open AlgebraicSet HopfAlgebra PositiveGradedBialgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (IsFunctionField)
open SatakeTheory.CoarseFunctor.Krichever (restriction₁)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection RationalPoint)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {F : Type u} [Field F] [Algebra k F]
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : IsFunctionField ψ) {d : Derivation k F F}

include hψ

/-- **An irreducible local system at a rational point**: no gauge transformation carries its
connection into a proper parabolic subgroup. -/
theorem injective_of_gauge (hE : E.IsDual)
    {σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hσ : σ.IsIrreducible) {W : Restriction C σ.toBunPoint} {K : FamilyConnection E W.family}
    (hK : IsConnectionOf K σ.connection) {f : σ.toBunPoint.algebra →ₐ[k] k}
    {T : TwoChartTorsor H C.toTwoChartCurve k} {K' : FamilyConnection E T}
    {h : TwoChartTorsor.Hom f W.family T} (hh : h.IsHorizontal K K') (p : T.RationalPoint ψ)
    {c : Points k H (DualNumber F)} (hc : IsConnectionAt T.P.isAlgebraCoaction K'.conn d p.eval c)
    {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : IsParabolic π)
    {g : Points k H F} (hg : ∀ a, π a = 0 → pointHom (gauge d c g) a = 0) :
    Function.Injective π := by
  obtain ⟨P, c', q₀, q₁, hr, hc'⟩ := exists_isConnectionOf_mk hE (R := .of k k) K'
  let τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨.of k k, P⟩, c'⟩
  let W' : Restriction C τ.toBunPoint := ⟨T, q₀, q₁, hr⟩
  obtain ⟨m, -⟩ := exists_hom_of_isHorizontal (W' := W') hK hc' hE (f := CommAlgCat.ofHom f)
    (φ := h) hh
  have hA : IsField τ.toBunPoint.algebra := Field.toIsField k
  let x : T.P₁.A →ₐ[k] F := (p.act g).eval.comp T.ι₁.toAlgHom
  let χ : k ⊗[k] C.toTwoChartCurve.A₁ →ₐ[k] F := ψ.comp (C.toTwoChartCurve.res₁ k)
  have hx : ∀ s, x (algebraMap _ T.P₁.A s) = χ s := fun s =>
    (congrArg _ (T.ι₁.map_algebraMap s)).trans ((p.act g).eval_algebraMap _)
  have hχ : Function.Injective χ := hψ.injective.comp (C.toTwoChartCurve.res₁_injective k)
  have hx' : IsConnectionAt T.P₁.isAlgebraCoaction K'.conn₁ d x (gauge d c g) :=
    (hc.act K'.isConnection.isEquivariant g).comp_right T.ι₁.isEquivariant fun t =>
      ((K'.isRestriction₁ t).trans (by rw [map_one, one_mul])).symm
  have hD : E.D₁ ≠ 0 := by
    obtain ⟨φ, -, hφ⟩ := hE.exists₁
    exact fun h => one_ne_zero (hφ.symm.trans (DFunLike.congr_fun h _))
  have hdiv : ∀ z, ∃ t, χ t ≠ 0 ∧ ∃ s, χ t * z = χ s := fun z => by
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div₁ z
    by_cases h : χ b = 0
    · exact ⟨1, by simp, 0, by simp [show ψ (C.toTwoChartCurve.res₁ k b) = 0 from h]⟩
    · exact ⟨b, h, a, mul_div_cancel₀ _ h⟩
  let i := (Algebra.ofId F (AlgebraicClosure F)).restrictScalars k
  have := C.isOpenPair_ι.right
  obtain ⟨Q, c'', w, hw⟩ := exists_reduction_of_coset (A := τ) hA (r := restriction₁ (model W'))
    hD K'.isConnection₁ hc'.hasDerivation₁ hπ.1
    (I := RingHom.ker (reductionOfPoint π x hx).toAlgHom) (Ω := AlgebraicClosure F)
    (fun a ha => reductionOfPoint_derivation_eq_zero hπ.1 K'.isConnection₁ hx hx' hg ha)
    (x := i.comp x) (fun a b h => hχ (i.toRingHom.injective
      ((congrArg i (hx a)).symm.trans (h.trans (congrArg i (hx b))))))
    (forall_act_eq_zero_iff (ψ := χ) hx hdiv hπ.1 i)
  exact hσ τ hA m H' _ _ π hπ Q c'' w hw

end MainEquivalence

end
