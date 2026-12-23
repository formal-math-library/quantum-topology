/-
Glued states with witnesses are states of bounded order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.States
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Proofs.ClassEquivalence

/-!
# The bounded order of glued states

The orders at one of a pushforward of the pairing along the seam are regular.  If it differs from
a constant times the state of a gauge fixing by an exact term, the difference at one is closed, so
the derivation of the fields of its orders is regular too: the value at one is a state of bounded
order.

## Main results

* `QuantisationTheory.BVBFV.GluedState.mem_boundedOrderStates_of_witness`
-/

open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
  {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

/-- **The value at one of a witness is a state of bounded order** once its orders are regular. -/
theorem mem_boundedOrderStates_of_witness (h : IsBFOrSplitChernSimons V S Z) {g g' : GaugeFixing P}
    {c : ResidualBases g} (hg' : ResidualSpace.ofBases (transportedBases c g') ∈ S P)
    {Ψ₀ ξ : List (c.gaugeData.variables ι).Point → StateRing} {z : StateRing}
    {w : LaurentSeries ℂ} (hz : HasOrderBound 0 z) (hzw : Union.SumsTo z w)
    (hξ : ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (hξs : IsWordSymmetric c.gaugeData ξ) (hξd : HasDegree (-1) ξ)
    (he : masterOperator (V P) { c.gaugeData with eta := g'.propagator } P.boundaryOrientation ξ =
      HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
        (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
        (z • feynmanState (V P) (transportedBases c g').gaugeData P.orientation
          P.boundaryOrientation))
    {a : ℤ} (hΨw : HasWeightBound variableWeight a Ψ₀)
    {f₀ f : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ} (hf₀ : IsValueAtOne Ψ₀ f₀)
    (hf : IsValueAtOne (feynmanState (V P) (transportedBases c g').gaugeData P.orientation
      P.boundaryOrientation) f)
    (hfb : f ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg P.boundaryOrientation)
    (hreg : ∀ (r : List ((Bool × ι × c.gaugeData.Res) × ℝ)) (k : ℕ) (cs : Fin k → WordKind ι)
      (e : ℤ), IsLogSum P.boundaryOrientation cs (orderCoefficient f₀ r cs e)) :
    f₀ ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg P.boundaryOrientation := by
  have hn := ne_zero_of_isBFOrSplitChernSimons h
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  let L := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ
  set U : ResidualSpace P := ResidualSpace.ofBases (transportedBases c g')
  obtain ⟨x, -, -, -, hy, hzero⟩ :=
    exists_formalPrimitive_valueAtOne h hg' hz hzw hξ hξs hξd he hΨw hf₀ hf
  have hwf : w • f ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg
      P.boundaryOrientation := Submodule.smul_mem _ w hfb
  -- the orders of the exact term at one, and of their derivation
  have hord : ∀ (r : List ((Bool × ι × c.gaugeData.Res) × ℝ)) (k : ℕ) (cs : Fin k → WordKind ι)
      (e : ℤ), IsLogSum P.boundaryOrientation cs
        (orderCoefficient (HSub.hSub (α := L) (β := L) (w • f) f₀) r cs e) := fun r k cs e => by
    have hsub := (isLogSum_of_isConfigurationSum ((hwf.1.2.2 r k cs).2 e)).add
      ((hreg r k cs e).const_mul (-1))
    refine (congrArg (IsLogSum P.boundaryOrientation cs)
      (funext fun q => funext fun β => ?_)).mp hsub
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact HahnSeries.coeff_sub.symm
  obtain ⟨b, hb⟩ := hy.1.2
  have hlow : HasLowerOrders (G := U.gaugeData)
      (HSub.hSub (α := L) (β := L) (w • f) f₀) := fun ws =>
    ⟨(b - ((ws.map fun o => o.elim 1 fun i => i.2.length).sum : ℕ)) / 2, fun l hl e he' =>
      hb l e <| by
        have h1 := listWeight_eq_of_wordShape (G := U.gaugeData) l
        rw [hl] at h1
        exact lt_of_eq_of_lt (congrArg (2 * e + ·) h1) (by omega)⟩
  have hyb : HSub.hSub (α := L) (β := L) (w • f) f₀ ∈
      boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg P.boundaryOrientation :=
    RegularPrimitive.mem_boundedOrderStates_of_regular P.isClopen_aPart hy fun r k cs e => ⟨hord r k cs e,
      isLogSum_orderCoefficient_fieldDerivation (G := U.gaugeData) hn rfl
        U.smooth_propagator P.isClopen_aPart h3
        (hasBoundedWords_of_isBFOrSplitChernSimons h P U.gaugeData) hy.1.1 hlow hzero
        hord r cs e⟩
  exact Eq.subst (motive := fun v => v ∈ boundedOrderStates ι c.gaugeData.Res P.aPart
      c.gaugeData.deg P.boundaryOrientation)
    (funext fun l => sub_sub_cancel ((w • f) l) (f₀ l)) (Submodule.sub_mem _ hwf hyb)

end QuantisationTheory.BVBFV.GluedState

end
