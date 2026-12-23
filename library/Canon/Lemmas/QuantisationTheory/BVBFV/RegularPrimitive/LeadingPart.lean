/-
The leading part of the operator of the master equation on functionals of bounded order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.LaplacianCommutes
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.MasterImage
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualCoboundary

/-!
# The leading part of `ħ² Δ + Ω`

With at least three fields at each vertex the collapses raise the order by three or more, so up to
three orders above that of a functional its image is `ħ² Δ` plus a multiple of `ħ` times the
derivation of the fields.  Images are additive and raise the degree by one.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.leadingPart`: `ħ² Δ` and the derivation.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.isFormalImage_sub`: images of differences.
* `QuantisationTheory.BVBFV.RegularPrimitive.hasOrderAtLeast_master_sub`: the estimate.
* `QuantisationTheory.BVBFV.RegularPrimitive.hasDegree_master`: the degree.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

/-- **Images of differences.** -/
theorem isFormalImage_sub {X : GradedSpace.{0}}
    {T : (List X.Point → StateRing) → List X.Point → StateRing} (hT : HasCombinations T)
    {F G F' G' : List X.Point → LaurentSeries ℂ} (hF : IsFormalImage T F F')
    (hG : IsFormalImage T G G') : IsFormalImage T (F - G) (F' - G') := by
  intro l e
  have key : ∀ x : ℤ × ℕ, (PowerSeries.coeff x.2 (T (orderPart (F - G) x.1) l)).coeff e =
      (PowerSeries.coeff x.2 (T (orderPart F x.1) l)).coeff e -
        (PowerSeries.coeff x.2 (T (orderPart G x.1) l)).coeff e := fun x => by
    obtain ⟨q, hq⟩ := hT x.2 l
    simp only [hq _ _ le_rfl, coeff_coeff_listKernelValue_orderPart, Pi.sub_apply,
      HahnSeries.coeff_sub, mul_sub]
    clear hq
    induction q with
    | nil => simp
    | cons c q ih => simp only [List.map_cons, List.sum_cons] at *; linear_combination ih
  refine ⟨((hF l e).1.union (hG l e).1).subset fun x hx => ?_, ?_⟩
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hx (by rw [key, hc.1, hc.2, sub_zero])
  · rw [Pi.sub_apply, HahnSeries.coeff_sub, (hF l e).2, (hG l e).2,
      ← finsum_sub_distrib (hF l e).1 (hG l e).1]
    exact finsum_congr fun x => (key x).symm

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n} {V : Interaction n P.M ι}
  (W : ResidualSpace P)
  {F F' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}

/-- The part of the operator of lowest order. -/
def leadingPart (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) :
    List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ :=
  (HahnSeries.single 2 1 : LaurentSeries ℂ) • NormalisedMaster.laplacian W F +
    (HahnSeries.single 1 ((-1) ^ (n + 1) * Complex.I) : LaurentSeries ℂ) • fieldDerivation F

/-- **Up to three orders the image is the leading part.** -/
theorem hasOrderAtLeast_master_sub (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t) {c : ℤ}
    (hF : F ∈ formalFunctionals (compositeSpace n P.N ι W.Res P.aPart W.deg) (LaurentSeries ℂ))
    (hc : HasOrderAtLeast listWeight c F) (h : IsFormalImage (W.master V) F F') :
    HasOrderAtLeast listWeight (c + 3) (F' - leadingPart W F) := by
  intro l e he
  rw [Pi.sub_apply, HahnSeries.coeff_sub, (h l e).2]
  set a : ℂ := (-1) ^ (n + 1) * Complex.I
  have hval : ∀ x : ℤ × ℕ, (PowerSeries.coeff x.2 (W.master V (orderPart F x.1) l)).coeff e =
      (if x = (e - 2, 0) then (NormalisedMaster.laplacian W F l).coeff x.1 else 0) +
        if x = (e - 1, 0) then
          a * (fieldDerivation (aPart := P.aPart) (deg := W.deg) F l).coeff x.1 else 0 := by
    rintro ⟨p, j⟩
    have hpert : (PowerSeries.coeff j (perturbativeBoundaryOperator V W.gaugeData
        P.boundaryOrientation (orderPart F p) l)).coeff e = 0 := by
      by_contra hne
      obtain ⟨hj, -, m, hm, hle⟩ := exists_order_of_coeff_perturbative_ne_zero (G := W.gaugeData)
        V P.boundaryOrientation hn h3 hF hne
      exact hm (hc m p (by omega))
    rw [ResidualSpace.master, masterOperator, Pi.add_apply, map_add (PowerSeries.coeff j),
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, NormalisedMaster.residualLaplacian_orderPart,
      boundaryOperator, Pi.add_apply, map_add (PowerSeries.coeff j), AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hpert, add_zero, boundaryDeRhamOperator, boundaryDeRhamAux_orderPart,
      constantCoefficient_mul, coeff_coeff_constantCoefficient]
    simp only [NormalisedMaster.orderHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      constantCoefficient_mul, coeff_coeff_constantCoefficient, one_mul, Prod.mk.injEq, a,
      fieldDerivation]
    refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl) <;> omega
  rw [finsum_eq_sum_of_support_subset _ (s := {(e - 2, 0), (e - 1, 0)}) (fun x hx => ?_),
    Finset.sum_pair (by simp)]
  · rw [hval, hval]
    simp [leadingPart, HahnSeries.coeff_single_mul, a]
  · by_contra hx'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hx'
    refine hx ((hval x).trans ?_)
    rw [if_neg hx'.1, if_neg hx'.2, add_zero]

/-- **The image has degree one more.** -/
theorem hasDegree_master (hn : n ≠ 0) {m : ℤ}
    (hF : F ∈ formalFunctionals (compositeSpace n P.N ι W.Res P.aPart W.deg) (LaurentSeries ℂ))
    (hm : HasDegree m F) (h : IsFormalImage (W.master V) F F') : HasDegree (m + 1) F' := by
  refine hasDegree_of_isFormalImage h fun p l hl => PowerSeries.ext fun j => ?_
  rw [map_zero, ResidualSpace.master, masterOperator, Pi.add_apply, map_add]
  have hA : IsClopen W.gaugeData.aPart := P.isClopen_aPart
  have h1 := hasDegree_derivation (boundaryMap (ι := ι) W.gaugeData hA)
    (hasDegree_orderPart hm p) l fun hc => hl (hc.trans (sub_neg_eq_add m 1))
  have h2 := hasDegree_collapseField (isOddKernel_operatorKernel V W.gaugeData hn
    P.boundaryOrientation j (ResidualStates.orderPart_mem hF p)) (hasDegree_orderPart hm p) l hl
  have h0 : residualLaplacian W.gaugeData (orderPart F p) l = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    refine mul_eq_zero_of_right _ (hasDegree_orderPart hm p _ fun hc => hl ?_)
    have := degree_pair W (i, r)
    rw [listDegree_cons, listDegree_cons] at hc
    simp only [residualPoint] at hc this
    linear_combination hc - this
  rw [h0, mul_zero, map_zero, zero_add]
  refine (agreeUpTo_boundaryOperator W.gaugeData hA V hn P.boundaryOrientation j
    (orderPart F p) l j le_rfl).trans ?_
  rw [h1, h2]
  simp

end QuantisationTheory.BVBFV.RegularPrimitive

end
