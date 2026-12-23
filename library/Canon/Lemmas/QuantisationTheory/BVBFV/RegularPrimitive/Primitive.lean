/-
Primitives among the states for images of formal functionals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.StateOperators

/-!
# A state with a formal primitive has a regular one

If a state of bounded order is the image under `ħ² Δ + Ω` of a formal functional of degree `-1`,
bounded and symmetric in the letters, then it is the image of such a state.  The primitive is built
order by order: the homotopy of the fields takes the state as far as the projection of the formal
primitive, and what is left has one order more.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.exists_mem_boundedOrderStates_primitive_of_homotopy`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n}
  {V : Interaction n P.M ι} (W : ResidualSpace P)

/-- A formal primitive with a state as image, `j` steps after one of order `c`. -/
def IsStage (V : Interaction n P.M ι) (c : ℤ) (j : ℕ)
    (p : (List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) ×
      (List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ)) : Prop :=
  p.1 ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg ∧ HasDegree (-1) p.1 ∧
    HasOrderAtLeast listWeight (c + j) p.1 ∧
    p.2 ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation ∧
    IsFormalImage (W.master V) p.1 p.2

variable (H : ∀ inA : Bool, SideHomotopy P.boundaryOrientation (bif inA then P.aPart else P.aPartᶜ))
  (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData) (h3 : ∀ t, 3 ≤ V.arity t)

include H hn hcme hV hhidden h3

/-- **One step**: a state of degree `-1` takes away all but a stage with one order more. -/
theorem exists_isStage_succ {c : ℤ} {j : ℕ}
    {p : (List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) ×
      (List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ)}
    (hp : IsStage W V c j p) :
    ∃ q ξ, IsStage W V c (j + 1) q ∧
      ξ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation ∧
      HasDegree (-1) ξ ∧ HasOrderAtLeast listWeight (c + j) ξ ∧
      IsFormalImage (W.master V) ξ (p.2 - q.2) := by
  obtain ⟨hz, hzd, hzc, hy, himg⟩ := hp
  have hA := P.isClopen_aPart
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hT : HasCombinations (W.master V (ι := ι)) :=
    hasCombinations_masterOperator (G := W.gaugeData) P.boundaryOrientation hn P.isClopen_aPart
  have hy₀ := mem_boundedSymmetric_of_mem_boundedOrderStates hy
  have hyd : HasDegree (-1 + 1) p.2 := hasDegree_master W hn hz.1.1 hzd himg
  have hyc : HasOrderAtLeast listWeight (c + j + 2) p.2 :=
    hasOrderAtLeast_master (G := W.gaugeData) P.boundaryOrientation hn h3 hz.1.1 hzc himg
  have hKd : ∀ {d : ℤ} {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point →
      LaurentSeries ℂ}, F ∈ formalFunctionals (compositeSpace n P.N ι W.Res P.aPart W.deg)
        (LaurentSeries ℂ) → HasDegree d F → HasDegree (d - 1) (masterHomotopy W H F) :=
    fun hF hd => (hasDegree_stateHomotopy H hF hd).smul _
  set ξ := masterHomotopy W H p.2 + stateProjection H p.1 with hξ
  have hξS : ξ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (stateHomotopy_mem_boundedOrderStates H hn' hA hy))
      (stateProjection_mem_boundedOrderStates H hn' hA hz)
  have hξd : HasDegree (-1) ξ :=
    (show HasDegree (-1) (masterHomotopy W H p.2) by simpa using hKd hy₀.1.1 hyd).add
      (hasDegree_stateProjection H hzd)
  have hξc : HasOrderAtLeast listWeight (c + j) ξ := fun l e he => by
    rw [hξ, Pi.add_apply, HahnSeries.coeff_add,
      hasOrderAtLeast_masterHomotopy W H hy₀.1.1 hyc l e (by omega),
      hasOrderAtLeast_stateProjection H hzc l e he, add_zero]
  obtain ⟨X, hX, hXB, -, -⟩ := exists_isFormalImage_master_boundedSymmetric W hn hcme hV hhidden
    h3 (mem_boundedSymmetric_of_mem_boundedOrderStates hξS) hξc
  have hK : masterHomotopy W H p.1 ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg :=
    Submodule.smul_mem _ _ (stateHomotopy_mem H hA hz)
  obtain ⟨G, hG, hGB, -, hG0⟩ := exists_isFormalImage_master_boundedSymmetric W hn hcme hV hhidden
    h3 hK (hasOrderAtLeast_masterHomotopy W H hz.1.1 hzc)
  refine ⟨(p.1 - ξ - G, p.2 - X), ξ, ⟨?_, ?_, ?_, ?_, ?_⟩, hξS, hξd, hξc, ?_⟩
  · exact Submodule.sub_mem _ (Submodule.sub_mem _ hz
      (mem_boundedSymmetric_of_mem_boundedOrderStates hξS)) hGB
  · have hGd : HasDegree (-1) G := by
      simpa using hasDegree_master W hn hK.1.1 (hKd hz.1.1 hzd) hG
    intro l hl
    show p.1 l - ξ l - G l = 0
    rw [hzd l hl, hξd l hl, hGd l hl, sub_zero, sub_zero]
  · have h := hasOrderAtLeast_remainder W H hn hcme hV hhidden h3 hz hzc himg hG
    rw [show p.1 - ξ - G =
      p.1 - stateProjection H p.1 - G - masterHomotopy W H p.2 by rw [hξ]; abel]
    rwa [Nat.cast_succ, ← add_assoc]
  · exact Submodule.sub_mem _ hy
      (mem_boundedOrderStates_master W hn hcme hV hhidden h3 hξS hX)
  · simpa using isFormalImage_sub hT (isFormalImage_sub hT himg hX) hG0
  · simpa using hX

/-- **Formal primitives give primitives among the states of bounded order.** -/
theorem exists_mem_boundedOrderStates_primitive_of_homotopy
    {ζ y : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hζ : ζ ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg) (hd : HasDegree (-1) ζ)
    (hy : y ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation)
    (h : IsFormalImage (W.master V) ζ y) :
    ∃ ξ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
      HasDegree (-1) ξ ∧ IsFormalImage (W.master V) ξ y := by
  obtain ⟨c, hc⟩ := hζ.1.2
  have step : ∀ (j : ℕ) p, ∃ q ξ, IsStage W V c j p → IsStage W V c (j + 1) q ∧
      ξ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation ∧
      HasDegree (-1) ξ ∧ HasOrderAtLeast listWeight (c + j) ξ ∧
      IsFormalImage (W.master V) ξ (p.2 - q.2) := fun j p => by
    by_cases hp : IsStage W V c j p
    · obtain ⟨q, ξ, hq⟩ := exists_isStage_succ W H hn hcme hV hhidden h3 hp
      exact ⟨q, ξ, fun _ => hq⟩
    · exact ⟨p, p.1, fun h => absurd h hp⟩
  choose next piece hnext using step
  set stage := fun j => Nat.rec (motive := fun _ => _) (ζ, y) next j
  have hstage : ∀ j, IsStage W V c j (stage j) := fun j => by
    induction j with
    | zero =>
      exact ⟨hζ, hd, fun l e he => hc l e (by simpa using he), hy, h⟩
    | succ j ih => exact (hnext j _ ih).1
  set K := fun j => piece j (stage j)
  have hK := fun j => (hnext j _ (hstage j)).2
  have hKc : ∀ j, HasOrderAtLeast listWeight c (K j) := fun j => (hK j).2.2.1.mono (by omega)
  have hKg : ∀ d : ℕ, ∃ m, ∀ j ≥ m, HasOrderAtLeast listWeight (c + d) (K j) := fun d =>
    ⟨d, fun j hj => (hK j).2.2.1.mono (by omega)⟩
  obtain ⟨ξ, hξ⟩ := exists_isOrderSum hKc hKg
  have hξS := mem_boundedOrderStates_of_isOrderSum (fun j => (hK j).1) hKc hKg hξ
  refine ⟨ξ, hξS, fun l hl => HahnSeries.ext (funext fun e => ?_), ?_⟩
  · rw [(hξ l e).2, HahnSeries.coeff_zero]
    exact finsum_eq_zero_of_forall_eq_zero fun j => by
      rw [show K j l = 0 from (hK j).2.1 l hl, HahnSeries.coeff_zero]
  obtain ⟨X, hX, -, -, -⟩ := exists_isFormalImage_master_boundedSymmetric W hn hcme hV hhidden h3
    (mem_boundedSymmetric_of_mem_boundedOrderStates hξS) (hξ.hasOrderAtLeast hKc)
  have hT : HasCombinations (W.master V (ι := ι)) :=
    hasCombinations_masterOperator (G := W.gaugeData) P.boundaryOrientation hn P.isClopen_aPart
  have hrest : ∀ m, IsFormalImage (W.master V) (ξ - ∑ j ∈ Finset.range m, K j)
      (X - (y - (stage m).2)) := fun m => by
    induction m with
    | zero => simpa [stage] using hX
    | succ m ih =>
      have h' := isFormalImage_sub hT ih (hK m).2.2.2
      rw [sub_sub, ← Finset.sum_range_succ] at h'
      convert h' using 1
      simp only [stage]
      abel
  suffices hXy : X = y by rwa [hXy] at hX
  funext l
  refine HahnSeries.ext (funext fun e => ?_)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * e + listWeight l < c + m + 2 :=
    ⟨(2 * e + listWeight l - c).toNat, by omega⟩
  have h1 : HasOrderAtLeast listWeight (c + m) (ξ - ∑ j ∈ Finset.range m, K j) :=
    hξ.hasOrderAtLeast_sub_sum fun j hj => (hK j).2.2.1.mono (by omega)
  have h2 := hasOrderAtLeast_master (G := W.gaugeData) P.boundaryOrientation hn h3
    (Submodule.sub_mem _ hξS.1.1 (Submodule.sum_mem _ fun j _ => (hK j).1.1.1)) h1 (hrest m) l e hm
  have h3' := hasOrderAtLeast_master (G := W.gaugeData) P.boundaryOrientation hn h3
    (hstage m).1.1.1 (hstage m).2.2.1 (hstage m).2.2.2.2 l e hm
  simp only [Pi.sub_apply, HahnSeries.coeff_sub, h3', sub_zero] at h2
  exact sub_eq_zero.1 h2

end QuantisationTheory.BVBFV.RegularPrimitive

end
