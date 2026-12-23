/-
The exact term of a witness of gluing at one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.Proofs.SpaceTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Upgrade
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Models

/-!
# The exact term of a witness

Let a series be a constant times the sum over graphs of a gauge fixing, read in the bases of the
glued manifold, up to an exact term.  Then the values at one of the two sides differ by an exact
term, too, which is closed and has a primitive among the states.

## Main results

* `QuantisationTheory.BVBFV.GluedState.exists_formalPrimitive_valueAtOne`
* `QuantisationTheory.BVBFV.GluedState.exists_primitive_valueAtOne`
-/

open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
  {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

/-- The exact term at one has a formal primitive of bounded order, and is closed. -/
theorem exists_formalPrimitive_valueAtOne (h : IsBFOrSplitChernSimons V S Z)
    {g g' : GaugeFixing P}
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
      P.boundaryOrientation) f) :
    ∃ x ∈ boundedSymmetricFunctionals n P.N ι c.gaugeData.Res P.aPart c.gaugeData.deg,
      HasDegree (-1) x ∧
      IsFormalImage (masterOperator (V P) (ResidualSpace.ofBases (transportedBases c g')).gaugeData
        P.boundaryOrientation) x
        (HSub.hSub (α := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ)
          (β := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ) (w • f) f₀) ∧
      HSub.hSub (α := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ)
          (β := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ) (w • f) f₀ ∈
        boundedSymmetricFunctionals n P.N ι c.gaugeData.Res P.aPart c.gaugeData.deg ∧
      IsFormalImage (masterOperator (V P) (ResidualSpace.ofBases (transportedBases c g')).gaugeData
        P.boundaryOrientation)
        (HSub.hSub (α := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ)
          (β := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ) (w • f) f₀) 0 := by
  have hn := ne_zero_of_isBFOrSplitChernSimons h
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hcubic : ∀ t, (V P).arity t = 3 := fun t => by cases h <;> rfl
  have hwords := fun G => hasBoundedWords_of_isBFOrSplitChernSimons h P G
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hV := isUnimodular_of_isBFOrSplitChernSimons h P
  set U : ResidualSpace P := ResidualSpace.ofBases (transportedBases c g')
  have hhidden := hiddenFacesVanish_of_isBFOrSplitChernSimons h hg'
  set oN := P.boundaryOrientation
  set G : GaugeData n P.M P.N := { c.gaugeData with eta := g'.propagator }
  have hop : ∀ F, masterOperator (V P) U.gaugeData oN F = masterOperator (V P) G oN F := fun F =>
    masterOperator_withForms_eq (G := c.gaugeData) g'.propagator
      (transportedBases c g').gaugeData.chi (transportedBases c g').gaugeData.chiDual oN F
  set b := max 1 a
  -- the exact term at one
  have heq : HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
      (β := List (c.gaugeData.variables ι).Point → StateRing)
      (z • feynmanState (V P) (transportedBases c g').gaugeData P.orientation oN) Ψ₀ =
      masterOperator (V P) U.gaugeData oN ((-1 : StateRing) • ξ) := by
    refine Eq.symm ((hop _).trans ((StateScaling.masterOperator_smul (V := V P) (G := G)
      (oN := oN) (-1) ξ).trans ?_))
    rw [he]
    exact funext fun l => (neg_one_mul _).trans (neg_sub _ _)
  obtain ⟨x, hx, hxd, himage⟩ := exists_isFormalImage_sub_valueAtOne (G := U.gaugeData) hn
    P.isClopen_aPart hcubic (hwords _) hz hzw (c := b)
    (fun l => (hasWeightBound_feynmanState P.orientation oN h3 l).mono
      (Int.add_le_add_left (le_max_left 1 a) _))
    (fun l => (hΨw l).mono (Int.add_le_add_left (le_max_right 1 a) _)) hf hf₀
    (Submodule.smul_mem _ _ hξ)
    (fun pre post inA u v p q r α => (congrArg ((-1 : StateRing) * ·)
      (hξs pre post inA u v p q r α)).trans (mul_left_comm _ _ _))
    (fun l hl => (congrArg ((-1 : StateRing) * ·) (hξd l hl)).trans (mul_zero _)) heq
  exact ⟨x, hx, hxd, himage,
    RegularPrimitive.mem_boundedSymmetric_master U hn hcme hV hhidden h3 hx himage,
    RegularPrimitive.isFormalImage_master_zero U hn hcme hV hhidden h3 hx himage⟩

/-- The exact term at one has a primitive among the states, and is closed. -/
theorem exists_primitive_valueAtOne (h : IsBFOrSplitChernSimons V S Z) {g g' : GaugeFixing P}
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
    (hfb : f₀ ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg P.boundaryOrientation)
    (hfb' : f ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg
      P.boundaryOrientation) :
    ∃ x ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg P.boundaryOrientation,
      HasDegree (-1) x ∧
      IsFormalImage (masterOperator (V P) { c.gaugeData with eta := g'.propagator }
        P.boundaryOrientation) x
        (HSub.hSub (α := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ)
          (β := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ) (w • f) f₀) ∧
      IsFormalImage (masterOperator (V P) { c.gaugeData with eta := g'.propagator }
        P.boundaryOrientation)
        (HSub.hSub (α := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ)
          (β := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ) (w • f) f₀) 0 := by
  have hn := ne_zero_of_isBFOrSplitChernSimons h
  have h3 := three_le_arity_of_isBFOrSplitChernSimons h P
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hV := isUnimodular_of_isBFOrSplitChernSimons h P
  set U : ResidualSpace P := ResidualSpace.ofBases (transportedBases c g')
  have hhidden := hiddenFacesVanish_of_isBFOrSplitChernSimons h hg'
  let L := List (c.gaugeData.variables ι).Point → LaurentSeries ℂ
  set oN := P.boundaryOrientation
  set G : GaugeData n P.M P.N := { c.gaugeData with eta := g'.propagator }
  have hop : ∀ F, masterOperator (V P) U.gaugeData oN F = masterOperator (V P) G oN F := fun F =>
    masterOperator_withForms_eq (G := c.gaugeData) g'.propagator
      (transportedBases c g').gaugeData.chi (transportedBases c g').gaugeData.chiDual oN F
  obtain ⟨x, hx, hxd, himage, -, hzero⟩ :=
    exists_formalPrimitive_valueAtOne h hg' hz hzw hξ hξs hξd he hΨw hf₀ hf
  let y : L := HSub.hSub (α := L) (β := L) (w • f) f₀
  have hy : y ∈ boundedOrderStates ι c.gaugeData.Res P.aPart c.gaugeData.deg oN :=
    Submodule.sub_mem _ (Submodule.smul_mem _ w hfb') hfb
  obtain ⟨x', hx', hx'd, himage'⟩ := RegularPrimitive.exists_mem_boundedOrderStates_primitive U hn
    hcme hV hhidden h3 hx hxd hy himage
  -- in the bases, for the propagator of the gauge fixing
  have hopG : masterOperator (V P) U.gaugeData oN = masterOperator (V P) G oN := funext hop
  have himageG : IsFormalImage (masterOperator (V P) G oN) x' y := hopG ▸ himage'
  have hyc : IsFormalImage (masterOperator (V P) G oN) y 0 := hopG ▸ hzero
  exact ⟨x', hx', hx'd, himageG, hyc⟩

end QuantisationTheory.BVBFV.GluedState

end
