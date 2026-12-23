/-
A critical connection of the flat three-torus whose operator has odd index.
-/
import Canon.Lemmas.GaugeAnalysis.TorusParity
import Canon.Lemmas.InstantonFloer.Admissible.TorusData
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Perturbed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FramingIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusGenerators

/-!
# A connection of odd index

Without perturbation the operators of the connections of the flat three-torus have even index.  A
perturbation with spectral flow one makes the index of the marked flat connection odd.

## Main results

* `Supplements.InstantonFloer.exists_isGoodUpTo_odd`: the perturbation.
* `Supplements.InstantonFloer.exists_floerData_odd`: data for instanton homology with a generator
  of odd index.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonFloer.Admissible
open GaugeAnalysis.TorusParity (axisField)
open GaugeAnalysis.TwistedTorus (isOriented_atlas isConnection_zero dualCircle circleLift
  circleConnection)
open InstantonFloer.Admissible.TorusModel (atlas metric Torus)
open FurtherNotions.InstantonFloer FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_comm isSymmetric_complexPart)

noncomputable section

namespace Supplements.InstantonFloer

/-- **A good perturbation of the flat three-torus with odd index**: the marked flat connection stays
critical, and all framings of its operator for the constant field have odd index. -/
theorem exists_isGoodUpTo_odd (k : ℤ) :
    ∃ π : Perturbation atlas univ dualCircle, IsGoodUpTo metric π k ∧
      circleConnection.form ∈ criticalForms metric π circleConnection.spin ∧
      ∀ b, IsFraming circleConnection.bundle
        (endOperator axisField π circleConnection.spin circleConnection.form) b →
          Odd ((b.n : ℤ) - b.m) := by
  have hA (i : atlas.Index) : Convex ℝ (atlas.domain i) := convex_ball _ _
  obtain ⟨π, S, hπ, hS, h0, hm⟩ := LinkedTubes.exists_isGoodUpTo_isSliceFlow hA k
  refine ⟨π, hπ, h0, fun b hb => ?_⟩
  let F := TorusClasses.quaternions hA
  have hz : toForm (I := 𝓡 3) metric isOriented_atlas hA (0 - 0) = 0 := by
    simpa using toForm_add (I := 𝓡 3) metric isOriented_atlas hA 0 0
  have hc : F.IsConnection (toForm (I := 𝓡 3) metric isOriented_atlas hA (0 - 0)) := by
    rw [hz]
    exact F.isConnection_zero
  have h1 : (0 : SliceTerm F).hessian F.isConnection_zero = F.hessian F.isConnection_zero.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  obtain ⟨b₀, hb₀⟩ := exists_isFraming_endOperator isOriented_atlas hA axisField
    (π := ([] : Perturbation atlas univ dualCircle)) (L := circleLift) isConnection_zero
  have h2 := eventually_isSliceFlow_of_isFraming isOriented_atlas hA axisField isConnection_zero _
    (isTermOf_nil metric isOriented_atlas hA circleLift isConnection_zero) isConnection_zero hc
    ((isFraming_endOperator_iff isOriented_atlas hA axisField isConnection_zero).1 hb₀).2
  have h3 := eventually_isSliceFlow_of_isFraming isOriented_atlas hA axisField isConnection_zero _
    hS isConnection_zero hc
    ((isFraming_endOperator_iff isOriented_atlas hA axisField isConnection_zero).1 hb).2
  have h4 := bijective_hessian hS isConnection_zero (isGoodOver hπ circleConnection h0).1
  simp only [hz, h1] at h2 h3 h4
  obtain ⟨K, hK⟩ := (0 : SliceTerm F).exists_isExtension_hessian F.isConnection_zero
  obtain ⟨K', hK'⟩ := S.exists_isExtension_hessian F.isConnection_zero
  rw [h1] at hK
  have h5 : IsSliceFlow pairSymbol (F.hessian F.isConnection_zero.1)
    (S.hessian F.isConnection_zero) _ := ⟨K, K', hK, hK', rfl⟩
  have hJ := fieldEnd_fieldEnd isOriented_atlas hA axisField isConnection_zero
  have hi := inner_fieldEnd isOriented_atlas hA axisField isConnection_zero
  have hs := QuaternionBundle.isSymmetric_hessian F.isConnection_zero.1
  have h6 := h5.even_sub F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
    inner_pairSymbol hs (S.isSymmetric_hessian _) (isSymmetric_complexPart hi hs)
    (isSymmetric_complexPart hi (S.isSymmetric_hessian _)) (LinkedTubes.bijective_hessian_zero hA).2
    h4.2 hJ hi (complexPart_comm hJ) (complexPart_comm hJ) h2 h3
  rw [hm _ h5] at h6
  obtain ⟨r, hr⟩ := GaugeAnalysis.TorusParity.even_index_torus circleLift 0 isConnection_zero hb₀
  obtain ⟨q, hq⟩ := h6
  exact ⟨q + r, by omega⟩

/-- **Data for instanton homology with a generator of odd index.** -/
theorem exists_floerData_odd :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle)
      (c : a.toWebData.CriticalPoint) (ξ : UnitField a.metric), ∀ b,
        IsFraming c.1.bundle (endOperator ξ a.perturbation c.1.spin c.1.form) b →
          Odd ((b.n : ℤ) - b.m) := by
  obtain ⟨π, hπ, h0, h⟩ := exists_isGoodUpTo_odd 5
  exact ⟨{ TorusModel.data (TorusClasses.isGoodUpTo_nil 5) with perturbation := π, isGood := hπ },
    ⟨circleConnection, h0⟩, axisField, h⟩

end Supplements.InstantonFloer
