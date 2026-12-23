/-
Forms on configurations read in the coordinates of a tree chart.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ChartReading
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.PlacedDerivation
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TreeFaces

/-!
# Forms on configurations in tree coordinates

A form on configurations is pulled back to the coordinates of a tree chart.  Forms of the blow-up
space become their pull-backs along the extended blow-up, products become products, differentials
become differentials, and a form of one point, projected to the face of a node, becomes the same
form at the point to which its point moves.

## Main definitions

* `QuantisationTheory.BVBFV.TreeChart.reading`: a form read in tree coordinates.

## Main results

* `QuantisationTheory.BVBFV.TreeChart.reading_blowupPull`
* `QuantisationTheory.BVBFV.TreeChart.reading_kernelDifferential`
* `QuantisationTheory.BVBFV.TreeChart.reading_pointForm_toFace`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m d D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

variable [IsManifold (𝓡 n) ∞ N]

namespace TreeChart

variable {C : TreeChart (n := n) ε m} {q : PowerVector n m}

/-- **A form of the blow-up space in tree coordinates.** -/
theorem reading_blowupPull (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ)
    (hq : q ∈ C.inner) : C.reading (blowupPull ε Θ) q =
      (Θ (C.blowup q)).compContinuousLinearMap (fderiv ℝ C.blowup q) := by
  rw [fderiv_blowup h₁ h₂ hq, blowup_eq_blowupMap hq]
  rfl

/-- A product with fields in tree coordinates. -/
theorem reading_placedProduct (e : ℕ) (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) {k : ℕ}
    (p : Fin k → Fin m) {r : Fin k → ℕ}
    (β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (r a)]→L[ℝ] ℝ) :
    C.reading (placedProduct e γ p β) q = wedgeForm e (⟨d, C.reading γ q⟩ :: List.ofFn fun a =>
      ⟨r a, C.reading (pointForm (p a) (β a)) q⟩) := by
  ext w
  rw [wedgeForm_apply]
  refine Eq.trans (wedgeForm_apply _ _) ?_
  refine (wedgeValue_map_comp _ (C.pointDeriv q) w).symm.trans ?_
  rw [List.map_cons, List.map_ofFn]
  rfl

/-- A form of one point in tree coordinates. -/
theorem reading_pointForm (i : Fin m) (α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin d]→L[ℝ] ℝ)
    (q : PowerVector n m) : C.reading (pointForm i α) q =
      (Manifold.formInChartB (𝓡 n) (C.centre i) α (C.tree.position q i)).compContinuousLinearMap
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ C.tree.position q)) :=
  rfl

/-- Forms of one point are smooth in tree coordinates. -/
theorem contDiffOn_reading_pointForm (i : Fin m)
    {α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin d]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 n) α) :
    ContDiffOn ℝ ∞ (C.reading (pointForm i α)) C.coords := by
  rw [funext (reading_pointForm i α)]
  refine Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    (((hα (C.centre i)).comp (contDiff_pi.1 C.tree.contDiff_position i).contDiffOn
      fun q hq => C.position_mem q hq i).prodMk ?_)
  exact (contDiff_const.clm_comp (C.tree.contDiff_position.fderiv_right (by simp))).contDiffOn

/-- **A form of one point projected to the face of a node** is the form at the point to which its
point moves. -/
theorem reading_pointForm_toFace (S : C.tree.Node) (i : Fin m)
    (α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin d]→L[ℝ] ℝ) (q : PowerVector n m) :
    (C.reading (pointForm i α) (C.tree.toFace S q)).compContinuousLinearMap (C.tree.toFace S) =
      C.reading (pointForm (C.tree.collapse S i) α) q := by
  have hc : C.centre i = C.centre (C.tree.collapse S i) := by
    rw [ClusterTree.collapse]
    split_ifs with h
    · exact C.centre_eq S i h
    · rfl
  have hD : ((ContinuousLinearMap.proj i).comp
      (fderiv ℝ C.tree.position (C.tree.toFace S q))).comp (C.tree.toFace S) =
        (ContinuousLinearMap.proj (C.tree.collapse S i)).comp (fderiv ℝ C.tree.position q) := by
    have hp : ∀ q, HasFDerivAt C.tree.position (fderiv ℝ C.tree.position q) q := fun q =>
      (C.tree.contDiff_position.differentiable (by simp) q).hasFDerivAt
    have h1 := HasFDerivAt.comp (g := fun q => C.tree.position q i) q
      (hasFDerivAt_pi'.1 (hp (C.tree.toFace S q)) i) (C.tree.toFace S).hasFDerivAt
    exact h1.unique ((hasFDerivAt_pi'.1 (hp q) (C.tree.collapse S i)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => C.tree.position_toFace S q i))
  rw [reading_pointForm, reading_pointForm, ← hD, C.tree.position_toFace, hc]
  rfl

end TreeChart

end QuantisationTheory.BVBFV

end
