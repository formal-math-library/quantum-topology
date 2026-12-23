/-
The component at the root, and the ghosts of a limit.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.DiscSequence
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleComponent
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Datum

/-!
# The root component and the ghosts

The limit at the root closes up, by its value about infinity, to a map of the sphere after the
Cayley map, a disc on the closed disc, which agrees at each of its points with the tree there.
A component, at the root or in a tree, is constant exactly when its limit has no energy.

## Main definition

* `RootTrees.component`: the root component.

## Main results

* `RootTrees.isDisc_component`: the component is a disc.
* `RootTrees.exists_component_const_iff`: the ghosts.
-/

open Filter Topology Set Metric Matrix JHolomorphic MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {X : Type*} {v : ℝ × ℝ → X} {q p : X}

/-- A point of the half plane is the Cayley image of a point of the closed disc. -/
theorem exists_cayleyGL_smul_planePoint {z : ℝ × ℝ} (hz : z ∈ halfPlane) :
    ∃ w ∈ closedBall (0 : ℂ) 1, cayleyGL • planePoint z = (w : OnePoint ℂ) := by
  obtain ⟨w, hw, hedge, hin⟩ := exists_norm_cayley_planePoint (z := z) hz.1
  refine ⟨w, mem_closedBall_zero_iff.2 ?_, hw⟩
  rcases (show (0 : ℝ) ≤ z.1 from hz.1).eq_or_lt with h0 | h0
  · exact (hedge h0.symm).le
  · exact (hin h0).le

/-- A curve constant on the half plane and at infinity gives a constant disc. -/
theorem sphereOfPlane_cayleyGL_eq_const (hv : ∀ z ∈ halfPlane, v z = p) (hq : q = p) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : sphereOfPlane v q (cayleyGL • (z : OnePoint ℂ)) = p := by
  rw [congrFun (sphereOfPlane_cayleyGL v q) z, discOfHalfPlane]
  split_ifs with h
  · exact hq
  · refine hv _ (mem_halfPlane_iff_re.2 ?_)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (re_mobiusMap_cayleyGL h).1 hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ħ : ℝ}

namespace RootTrees

variable {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ}

/-- The root component: the limit after the Cayley map, closed up by its value about infinity. -/
def component {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (D : RootTrees L e Ω J₀ ħ F E₀) (x : OnePoint ℂ) : X :=
  sphereOfPlane D.limit (D.limitInv 0) (cayleyGL • x)

variable (D : RootTrees L e Ω (J none) ħ F E₀)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Read on the half plane it is the limit. -/
theorem component_planePoint (z : ℝ × ℝ) : D.component (cayleyGL • planePoint z) = D.limit z := by
  rw [component, cayleyGL_smul_smul]
  exact congrArg D.limit (Complex.equivRealProdCLM.apply_symm_apply z)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- On the closed disc it is the disc of the limit. -/
theorem component_disc :
    (fun z : ℂ => D.component (z : OnePoint ℂ)) = discOfHalfPlane D.limit (D.limitInv 0) :=
  sphereOfPlane_cayleyGL _ _

variable [FiniteDimensional ℝ E]

/-- **The root disc**, whose area is the energy of the limit. -/
theorem isDisc_component {σ : SymplecticForm 𝓘(ℝ, E) X} (hset : IsCurveSetting L e Ω J)
    (hJ : IsAlmostComplexStructure (J none)) (hσ : σ.IsTamed (J none))
    (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η]) :
    IsDisc (J none) L (fun z : ℂ => D.component (z : OnePoint ℂ)) ∧
      σ.area (fun z : ℂ => D.component (z : OnePoint ℂ)) (closedBall 0 1) =
        (energyOn Ω e halfPlane D.limit univ).toReal := by
  obtain ⟨hd, he⟩ := D.isRootLimit.isDisc hset hJ hσ hΩσ
  rw [D.component_disc]
  exact ⟨hd, he.symm⟩

omit [FiniteDimensional ℝ E] in
/-- **A ghost at the root**: the root disc is constant exactly when the limit has no energy. -/
theorem exists_component_const_iff [T2Space X] (hset : IsCurveSetting L e Ω J) :
    (∃ p, ∀ z ∈ closedBall (0 : ℂ) 1, D.component (z : OnePoint ℂ) = p) ↔
      energyOn Ω e halfPlane D.limit univ = 0 := by
  have hS : IsCurveSide halfPlane := Or.inr rfl
  refine (iff_of_eq ?_).trans (hset.energyOn_univ_eq_zero_iff hS.isSideSet
    D.isRootLimit.holomorphic).symm
  refine propext ⟨fun ⟨p, hp⟩ => ⟨p, fun z hz => ?_⟩, fun ⟨p, hp⟩ => ⟨p, fun z hz => ?_⟩⟩
  · obtain ⟨w, hw, he⟩ := exists_cayleyGL_smul_planePoint hz
    rw [← component_planePoint D z, he]
    exact hp w hw
  · have h0 : (0 : ℝ × ℝ) ∈ halfPlane := by simp [halfPlane]
    exact sphereOfPlane_cayleyGL_eq_const hp (apply_eq_of_planeInv_of_eqOn_const hS
      D.isRootLimit.inv_eq (by
        simpa using D.isRootLimit.holomorphic_inv.contMDiffOn.continuousOn 0 ⟨mem_univ _, h0⟩)
      hp 0 h0) hz

end RootTrees

end Symplectic.GromovCompactness
