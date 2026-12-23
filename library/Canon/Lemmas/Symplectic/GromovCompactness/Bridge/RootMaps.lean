/-
The maps of the limit datum: convergence at the root and at the vertices of its trees.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.DiscSequence
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleConvergence
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Datum

/-!
# Convergence at all components of the datum

Let the discs of the datum be `u n` after the transformations `cayleyGL * A n`.  Then the root is seen in the parameter `cayleyGL * A n * cayleyGL`, a vertex of the tree
at the point `z` in `cayleyGL * A n * planeFrame z 1` followed by its own parameter, and in these
parameters the discs converge to the components off their nodes.

## Main results

* `RootTrees.root_convergence`: at the root.
* `RootTrees.vertex_disc_convergence`, `RootTrees.vertex_sphere_convergence`,
  `RootTrees.vertex_sphere_convergence_infty`: at the vertices.
-/

open Set Metric Filter Matrix JHolomorphic
open Canon.Models.RiemannSphereOnePoint (sphereInv)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- Near a point of the half plane a translation reads it on the side of the point. -/
theorem exists_translate_mem_halfPlane_iff {z : ℝ × ℝ} (hz : z ∈ halfPlane) :
    ∃ ρ > 0, ∀ ζ ∈ ball (0 : ℝ × ℝ) ρ, affineMap z 1 ζ ∈ halfPlane ↔ ζ ∈ nodeSide z := by
  rcases eq_or_ne z.1 0 with h | h
  · refine ⟨1, one_pos, fun ζ _ => ?_⟩
    rw [nodeSide_of_eq_zero h, affineMap_mem_halfPlane_iff h one_pos]
  · refine ⟨z.1, lt_of_le_of_ne hz.1 (Ne.symm h), fun ζ hζ => ?_⟩
    rw [nodeSide_of_ne_zero h]
    refine iff_of_true ⟨?_, mem_univ _⟩ (mem_univ _)
    have h1 : |ζ.1| < z.1 := lt_of_le_of_lt (norm_fst_le ζ) (mem_ball_zero_iff.1 hζ)
    show (0 : ℝ) ≤ (affineMap z 1 ζ).1
    simp only [affineMap_apply, one_smul, Prod.fst_add]
    linarith [(abs_lt.1 h1).1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ C : ℝ} {κ : ℕ → ℕ} {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} {u : ℕ → ℂ → X}
  {A : ℕ → GL (Fin 2) ℂ}

namespace RootTrees

variable (D : RootTrees L e Ω (J none) ħ F E₀)

omit [TopologicalSpace X] in
/-- The readings at a point are the discs after the transformation there. -/
theorem translate_reading_eq (hFu : ∀ n x, F n x = reparametrise (u n) (cayleyGL * A n) x)
    (z ζ : ℝ × ℝ) (n : ℕ) :
    (halfReading (F n) 1 ∘ affineMap z 1) ζ =
      reparametrise (u n) (cayleyGL * A n * planeFrame z 1) (planePoint ζ) := by
  simp only [Function.comp_apply, halfReading, one_smul, hFu, reparametrise, mul_smul,
    planeFrame_smul_planePoint one_ne_zero]

/-- Near a point the readings are smooth up to its side. -/
theorem exists_radius (hF : IsDiscSequence L e Ω J κ F E₀ C) (z : D.points) :
    ∃ ρ > 0, ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
      (halfReading (F n) 1 ∘ affineMap (z : ℝ × ℝ) 1) (ball 0 ρ ∩ nodeSide z) := by
  obtain ⟨ρ, hρ, hiff⟩ := exists_translate_mem_halfPlane_iff (D.isRootLimit.subset z.2)
  refine ⟨ρ, hρ, fun n => ?_⟩
  exact (hF.holomorphic n 1 preservesHalfSphere_one).contMDiffOn.comp
    contDiff_affineMap.contMDiff.contMDiffOn fun ζ hζ => ⟨mem_univ _, (hiff ζ hζ.1).2 hζ.2⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **Convergence at the root.** -/
theorem root_convergence (h : IsCurveSetting L e Ω J) (hF : IsDiscSequence L e Ω J κ F E₀ C)
    (hFu : ∀ n x, F n x = reparametrise (u n) (cayleyGL * A n) x) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (z : ℂ) => reparametrise (u n) (cayleyGL * A n * cayleyGL) (z : OnePoint ℂ))
      (discOfHalfPlane D.limit (D.limitInv 0)) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
        (z : OnePoint ℂ) ∉ (fun b => cayleyGL • planePoint b) '' ↑D.points} := by
  convert (D.isRootLimit.tendstoSmoothlyOn_disc h hF).congr_eventually
    (Eventually.of_forall fun n z _ => ?_) (eqOn_refl _ _) using 1
  · ext z
    simp [mem_image, eq_comm]
  · show reparametrise (u n) (cayleyGL * A n * cayleyGL) (z : OnePoint ℂ) =
      F n (cayleyGL • (z : OnePoint ℂ))
    simp only [hFu, reparametrise, mul_smul]

/-- **Convergence at a half-plane vertex.** -/
theorem vertex_disc_convergence (h : IsCurveSetting L e Ω J)
    (hF : IsDiscSequence L e Ω J κ F E₀ C)
    (hFu : ∀ n x, F n x = reparametrise (u n) (cayleyGL * A n) x) (z : D.points)
    {i : (D.tree z).vertex} (hi : (D.tree z).side i = halfPlane) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (x : ℂ) => reparametrise (u n)
        (cayleyGL * A n * planeFrame z 1 * (D.tree z).param i n) (x : OnePoint ℂ))
      (fun x : ℂ => (D.tree z).component i (x : OnePoint ℂ)) atTop
      {x : ℂ | x ∈ closedBall (0 : ℂ) 1 ∧ (x : OnePoint ℂ) ∉ (D.tree z).nodePoints i} := by
  obtain ⟨ρ, hρ, hv⟩ := D.exists_radius hF z
  exact (D.tree z).disc_convergence h.target hρ hv (fun n ζ => translate_reading_eq hFu _ ζ n) hi

/-- **Convergence at a plane vertex**, in the coordinate `z`. -/
theorem vertex_sphere_convergence (h : IsCurveSetting L e Ω J) (hF : IsDiscSequence L e Ω J κ F E₀ C)
    (hFu : ∀ n x, F n x = reparametrise (u n) (cayleyGL * A n) x) (z : D.points)
    {i : (D.tree z).vertex} (hi : (D.tree z).side i = univ) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (x : ℂ) => reparametrise (u n)
        (cayleyGL * A n * planeFrame z 1 * (D.tree z).param i n) (x : OnePoint ℂ))
      (fun x : ℂ => (D.tree z).component i (x : OnePoint ℂ)) atTop
      {x : ℂ | (x : OnePoint ℂ) ∉ (D.tree z).nodePoints i} := by
  obtain ⟨ρ, hρ, hv⟩ := D.exists_radius hF z
  exact (D.tree z).sphere_convergence h.target hρ hv (fun n ζ => translate_reading_eq hFu _ ζ n) hi

/-- **Convergence at a plane vertex**, in the coordinate `1 / z`. -/
theorem vertex_sphere_convergence_infty (h : IsCurveSetting L e Ω J) (hF : IsDiscSequence L e Ω J κ F E₀ C)
    (hFu : ∀ n x, F n x = reparametrise (u n) (cayleyGL * A n) x) (z : D.points)
    {i : (D.tree z).vertex} (hi : (D.tree z).side i = univ) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (x : ℂ) => reparametrise (u n)
        (cayleyGL * A n * planeFrame z 1 * (D.tree z).param i n) (sphereInv (x : OnePoint ℂ)))
      (fun x : ℂ => (D.tree z).component i (sphereInv (x : OnePoint ℂ))) atTop
      {x : ℂ | sphereInv (x : OnePoint ℂ) ∉ (D.tree z).nodePoints i} := by
  obtain ⟨ρ, hρ, hv⟩ := D.exists_radius hF z
  exact (D.tree z).sphere_convergence_infty h.target hρ hv
    (fun n ζ => translate_reading_eq hFu _ ζ n) hi

end RootTrees

end Symplectic.GromovCompactness
