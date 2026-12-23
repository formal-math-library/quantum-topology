/-
The map clauses of Gromov convergence for the joined datum.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.RootMaps
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Component
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Join

/-!
# Convergence at the vertices of the joined datum

The discs `u n` are read at the root in automorphisms `g n` of the disc, so on the half plane
after `g n * cayleyGL`.  In the parameters of the join they converge at every vertex to its
component off its nodes, and a sphere less its nodes is eventually carried into the disc.  These
are the hypotheses on the maps in `RootedData.isGromovLimit_toNodalDisc`.

## Main results

* `RootTrees.data_disc_convergence`, `RootTrees.data_sphere_convergence`,
  `RootTrees.data_sphere_convergence_infty`: the convergence.
* `RootTrees.data_eventually_mem_closedDisc`: spheres are carried into the disc.
-/

open Set Metric Filter Matrix JHolomorphic
open Canon.Models.RiemannSphereOnePoint (sphereInv)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ C : ℝ} {κ : ℕ → ℕ} {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} {u : ℕ → ℂ → X}
  {g : ℕ → GL (Fin 2) ℂ}

namespace RootTrees

variable (D : RootTrees L e Ω (J none) ħ F E₀)

/-- The trees of the datum, as trees at its points. -/
abbrev pointTrees : PointTrees L e Ω (J none) ħ (fun n => halfReading (F n) 1) D.limit D.points
    D.mass :=
  D.tree

/-- The joined components of the datum. -/
abbrev joined : RootedData X := D.pointTrees.data (D.limitInv 0) D.isRootLimit.subset

/-- The nodes of the root are the images of the points. -/
theorem nodeSet_root :
    D.joined.nodeSet none = (fun b => cayleyGL • planePoint b) '' ↑D.points := by
  ext x
  constructor
  · rintro (⟨h, -⟩ | ⟨c, hc, hp, rfl⟩)
    · exact absurd rfl h
    · obtain ⟨z, rfl⟩ := (D.pointTrees.children_root (q := D.limitInv 0)
        (hB := D.isRootLimit.subset)).subset ⟨hc, hp⟩
      exact ⟨z, z.2, (D.pointTrees.downNode_root z).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact Or.inr ⟨some ⟨⟨b, hb⟩, (D.pointTrees ⟨b, hb⟩).root⟩, Option.some_ne_none _,
      D.pointTrees.parentFn_root _, (D.pointTrees.downNode_root ⟨b, hb⟩).symm⟩

/-- The nodes of a vertex of a tree are its nodes there. -/
theorem nodeSet_some (z : D.points) (i : (D.tree z).vertex) :
    D.joined.nodeSet (some ⟨z, i⟩) = (D.tree z).nodePoints i := by
  rw [BubbleTree.nodePoints, ← BubbleTree.image_downNode]
  ext x
  constructor
  · rintro (⟨-, h⟩ | ⟨c, hc, hp, rfl⟩)
    · exact Or.inl h
    · obtain ⟨c', hc', rfl⟩ := (D.pointTrees.children_some (q := D.limitInv 0)
        (hB := D.isRootLimit.subset) z i).subset ⟨hc, hp⟩
      exact Or.inr ⟨c', hc', (D.pointTrees.downNode_some hc'.1).symm⟩
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨Option.some_ne_none _, h⟩
    · obtain ⟨hne, hp⟩ := (D.pointTrees.children_some (q := D.limitInv 0)
        (hB := D.isRootLimit.subset) z i).superset ⟨c, hc, rfl⟩
      exact Or.inr ⟨_, hne, hp, (D.pointTrees.downNode_some hc.1).symm⟩

/-- **A sphere is carried into the disc** off its nodes. -/
theorem data_eventually_mem_closedDisc (hg : ∀ n, IsDiscAutomorphism (g n))
    (v : D.joined.vertex) (hv : ¬D.joined.isDisc v) (x : OnePoint ℂ)
    (hx : x ∉ D.joined.nodeSet v) :
    ∀ᶠ q : ℕ × OnePoint ℂ in atTop ×ˢ 𝓝 x, D.pointTrees.param g v q.1 • q.2 ∈ closedDisc := by
  rcases v with _ | ⟨z, i⟩
  · exact absurd rfl hv
  refine D.pointTrees.eventually_smul_mem_closedDisc D.isRootLimit.subset hg _ hv fun he => hx ?_
  rw [D.nodeSet_some z i]
  exact Or.inl he

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **Convergence at the discs.** -/
theorem data_disc_convergence (h : IsCurveSetting L e Ω J)
    (hF : IsDiscSequence L e Ω J κ F E₀ C)
    (hFu : ∀ n x, F n x = reparametrise (u n) (g n * cayleyGL) x)
    (v : D.joined.vertex) (hv : D.joined.isDisc v) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (z : ℂ) => reparametrise (u n) (D.pointTrees.param g v n) (z : OnePoint ℂ))
      (fun z : ℂ => D.joined.comp v (z : OnePoint ℂ)) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ D.joined.nodeSet v} := by
  have hcomb : ∀ n, cayleyGL * (cayleyGL⁻¹ * g n * cayleyGL) = g n * cayleyGL := fun n => by group
  rcases v with _ | ⟨z, i⟩
  · have := (D.root_convergence h hF (A := fun n => cayleyGL⁻¹ * g n * cayleyGL)
      fun n x => by rw [hcomb]; exact hFu n x).congr_eventually
      (f' := fun n (z : ℂ) => reparametrise (u n) (g n) (z : OnePoint ℂ))
      (Eventually.of_forall fun n z _ => by
        simp only [hcomb, reparametrise, mul_smul, cayleyGL_smul_smul])
      (g' := fun z : ℂ => D.component (z : OnePoint ℂ)) fun z _ => congrFun D.component_disc z
    rw [← D.nodeSet_root] at this
    exact this
  · have := D.vertex_disc_convergence h hF (fun n x => by rw [hcomb]; exact hFu n x) z hv
    simp only [hcomb, ← D.nodeSet_some z i] at this
    exact this

/-- **Convergence at the spheres**, in the coordinate `z`. -/
theorem data_sphere_convergence (h : IsCurveSetting L e Ω J)
    (hF : IsDiscSequence L e Ω J κ F E₀ C)
    (hFu : ∀ n x, F n x = reparametrise (u n) (g n * cayleyGL) x)
    (v : D.joined.vertex) (hv : ¬D.joined.isDisc v) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (z : ℂ) => reparametrise (u n) (D.pointTrees.param g v n) (z : OnePoint ℂ))
      (fun z : ℂ => D.joined.comp v (z : OnePoint ℂ)) atTop
      {z : ℂ | (z : OnePoint ℂ) ∉ D.joined.nodeSet v} := by
  have hcomb : ∀ n, cayleyGL * (cayleyGL⁻¹ * g n * cayleyGL) = g n * cayleyGL := fun n => by group
  rcases v with _ | ⟨z, i⟩
  · exact absurd rfl hv
  · have := D.vertex_sphere_convergence h hF (fun n x => by rw [hcomb]; exact hFu n x) z
      (((D.tree z).isCurveSide i).resolve_right hv)
    simp only [hcomb, ← D.nodeSet_some z i] at this
    exact this

/-- **Convergence at the spheres**, in the coordinate `1 / z`. -/
theorem data_sphere_convergence_infty (h : IsCurveSetting L e Ω J)
    (hF : IsDiscSequence L e Ω J κ F E₀ C)
    (hFu : ∀ n x, F n x = reparametrise (u n) (g n * cayleyGL) x)
    (v : D.joined.vertex) (hv : ¬D.joined.isDisc v) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (z : ℂ) => reparametrise (u n) (D.pointTrees.param g v n)
        (sphereInv (z : OnePoint ℂ)))
      (fun z : ℂ => D.joined.comp v (sphereInv (z : OnePoint ℂ))) atTop
      {z : ℂ | sphereInv (z : OnePoint ℂ) ∉ D.joined.nodeSet v} := by
  have hcomb : ∀ n, cayleyGL * (cayleyGL⁻¹ * g n * cayleyGL) = g n * cayleyGL := fun n => by group
  rcases v with _ | ⟨z, i⟩
  · exact absurd rfl hv
  · have := D.vertex_sphere_convergence_infty h hF (fun n x => by rw [hcomb]; exact hFu n x) z
      (((D.tree z).isCurveSide i).resolve_right hv)
    simp only [hcomb, ← D.nodeSet_some z i] at this
    exact this

end RootTrees

end Symplectic.GromovCompactness
