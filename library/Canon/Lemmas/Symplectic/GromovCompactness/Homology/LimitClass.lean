/-
The class of a Gromov limit of discs on a compact Lagrangian.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothConvergence.Jets
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.ConnectingMap
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.TreeClass

/-!
# Classes add up in a Gromov limit

Smooth convergence in the two coordinates of the sphere gives continuous convergence of the maps,
and a compact manifold with the image of a compact manifold has short connecting paths.  So the
additivity of the class holds for discs that converge smoothly off the nodes to the components of
rooted data, collapse towards the parents and have small necks.

## Main results

* `Symplectic.GromovCompactness.RootedData.eventually_discClass_eq_of_tendstoSmoothlyOn`.
-/

open Filter Topology Set Metric JHolomorphic
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInvHomeomorph sphereInv_zero)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Symplectic.GromovCompactness

/-- About infinity the sphere is the plane about `0` in the inverted coordinate. -/
theorem nhds_infty_eq_map :
    𝓝 (OnePoint.infty : OnePoint ℂ) = map (fun z : ℂ => sphereInv (z : OnePoint ℂ)) (𝓝 0) := by
  have h := sphereInvHomeomorph.map_nhds_eq ((0 : ℂ) : OnePoint ℂ)
  rw [OnePoint.nhds_coe_eq, Filter.map_map] at h
  rw [← sphereInv_zero]
  exact h.symm

namespace RootedData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {D : RootedData M}

/-- Smooth convergence off the nodes in both coordinates is continuous convergence on the
domains off the nodes. -/
theorem tendsto_reparametrise {u : ℕ → ℂ → M} {ψ : D.vertex → ℕ → GL (Fin 2) ℂ}
    (hdisc : ∀ v, D.isDisc v → Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (z : OnePoint ℂ))
      (fun z : ℂ => D.comp v (z : OnePoint ℂ)) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ D.nodeSet v})
    (hsphere : ∀ v, ¬D.isDisc v → Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (z : OnePoint ℂ))
      (fun z : ℂ => D.comp v (z : OnePoint ℂ)) atTop {z : ℂ | (z : OnePoint ℂ) ∉ D.nodeSet v})
    (hinfty : ∀ v, ¬D.isDisc v → Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (sphereInv (z : OnePoint ℂ)))
      (fun z : ℂ => D.comp v (sphereInv (z : OnePoint ℂ))) atTop
      {z : ℂ | sphereInv (z : OnePoint ℂ) ∉ D.nodeSet v})
    (v : D.vertex) (x : OnePoint ℂ) (hx : x ∈ D.domAt v) (hx' : x ∉ D.nodeSet v) :
    Tendsto (fun q : ℕ × OnePoint ℂ => reparametrise (u q.1) (ψ v q.1) q.2)
      (atTop ×ˢ 𝓝[D.domAt v] x) (𝓝 (D.comp v x)) := by
  let := D.fintype
  have hfin : IsClosed (D.nodeSet v) := by
    refine ((((finite_range D.down).insert (D.up v))).subset ?_).isClosed
    rintro y (⟨-, rfl⟩ | ⟨c, -, -, rfl⟩)
    exacts [mem_insert _ _, mem_insert_of_mem _ (mem_range_self c)]
  by_cases hv : D.isDisc v
  · obtain ⟨z, hz, rfl⟩ := hx hv
    have h := (hdisc v hv).tendsto_prod (show z ∈ _ from ⟨hz, hx'⟩)
    rw [show 𝓝[{z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ D.nodeSet v}] z =
      𝓝[closedBall 0 1] z from nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
        ((hfin.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds hx'))] at h
    rw [show D.domAt v = OnePoint.some '' closedBall 0 1 by ext; simp [domAt, hv, closedDisc],
      ← OnePoint.isOpenEmbedding_coe.map_nhdsWithin_eq, prod_map_right, tendsto_map'_iff]
    exact h
  · rw [show D.domAt v = univ by ext; simp [domAt, hv], nhdsWithin_univ]
    induction x using OnePoint.rec with
    | infty =>
      have h0 : (0 : ℂ) ∈ {z : ℂ | sphereInv (z : OnePoint ℂ) ∉ D.nodeSet v} := by
        simpa using hx'
      have h := (hinfty v hv).tendsto_prod h0
      rw [show 𝓝[{z : ℂ | sphereInv (z : OnePoint ℂ) ∉ D.nodeSet v}] (0 : ℂ) = 𝓝 0 from
        nhdsWithin_eq_nhds.2 ((hfin.isOpen_compl.preimage
          (sphereInvHomeomorph.continuous.comp OnePoint.continuous_coe)).mem_nhds h0)] at h
      simp only [sphereInv_zero] at h
      rw [nhds_infty_eq_map, prod_map_right, tendsto_map'_iff]
      exact h
    | coe z =>
      have h := (hsphere v hv).tendsto_prod (show z ∈ _ from hx')
      rw [show 𝓝[{z : ℂ | (z : OnePoint ℂ) ∉ D.nodeSet v}] z = 𝓝 z from
        nhdsWithin_eq_nhds.2 ((hfin.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds hx')] at h
      rw [OnePoint.nhds_coe_eq, prod_map_right, tendsto_map'_iff]
      exact h

variable [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A holomorphic sphere is continuous. -/
theorem continuous_of_isSphere {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {S : OnePoint ℂ → M} (hS : IsSphere J S) : Continuous S := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    have h := (continuousOn_univ.1 hS.2.1.continuousOn).tendsto (0 : ℂ)
    simp only [sphereInv_zero] at h
    rw [ContinuousAt]
    nth_rewrite 1 [nhds_infty_eq_map]
    rw [tendsto_map'_iff]
    exact h
  | coe z =>
    rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff]
    exact (continuousOn_univ.1 hS.1.1.continuousOn).continuousAt

/-- **Classes add up** when discs with boundary on the image of a compact manifold converge to the
components of rooted data with collapsing changes of parameters and small necks. -/
theorem eventually_discClass_eq_of_tendstoSmoothlyOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y] [Nonempty Y] {i : Y → M}
    (hi : Continuous i) (hii : Function.Injective i) {D : RootedData M}
    {J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hd : ∀ v, D.isDisc v → IsDisc J' (range i) fun z : ℂ => D.comp v (z : OnePoint ℂ))
    (hs : ∀ v, ¬D.isDisc v → IsSphere J' (D.comp v)) {u : ℕ → ℂ → M}
    (hu : ∀ n, ContinuousOn (u n) (closedBall 0 1) ∧ MapsTo (u n) (sphere 0 1) (range i))
    {ψ : D.vertex → ℕ → GL (Fin 2) ℂ}
    (hauto : ∀ v, D.isDisc v → ∀ n, IsDiscAutomorphism (ψ v n))
    (hdisc : ∀ v, D.isDisc v → Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (z : OnePoint ℂ))
      (fun z : ℂ => D.comp v (z : OnePoint ℂ)) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ D.nodeSet v})
    (hsphere : ∀ v, ¬D.isDisc v → Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (z : OnePoint ℂ))
      (fun z : ℂ => D.comp v (z : OnePoint ℂ)) atTop {z : ℂ | (z : OnePoint ℂ) ∉ D.nodeSet v})
    (hinfty : ∀ v, ¬D.isDisc v → Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (sphereInv (z : OnePoint ℂ)))
      (fun z : ℂ => D.comp v (sphereInv (z : OnePoint ℂ))) atTop
      {z : ℂ | sphereInv (z : OnePoint ℂ) ∉ D.nodeSet v})
    (hcollapse : ∀ c, c ≠ D.root →
      CollapsesTo (fun n => (ψ (D.parent c) n)⁻¹ * ψ c n) atTop (D.up c) (D.down c))
    (hneck : ∀ c, c ≠ D.root → ∀ U ∈ 𝓝 (D.comp c (D.up c)), ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ closedBall (0 : ℂ) 1, (ψ (D.parent c) n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.down c) ε →
        (ψ c n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.up c) ε → u n z ∈ U) :
    ∀ᶠ n in atTop, discClass (range i) (u n) = D.toNodalDisc.homologyClass (range i) := by
  obtain ⟨V, hVo, hdiag, Γ, hΓ, h0, h1, hΓd, hΓL⟩ :=
    _root_.GromovCompactness.exists_connectingMap_range (E := E) (F := F) hi hii
  exact eventually_discClass_eq_homologyClass hVo hdiag hΓ h0 h1 hΓd hΓL
    (fun v hv => (hd v hv).1.1.continuousOn) (fun v hv => (hd v hv).2)
    (fun v hv => continuous_of_isSphere (hs v hv)) hu hauto
    (tendsto_reparametrise hdisc hsphere hinfty) hcollapse hneck

end RootedData

end Symplectic.GromovCompactness
