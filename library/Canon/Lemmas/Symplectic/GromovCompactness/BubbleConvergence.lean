/-
Discs reparametrised at the vertices of a tree of bubbles converge to its components.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.ComponentConvergence
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleComponent

/-!
# Convergence at the vertices of a tree of bubbles

Let the maps of a tree be readings of discs after transformations `G k`.  Then the discs after
`G k` and the parameter of a vertex converge in `C^∞` to the component off its nodes.

## Main results

* `BubbleTree.disc_convergence`, `BubbleTree.sphere_convergence`,
  `BubbleTree.sphere_convergence_infty`: the convergence.
-/

open Filter Topology Set Metric Matrix JHolomorphic
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInv_zero sphereInv_coe_of_ne)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ : ℝ} {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {m : ℝ} {ρ : ℝ}

namespace BubbleTree

variable (T : BubbleTree L e Ω J₀ ħ S v w m)

/-- The nodes of a vertex: the point towards the parent and those towards the children. -/
def nodePoints (i : T.vertex) : Set (OnePoint ℂ) :=
  insert (T.upNode i) ((fun z => sideChart (T.side i) • planePoint z) '' ↑(T.points i))

/-- The points towards the children are their nodes. -/
theorem image_downNode (i : T.vertex) :
    T.downNode '' {c | c ≠ T.root ∧ T.parentFn c = i} =
      (fun z => sideChart (T.side i) • planePoint z) '' ↑(T.points i) := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨T.attach c, T.attach_mem c i (T.parent_eq_some_iff.2 hc), by rw [downNode, hc.2]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, ⟨hc, hcz⟩, -⟩ := T.existsUnique_child i z hz
    refine ⟨c, T.parent_eq_some_iff.1 hc, ?_⟩
    rw [downNode, (T.parent_eq_some_iff.1 hc).2, hcz]

/-- Eventually a square of a vertex is carried into the given one. -/
theorem eventually_mapsTo_ball (hρ : 0 < ρ) (i : T.vertex) (R : ℝ) :
    ∀ᶠ k in atTop, MapsTo (affineMap (T.centre i k) (T.scale i k)) (closedBall 0 R) (ball 0 ρ) :=
  eventually_affine_mem_ball (T.tendsto_centre_scale i).1 (T.tendsto_centre_scale i).2 hρ 0 R

/-- Seen at a vertex the maps are eventually smooth near each point. -/
theorem exists_eventually_contMDiffOn (hρ : 0 < ρ)
    (hv : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v k) (ball 0 ρ ∩ S)) (i : T.vertex)
    (z : ℝ × ℝ) : ∃ N ∈ 𝓝 z, ∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
      (v k ∘ affineMap (T.centre i k) (T.scale i k)) (N ∩ T.side i) := by
  refine ⟨ball 0 (‖z‖ + 1), isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one _)), ?_⟩
  filter_upwards [T.eventually_mapsTo_ball hρ i (‖z‖ + 1),
    T.eventually_mem_side i (‖z‖ + 1)] with k hk hkS
  exact (hv k).comp contDiff_affineMap.contMDiff.contMDiffOn fun ζ hζ =>
    ⟨hk (ball_subset_closedBall hζ.1), (hkS ζ hζ.1).2 hζ.2⟩

variable {u : ℕ → ℂ → X} {G : ℕ → GL (Fin 2) ℂ}

/-- The reading at a vertex of a reparametrised disc. -/
theorem reading_eq (hf : ∀ k ζ, v k ζ = reparametrise (u k) (G k) (planePoint ζ)) (i : T.vertex)
    (k : ℕ) (z : ℝ × ℝ) :
    v k (affineMap (T.centre i k) (T.scale i k) z) =
      reparametrise (u k) (G k * T.param i k) (sideChart (T.side i) • planePoint z) := by
  have key : T.param i k • (sideChart (T.side i) • planePoint z) =
      planePoint (affineMap (T.centre i k) (T.scale i k) z) := by
    rw [param, mul_smul, ← sideChart_inv_smul _ (planePoint z), smul_inv_smul,
      planeFrame_smul_planePoint (T.scale_pos i k).ne']
  rw [hf k]
  simp only [reparametrise, mul_smul, key]

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **Convergence to a disc component** off its nodes. -/
theorem disc_convergence {T₀ T₁ : Set X} (htarget : FloerAnalysis.IsStripTarget (E := E) T₀ T₁ e)
    (hρ : 0 < ρ) (hv : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v k) (ball 0 ρ ∩ S))
    (hf : ∀ k ζ, v k ζ = reparametrise (u k) (G k) (planePoint ζ)) {i : T.vertex}
    (hi : T.side i = halfPlane) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun k (z : ℂ) => reparametrise (u k) (G k * T.param i k) (z : OnePoint ℂ))
      (fun z : ℂ => T.component i (z : OnePoint ℂ)) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ T.nodePoints i} := by
  have hol := (T.limit_spec htarget.isClosedEmbedding.isInducing i).1
  have hsm := T.exists_eventually_contMDiffOn hρ hv i
  have hconv := T.tendsto i
  simp only [hi] at hol hsm hconv
  have hd := hconv.disc htarget (f := fun k x => reparametrise (u k) (G k * T.param i k) x)
    (T.points i).finite_toSet.isClosed.isOpen_compl
    (hol.contMDiffOn.mono (inter_subset_inter_left _ (subset_univ _)))
    (fun z _ => hsm z) (fun k z _ => by
      rw [Function.comp_apply, T.reading_eq hf, hi, sideChart_halfPlane]) (T.value i)
  rw [← T.component_halfPlane hi] at hd
  convert hd using 1
  ext z
  simp only [mem_ofPred_eq, nodePoints, mem_insert_iff, mem_image, T.upNode_halfPlane hi, hi,
    sideChart_halfPlane, OnePoint.coe_eq_coe, not_or, not_exists, not_and]
  refine and_congr_right fun _ => ⟨fun ⟨h1, hB⟩ => ⟨h1, fun hmem => hB _ hmem
    (cayleyGL_smul_planePoint_mobiusMap h1)⟩, fun ⟨h1, hB⟩ => ⟨h1, fun b hb he => hB ?_⟩⟩
  rw [← cayleyGL_smul_planePoint_mobiusMap h1, planePoint, planePoint, smul_left_cancel_iff,
    OnePoint.coe_eq_coe] at he
  exact Complex.equivRealProdCLM.symm.injective he ▸ hb

/-- **Convergence to a sphere component** off its nodes, in the coordinate `z`. -/
theorem sphere_convergence {T₀ T₁ : Set X}
    (htarget : FloerAnalysis.IsStripTarget (E := E) T₀ T₁ e)
    (hρ : 0 < ρ) (hv : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v k) (ball 0 ρ ∩ S))
    (hf : ∀ k ζ, v k ζ = reparametrise (u k) (G k) (planePoint ζ)) {i : T.vertex}
    (hi : T.side i = univ) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun k (z : ℂ) => reparametrise (u k) (G k * T.param i k) (z : OnePoint ℂ))
      (fun z : ℂ => T.component i (z : OnePoint ℂ)) atTop
      {z : ℂ | (z : OnePoint ℂ) ∉ T.nodePoints i} := by
  have hol := (T.limit_spec htarget.isClosedEmbedding.isInducing i).1
  have hsm := T.exists_eventually_contMDiffOn hρ hv i
  have hconv := T.tendsto i
  simp only [hi, inter_univ] at hol hsm hconv
  have hd := hconv.sphere htarget (f := fun k x => reparametrise (u k) (G k * T.param i k) x)
    (T.points i).finite_toSet.isClosed.isOpen_compl
    (hol.contMDiffOn.mono fun z _ => ⟨mem_univ z, mem_univ z⟩)
    (fun z _ => hsm z) (fun k z => by
      rw [Function.comp_apply, T.reading_eq hf, hi, sideChart_univ, one_smul]) (T.value i)
  rw [← T.component_univ hi] at hd
  convert hd using 1
  ext z
  simp only [mem_ofPred_eq, nodePoints, mem_insert_iff, mem_image, upNode, hi, sideChart_univ,
    one_smul, OnePoint.coe_ne_infty, false_or, mem_preimage, mem_compl_iff, not_exists, not_and]
  refine ⟨fun hB hmem => hB _ hmem ?_, fun hB b hb he => hB ?_⟩
  · rw [planePoint, ContinuousLinearEquiv.symm_apply_apply]
  · rw [planePoint, OnePoint.coe_eq_coe] at he
    rw [← he, ContinuousLinearEquiv.apply_symm_apply]
    exact hb

/-- **Convergence to a sphere component** off its nodes, in the coordinate `1 / z`. -/
theorem sphere_convergence_infty {T₀ T₁ : Set X}
    (htarget : FloerAnalysis.IsStripTarget (E := E) T₀ T₁ e)
    (hρ : 0 < ρ) (hv : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v k) (ball 0 ρ ∩ S))
    (hf : ∀ k ζ, v k ζ = reparametrise (u k) (G k) (planePoint ζ)) {i : T.vertex}
    (hi : T.side i = univ) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
      (fun k (z : ℂ) => reparametrise (u k) (G k * T.param i k) (sphereInv (z : OnePoint ℂ)))
      (fun z : ℂ => T.component i (sphereInv (z : OnePoint ℂ))) atTop
      {z : ℂ | sphereInv (z : OnePoint ℂ) ∉ T.nodePoints i} := by
  have hol := (T.limit_spec htarget.isClosedEmbedding.isInducing i).1
  have hsm := T.exists_eventually_contMDiffOn hρ hv i
  have hconv := T.tendsto i
  simp only [hi, inter_univ] at hol hsm hconv
  have hd := hconv.sphere_infty htarget
    (f := fun k x => reparametrise (u k) (G k * T.param i k) x)
    (T.points i).finite_toSet.isClosed.isOpen_compl
    (hol.contMDiffOn.mono fun z _ => ⟨mem_univ z, mem_univ z⟩)
    (fun z _ => hsm z) (fun k z => by
      rw [Function.comp_apply, T.reading_eq hf, hi, sideChart_univ, one_smul]) (T.value i)
  rw [← T.component_univ hi] at hd
  convert hd using 1
  ext z
  simp only [mem_ofPred_eq, nodePoints, mem_insert_iff, mem_image, upNode, hi, sideChart_univ,
    one_smul, mem_compl_iff, Finset.mem_coe, not_or, not_exists, not_and]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sphereInv_zero]
  rw [sphereInv_coe_of_ne hz]
  refine ⟨fun ⟨_, hB⟩ => ⟨hz, fun hmem => hB _ hmem ?_⟩,
    fun ⟨_, hB⟩ => ⟨OnePoint.coe_ne_infty _, fun b hb he => hB ?_⟩⟩
  · rw [planePoint, ContinuousLinearEquiv.symm_apply_apply]
  · rw [planePoint, OnePoint.coe_eq_coe] at he
    rw [← he, ContinuousLinearEquiv.apply_symm_apply]
    exact hb

end BubbleTree

end Symplectic.GromovCompactness
