/-
The direction map carried to the result of a surgery.
-/
import Canon.Lemmas.Manifold.Propagator.DirectionForm
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.Regluing
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PairPush
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PushDirection

/-!
# The direction map on the result of a surgery

At the images of pairs of points off the cores the carried direction map is smooth where the map
is, its solid angle is the carried solid angle, and its linearisation along the diagonal inverts
the carried framing.

## Main results

* `Manifold3.ParallelGluing.contMDiffAt_pushDirection`,
  `Manifold3.ParallelGluing.pullback_directionAngle_pushDirection`,
  `Manifold3.ParallelGluing.mfderiv_pushDirection`: the carried map.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN) (H : M × M → E₃)

variable {H} {e : E₃ → M} {r : ℝ}

/-- The carried map is smooth at the image of a pair at which the map is. -/
theorem contMDiffAt_pushDirection {p : M × M} (hp : p ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ)
    (hH : ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ H p) :
    ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ (G.pushDirection e r H) (Prod.map G.map G.map p) := by
  have hl := G.isLocalDiffeomorphAt_prodMap_map hp
  set g := hl.localInverse
  have hgp : g (Prod.map G.map G.map p) = p :=
    hl.localInverse_left_inv hl.localInverse_mem_target
  have hgs : ContMDiffAt I₂ I₂ ∞ g (Prod.map G.map G.map p) :=
    hl.localInverse_contMDiffOn.contMDiffAt (g.open_source.mem_nhds hl.localInverse_mem_source)
  refine (ContMDiffAt.comp (g := H) (f := g) (Prod.map G.map G.map p) (hgp.symm ▸ hH)
    hgs).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ z in 𝓝 (Prod.map G.map G.map p), g z ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ :=
    hgs.continuousAt.preimage_mem_nhds (hgp.symm ▸
      (G.isClosed_cores.isOpen_compl.prod G.isClosed_cores.isOpen_compl).mem_nhds hp)
  filter_upwards [h1, g.open_source.mem_nhds hl.localInverse_mem_source] with z hz hzs
  conv_lhs => rw [← hl.localInverse_right_inv hzs]
  exact G.pushDirection_map e r H hz.1 hz.2

/-- The solid angle of the carried map pulls back to the solid angle. -/
theorem pullback_directionAngle_pushDirection {p : M × M}
    (hp : p ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ) (hH : ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ H p) :
    pullback I₂ I₂ (Prod.map G.map G.map) (directionAngle I₂ (G.pushDirection e r H)) p =
      directionAngle I₂ H p := by
  rw [pullback_directionAngle_apply
    ((G.contMDiffAt_pushDirection hp hH).mdifferentiableAt (by simp))
    ((G.contMDiffAt_prodMap_map hp).mdifferentiableAt (by simp))]
  exact directionAngle_congr (eventually_of_mem
    ((G.isClosed_cores.isOpen_compl.prod G.isClosed_cores.isOpen_compl).mem_nhds hp)
    fun z hz => G.pushDirection_map e r H hz.1 hz.2)

/-- The linearisation along the diagonal of the carried map inverts the carried framing. -/
theorem mfderiv_pushDirection {x : M} (hx : x ∉ coresOn κ I)
    (hH : ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ H (x, x))
    {σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hd : ∀ v : E₃, mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => H (x, y)) x (σ x v) = v) (v : E₃) :
    mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun z => G.pushDirection e r H (G.map x, z)) (G.map x)
      (G.pushFraming σ (G.map x) v) = v := by
  have hι : ContMDiffAt (𝓡 3) I₂ ∞ (fun z : N => (G.map x, z)) (G.map x) :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₃) (fun z => G.pushDirection e r H (G.map x, z))
      (G.map x) :=
    ((G.contMDiffAt_pushDirection (p := (x, x)) ⟨hx, hx⟩ hH).comp (G.map x) hι).mdifferentiableAt
      (by simp)
  have hc := mfderiv_comp x hs ((G.contMDiffAt_map hx).mdifferentiableAt (by simp))
  have hev : (fun z => G.pushDirection e r H (G.map x, z)) ∘ G.map =ᶠ[𝓝 x] fun y => H (x, y) :=
    eventually_of_mem (G.isClosed_cores.isOpen_compl.mem_nhds hx) fun y hy =>
      G.pushDirection_map e r H hx hy
  rw [hev.mfderiv_eq] at hc
  refine Eq.trans (congrArg _ (G.pushFraming_map σ hx v)) ?_
  exact ((congrArg (fun A : E₃ →L[ℝ] E₃ => A (σ x v)) hc).symm.trans (hd v) :)

end Manifold3.ParallelGluing

end
