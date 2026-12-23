/-
Retracting levels of the resolutions of a transverse pair in the universal cover.
-/
import Canon.Lemmas.Topology.Grid.Flow
import Canon.Manifold3.ThurstonNorm.Proofs.CoverLift
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingLine

/-!
# Levels of the resolutions

Let a transverse pair be lifted to a simply connected cover. If no line over a corner is a circle
and the levels of the height of weights one and one retract, then along a flow that moves both
coordinates up so do the levels of the height of all positive weights.

## Main results

* `Circle.IsTransversePair.isRetractOf_level_of_one_one`
-/

open scoped Topology Manifold ContDiff Real
open Set Topology

universe u

namespace Circle

open Topology.Grid

/-- **All levels retract when those of weights one and one do.** -/
theorem IsTransversePair.isRetractOf_level_of_one_one {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {f g : C(N, Circle)}
    (h : IsTransversePair f g) {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [SecondCountableTopology X] [T2Space X] [NormalSpace X]
    {π' : X → N} (hπ : IsCoveringMap π') (τ : C(X, ℝ × ℝ))
    (hf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
    (hg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x))
    (hcirc : ∀ z x, τ x = corner z →
      ¬ Nonempty (connectedComponentIn (τ ⁻¹' {τ x}) x ≃ₜ Circle))
    {Φ : Flow ℝ X} {δ α : ℝ} (hα : 0 < α) (hfst : ∀ x, IsRising δ α fun s => (τ (Φ s x)).1)
    (hsnd : ∀ x, IsRising δ α fun s => (τ (Φ s x)).2) {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2)
    (hwδ : w < δ) (h11 : ∀ c : ℤ, {x | heightFn τ hw hw' 1 1 x = c + 1 / 2}.IsRetractOf univ)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {t : ℝ} {c : ℤ}
    (ht : t ∈ Ioo ((c : ℝ) - 1 + (p + q) / 2) (c + (p + q) / 2)) :
    {x | heightFn τ hw hw' p q x = t}.IsRetractOf univ := by
  have hstair : ∀ c : ℤ, (staircase τ 1 1 c).IsRetractOf univ := fun c =>
    (isRetractOf_level_iff_isRetractOf_staircase hα hfst hsnd hw hw' hwδ one_pos one_pos
      (t := c + 1 / 2) (c := c) ⟨by push_cast; linarith, by push_cast; linarith⟩).1 (h11 c)
  have hend : HasRetractingEnds τ := hasRetractingEnds_of_isRetractOf_staircase
    (h.isRegular_lift hπ.isLocalHomeomorph τ hf hg)
    (fun z x hx => h.tietzeExtension_line hπ.isLocalHomeomorph τ hf hg hx (hcirc z x hx)) hstair
  have := (h.isRegular_lift hπ.isLocalHomeomorph τ hf hg).locallyConnectedSpace_square
  exact (isRetractOf_level_iff_isRetractOf_staircase hα hfst hsnd hw hw' hwδ hp hq ht).2
    (hend.isRetractOf_staircase hp hq)

end Circle
