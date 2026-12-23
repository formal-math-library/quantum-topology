import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Scaffold

/-!
# The scaffold of a ball

A connected side in which spheres bound balls and whose edge has a sphere is a ball, so it has a
scaffold without cores and with empty sheet.

## Main results

* `Canon.Sutured.exists_scaffold_of_sphere`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A connected side in which spheres bound balls and whose edge has a sphere has a scaffold
without cores, with sheet map minus one. -/
theorem exists_scaffold_of_sphere (hh : Chartwise.IsCompactSide h)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < h x}) (hc : IsConnected {x | 0 ≤ h x}) {x₀ : N}
    (hx₀ : h x₀ = 0) (hsph : Nonempty (connectedComponentIn {x | h x = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ S : Scaffold h, S.card = 0 ∧ ∀ x, S.disc x = -1 := by
  obtain ⟨e⟩ := hh.nonempty_homeomorph_closedBall hb hx₀ hsph
  rw [hc.isPreconnected.connectedComponentIn (show x₀ ∈ {x | 0 ≤ h x} from hx₀.ge)] at e
  have hS := hh.isSimplyConnected_pos_of_homeomorph e
  have hne : ((-1 : ℂ) : ℂ) ≠ 1 := by norm_num
  have hsheet : ∀ x, x ∉ sheetOf h (fun i : Fin 0 => i.elim0) (fun _ => (-1 : ℂ)) :=
    fun x hx => hne hx.2
  refine ⟨{
    card := 0
    core := fun i => i.elim0
    disc := fun _ => -1
    isStage := fun i => i.elim0
    disjoint := fun i => i.elim0
    core_transverse := fun i => i.elim0
    mouth := fun i => i.elim0
    finger := fun i => i.elim0
    discsRetreat := fun i => i.elim0
    contMDiff := contMDiff_const
    norm_eq_one := fun x _ => by simp
    regular := fun x hx => absurd hx (hsheet x)
    transverse_edge := fun x hx => absurd hx (hsheet x)
    transverse_core := fun i => i.elim0
    transverse_mouth := fun i => i.elim0
    isDisc := fun x hx => absurd hx (hsheet x)
    simplyConnected := fun x hx => ?_
    isPreconnected_collar := fun i => i.elim0
    isPreconnected_bottom := fun x hx => absurd hx (hsheet x)
    essential := fun x hx => absurd hx (hsheet x) }, rfl, fun _ => rfl⟩
  have heq : regionsOf h (fun i : Fin 0 => i.elim0) (fun _ => (-1 : ℂ)) = {x | 0 < h x} :=
    Set.ext fun y => ⟨fun hy => hy.1, fun hy => ⟨hy, fun i => i.elim0, hne⟩⟩
  rw [heq] at hx ⊢
  rw [hS.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx]
  exact hS

end Canon.Sutured

end
