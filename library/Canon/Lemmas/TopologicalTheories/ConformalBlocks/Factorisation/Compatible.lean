/-
Tensors on a curve which agree with a tensor on a curve glued from it.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing

/-!
# Compatible tensors

The values of a sewn section are asked for tensors of the surface which is glued that agree,
away from the two points, with a tensor of the glued surface.  Every tensor of the glued surface
has such tensors.

## Main results

* `FarTopology.ConformalBlocks.exists_compatible_tensor`: the tensors exist.
-/

noncomputable section

open scoped Manifold
open BordismB CFT

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- **Every tensor of the glued surface has compatible tensors**: vectors at the points of the
surface which is glued, one family for each label, which at the other marked points and at the
further points are those given. -/
theorem exists_compatible_tensor (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K)
    (u' : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i)) :
    ∃ u : ∀ μ i, slModule hN
        (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i),
      (∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
        moduleCast hN
          (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
          (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u μ (Sum.inl x)) =
            u' (Sum.inl y)) ∧
      ∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k) := by
  classical
  let pick : ∀ μ (x : S.points), slModule hN (G.label l μ x).weight := fun μ x =>
    if h : ∃ y : S'.points, G.collapse y = x then
      (moduleCast hN
        (congrArg LevelLabel.weight (G.label_collapse l μ h.choose x h.choose_spec))).symm
        (u' (Sum.inl h.choose))
    else 0
  refine ⟨fun μ i =>
    match i with
    | Sum.inl x => pick μ x
    | Sum.inr k => u' (Sum.inr k), fun μ y x hx => ?_, fun μ k => rfl⟩
  have h : ∃ y' : S'.points, G.collapse y' = x := ⟨y, hx⟩
  have hy : h.choose = y := Subtype.ext <| G.bijOn_collapse.injOn
    ((G.mem_points_iff _).1 h.choose.2).1 ((G.mem_points_iff _).1 y.2).1
    (h.choose_spec.trans hx.symm)
  have key : ∀ (z : S'.points) (hz : G.collapse z = x), z = y →
      moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
        (congrArg LevelLabel.weight (G.label_collapse l μ y x hx))
        ((moduleCast hN (congrArg LevelLabel.weight (G.label_collapse l μ z x hz))).symm
          (u' (Sum.inl z))) = u' (Sum.inl y) := by
    rintro z hz rfl
    exact LinearEquiv.apply_symm_apply _ _
  simp only [pick, dif_pos h]
  exact key _ h.choose_spec hy

end FarTopology.ConformalBlocks

end
