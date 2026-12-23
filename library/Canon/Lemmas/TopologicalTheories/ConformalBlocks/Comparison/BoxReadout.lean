/-
The pants with a box in a vacua modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaModularFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereHom
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Evaluation

/-!
# The pants with a box

## Main results

* `FarTopology.ConformalBlocks.IsVacuaModularFunctor.finrank_pants_box`: the standard sphere with
  three points, the middle one labelled by the box.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB BordismB.MarkedSurface CFT Function Module
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

variable {n K : ℕ} {hN : 2 ≤ n + 2}

open Classical in
/-- **The pants with a box**: a line when the dual of the last label is the first plus a weight of
the vector representation, and zero otherwise. -/
theorem IsVacuaModularFunctor.finrank_pants_box
    {W : BordismB.ModularFunctor (LevelLabel hN K)} (hW : IsVacuaModularFunctor W)
    (d β z : LevelLabel hN K) (hβ : β.weight.1 = boxShift (n + 2) 0) :
    finrank ℂ (W.obj (standardLabeled ![d, β, z])) =
      if ∃ k, dualWeight z.weight.1 = d.weight.1 + boxShift (n + 2) k then 1 else 0 := by
  obtain ⟨e, -⟩ := hW
  let L := labelWeight (standardLabeled ![d, β, z])
  let c : PointedCurve (standardLabeled ![d, β, z]).toMarkedSurface 0 := standardCurve 3
  have hval := bijective_vacuumValue hN L c
  rw [((e (standardLabeled ![d, β, z])).trans (LinearEquiv.ofBijective _ hval)).finrank_eq]
  have hw : ∀ j, L (standardNumbering 3 j) = (![d, β, z] j).weight := fun j =>
    congrArg LevelLabel.weight (standardLabeled_label ![d, β, z] j)
  have : ConnectedSpace c.complexStructure.Curve :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← finrank_eq_rank]) _ zero_le_one)
  have h := finrank_vacua_of_points_box hN c L
    (Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))
    (standardNumbering 3 0) (standardNumbering 3 2) (standardNumbering 3 1)
    ((standardNumbering 3).injective.ne (by decide))
    ((standardNumbering 3).injective.ne (by decide))
    ((standardNumbering 3).injective.ne (by decide))
    (fun x => by
      obtain ⟨j, rfl⟩ := (standardNumbering 3).surjective x
      fin_cases j
      exacts [Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)])
    (by rw [hw]; exact hβ)
  rw [h, hw, hw]
  exact if_congr Iff.rfl rfl rfl

end FarTopology.ConformalBlocks

end
