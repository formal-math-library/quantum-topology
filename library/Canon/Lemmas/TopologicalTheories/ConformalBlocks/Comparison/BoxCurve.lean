/-
The fusion rule with the box for the vacua of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxVacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Spheres.Vacua

/-!
# The fusion rule with the box on pointed curves

## Main results

* `FarTopology.ConformalBlocks.finrank_vacua_of_points_box`: three marked points in genus zero,
  one of which is labelled by the box.
* `FarTopology.ConformalBlocks.finrank_vacua_markedSphere_box`: the marked sphere.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB CFT Function Module
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

variable {n K : ℕ} (hN : 2 ≤ n + 2) {S : MarkedSurface} {m : ℕ}

/-- **Three marked points in genus zero, one labelled by the box.**  The vacua form a line when
the dual of the weight at the second is the weight at the first plus a weight of the vector
representation, and vanish otherwise. -/
theorem finrank_vacua_of_points_box (c : PointedCurve S m) (l : S.points → Weight (n + 2) K)
    [ConnectedSpace c.complexStructure.Curve] (h : Surface.IsOfType c.complexStructure.Curve 0 0 0)
    (p q r : S.points) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : ∀ z : S.points, z = p ∨ z = q ∨ z = r) (hr : (l r).1 = boxShift (n + 2) 0)
    [Decidable (∃ k, dualWeight (l q).1 = (l p).1 + boxShift (n + 2) k)] :
    finrank ℂ (vacua hN c l) =
      if ∃ k, dualWeight (l q).1 = (l p).1 + boxShift (n + 2) k then 1 else 0 := by
  rw [finrank_vacua_eq_keepPoints hN c l p]
  generalize hc : c.keepPoints _ _ = c₀
  have : ConnectedSpace c₀.complexStructure.Curve := by subst hc; assumption
  have hX : RiemannSurface.holomorphicOneForms c₀.complexStructure.Curve = ⊥ := by
    subst hc
    exact c.complexStructure.holomorphicOneForms_eq_bot_of_isOfType h
  let f : Option (Option Unit) → PointIndex S 0 := fun o =>
    o.elim (Sum.inl p) fun o' => o'.elim (Sum.inl q) fun _ => Sum.inl r
  have hf : Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (_ | (_ | _)) (_ | (_ | _)) h' <;> simp_all [f]
    · rintro (z | k)
      · rcases hp z with rfl | rfl | rfl
        exacts [⟨none, rfl⟩, ⟨some none, rfl⟩, ⟨some (some ()), rfl⟩]
      · exact k.elim0
  let e := Equiv.ofBijective f hf
  have : Nonempty (PointIndex S 0) := ⟨Sum.inl p⟩
  let := Classical.decEq (PointIndex S 0)
  rw [vacua_eq_slVacua hN c₀ l]
  obtain ⟨E, -⟩ := exists_slVacua_equiv_reindex hN e c₀.insertion (pointWeight hN l)
  rw [← E.finrank_eq]
  exact (finrank_slVacua_box hN hX (c₀.insertion.reindex e) (fun k => pointWeight hN l (e k))
    hr).trans (if_congr Iff.rfl rfl rfl)

variable {P : Finset (BordismB.ClosedOrientedManifold.sphere 2).carrier}
  {R : ∀ x : P, Module.RaySpace
    (TangentSpace (𝓡 2) (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier))}

open Classical in
/-- **The marked sphere with three points**, one of which is labelled by the box. -/
theorem finrank_vacua_markedSphere_box (l : P → LevelLabel hN K) (x y z : P) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (h : ∀ w : P, w = x ∨ w = y ∨ w = z)
    (hz : (l z).weight.1 = boxShift (n + 2) 0)
    (c : PointedCurve (MarkedSurface.markedSphere P R) m) :
    finrank ℂ (vacua hN c fun w => (l w).weight) =
      if ∃ k, dualWeight (l y).weight.1 = (l x).weight.1 + boxShift (n + 2) k then 1 else 0 := by
  have := connectedSpace_markedSphere c
  exact finrank_vacua_of_points_box hN c (fun w => (l w).weight) (isOfType_markedSphere c) x y z
    hxy hxz hyz h hz

end FarTopology.ConformalBlocks

end
