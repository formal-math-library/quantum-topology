/-
Disjoint simple closed curves in a Hausdorff space.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Simple closed curves

A closed curve `γ : ℝ → X` of period one that is injective on `[0, 1)` gives an injective map of the
circle `ℝ / ℤ`. Finitely many such curves with disjoint ranges in a Hausdorff space cover a disjoint
union of circles.

* `Function.Periodic.injective_lift`: the map of one circle.
* `exists_homeomorph_sigma_unitAddCircle`: the disjoint union.
-/

open Function Set Topology

variable {X : Type*}

/-- A simple closed curve gives an injective map of the circle. -/
theorem Function.Periodic.injective_lift {γ : ℝ → X} (hp : Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) : Injective (hp.lift : UnitAddCircle → X) := fun y z h => by
  obtain ⟨s, hs, rfl⟩ := AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) 0 ▸ mem_univ y
  obtain ⟨t, ht, rfl⟩ := AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) 0 ▸ mem_univ z
  rw [zero_add] at hs ht
  rw [hi hs ht h]

/-- **Disjoint simple closed curves.** The union of the ranges of finitely many disjoint simple
closed curves is the disjoint union of as many circles, each parametrised by its curve. -/
theorem exists_homeomorph_sigma_unitAddCircle [TopologicalSpace X] [T2Space X] {ι : Type*}
    [Finite ι] {γ : ι → ℝ → X} (hγ : ∀ i, Continuous (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (hi : ∀ i, InjOn (γ i) (Ico 0 1))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ V : (Σ _ : ι, UnitAddCircle) ≃ₜ ⋃ i, range (γ i), ∀ i (t : ℝ), (V ⟨i, t⟩ : X) = γ i t := by
  let f : (Σ _ : ι, UnitAddCircle) → X := fun p => (hp p.1).lift p.2
  have hf : Continuous f := continuous_sigma fun i =>
    show Continuous ((hp i).lift : UnitAddCircle → X) from (hγ i).quotient_liftOn' _
  have hinj : Injective f := by
    rintro ⟨i, y⟩ ⟨j, z⟩ h
    obtain rfl : i = j := by
      by_contra hij
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact disjoint_left.1 (hd hij) ⟨s, rfl⟩ ⟨t, h.symm⟩
    exact congrArg _ ((hp i).injective_lift (hi i) h)
  have hr : range f = ⋃ i, range (γ i) := by
    ext x
    simp only [mem_range, Sigma.exists, mem_iUnion, QuotientAddGroup.mk_surjective.exists]
    rfl
  exact ⟨(hf.isClosedEmbedding hinj).toHomeomorph.trans (.setCongr hr), fun i t => rfl⟩
