/-
The rigidity of diffeomorphisms that keep one.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Invariance
import Canon.Lemmas.StableMappingClass.Recon.Structures.Normalise

/-!
# Rigidity of diffeomorphisms keeping a complex structure

A diffeomorphism preserving orientation and a normalised metric is holomorphic for its complex
structure: if it is the identity near a point of a connected surface it is the identity.

## Main results

* `StableMappingClass.Recon.eq_of_normalise_pullbackField_eq`: the rigidity.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  {o : Manifold.Orientation (𝓡 2) X}

/-- **A diffeomorphism preserving orientation and a normalised metric is rigid**: on a connected
surface it is the identity if it is so near one point. -/
theorem eq_of_normalise_pullbackField_eq [T2Space X] [PreconnectedSpace X] {g₀ g : MetricField X}
    (hg₀ : ∀ x, 0 < formDet (g₀ x)) (hg : IsMetric g) (f : X ≃ₜ X)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (ho : o.Preserves o f)
    (hfg : normalise g₀ (pullbackField f g) = g) {x₀ : X} (hx₀ : ∀ᶠ x in 𝓝 x₀, f x = x) (x : X) :
    f x = x := by
  have hmd : ∀ y, MDifferentiableAt (𝓡 2) (𝓡 2) f y := fun y => hf.mdifferentiableAt (by simp)
  have hgd : ∀ y, 0 < formDet (g y) := fun y =>
    formDet_pos (hg.symm 0 trivial y) (hg.pos 0 trivial y)
  have hsm : ∀ y, ∃ c > (0 : ℝ), g y = c • pullbackField f g y := fun y => by
    refine ⟨_, Real.sqrt_pos.2 (div_pos (hg₀ y) ?_), (congrFun hfg y).symm⟩
    change 0 < formDet ((g (f y)).bilinearComp (planeDeriv f y) (planeDeriv f y))
    refine formDet_pos (fun u v => hg.symm 0 trivial _ _ _) fun u hu => ?_
    refine hg.pos 0 trivial _ _ fun h0 => hu ?_
    obtain ⟨A, hA, -⟩ := ho y
    exact A.injective (((hA u).trans h0).trans (map_zero A).symm)
  have hF := (IsConformal.mk (g := g) (g' := g) (hf.of_le (by simp)) ho hsm).mdifferentiable
    (hg := hg) (hg' := hg)
  have hconn : PreconnectedSpace (IsothermalSurface o hg) := ‹PreconnectedSpace X›
  exact congrArg (toIsothermal o hg).symm (Moduli.apply_eq_of_eventuallyEq (g := id) hF
    mdifferentiable_id (x₀ := toIsothermal o hg x₀) hx₀ (x := toIsothermal o hg x)
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial))

end StableMappingClass.Recon
