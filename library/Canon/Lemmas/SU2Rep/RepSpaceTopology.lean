/-
The topology of the representation space: the quotient map is continuous and open, the space is
Hausdorff, and second countable for a countable group.
-/
import Canon.Lemmas.SU2Rep.HomSpace
import Canon.Lemmas.SU2Rep.HomTopology

/-!
# The topology of the `SU(2)`-representation space

The representation space `SU2Rep.RepSpace Γ` carries the quotient of the topology of pointwise
convergence `SU2Rep.homTopology Γ` on the representations.

* `SU2Rep.continuous_repSpaceMk`, `SU2Rep.isOpenMap_repSpaceMk`: the map that sends a
  representation to its class is continuous and open.
* `SU2Rep.t2Space_repSpace`: the representation space is Hausdorff.
* `SU2Rep.secondCountableTopology_repSpace`: it is second countable when `Γ` is countable.
* `SU2Rep.continuousOn_of_entries`: a family of representations whose matrix entries are
  continuous is continuous for pointwise convergence.
-/

open Matrix Topology

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

attribute [local instance] homTopology

/-- The map that sends a representation to its class is continuous. -/
theorem continuous_repSpaceMk :
    Continuous (RepSpace.mk : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → RepSpace Γ) :=
  continuous_coinduced_rng

/-- The map that sends a representation to its class is open. -/
theorem isOpenMap_repSpaceMk :
    IsOpenMap (RepSpace.mk : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → RepSpace Γ) :=
  isOpenMap_quotient_mk isInducing_homTopology (conjSetoid Γ) fun _ _ => Iff.rfl

/-- The representation space is Hausdorff. -/
theorem t2Space_repSpace : T2Space (RepSpace Γ) :=
  t2Space_quotient isInducing_homTopology (conjSetoid Γ) fun _ _ => Iff.rfl

/-- The group `SU(2)` is second countable. -/
theorem secondCountableTopology_su2 :
    SecondCountableTopology (specialUnitaryGroup (Fin 2) ℂ) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact IsInducing.subtypeVal.secondCountableTopology

/-- The representations of a countable group form a second countable space. -/
theorem secondCountableTopology_hom [Countable Γ] :
    SecondCountableTopology (Γ →* specialUnitaryGroup (Fin 2) ℂ) := by
  have := secondCountableTopology_su2
  exact isInducing_homTopology.secondCountableTopology

/-- The representation space of a countable group is second countable. -/
theorem secondCountableTopology_repSpace [Countable Γ] :
    SecondCountableTopology (RepSpace Γ) := by
  have := secondCountableTopology_hom (Γ := Γ)
  exact TopologicalSpace.Quotient.secondCountableTopology
    (isOpenMap_quotient_mk isInducing_homTopology (conjSetoid Γ) fun _ _ => Iff.rfl)

/-- A family of representations whose matrix entries are continuous on a set is continuous on
it for the topology of pointwise convergence. -/
theorem continuousOn_of_entries {X : Type*} [TopologicalSpace X]
    {ρ : X → Γ →* specialUnitaryGroup (Fin 2) ℂ} {S : Set X}
    (h : ∀ (γ : Γ) (p q : Fin 2), ContinuousOn (fun x => (ρ x γ).1 p q) S) :
    ContinuousOn ρ S := by
  rw [isInducing_homTopology.continuousOn_iff]
  refine continuousOn_pi.2 fun γ => ?_
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => h γ p q

/-- Evaluation at an element of the group is continuous on the representations. -/
theorem continuous_hom_apply (γ : Γ) :
    Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ρ γ :=
  continuous_eval isInducing_homTopology γ

end SU2Rep
