/-
The vectors normal to the representations that extend to a handlebody, at abelian representations.
-/
import Canon.Lemmas.Walker.Frames.Form
import Canon.Lemmas.Walker.Frames.Normal

/-!
# Normal vectors of a handlebody

The vectors normal to the representations of a surface group that extend to a handlebody are the
crossed homomorphisms that extend to it.  This is the case without isotopy of
`ComparisonTheorems.Walker.exists_normalMap`, with an explicit description.

## Main results

* `ComparisonTheorems.Walker.normalVectors_univ`: all representations of a free group.
* `ComparisonTheorems.Walker.normalVectors_movedRestrictions_id`: those that extend to a handlebody.
-/

open Matrix Set SU2Rep

noncomputable section

namespace ComparisonTheorems.Walker

variable {ι F Γ G : Type*} [Fintype ι] [Group F] [Group Γ] [Group G]

/-- Every crossed homomorphism of a free group is a normal vector of the set of all its
representations. -/
theorem normalVectors_univ (x : FreeGroupBasis ι G) (χ : G →* Circle) :
    normalVectors univ χ = {z | IsCrossed χ z} := by
  refine Subset.antisymm (fun z hz => isCrossed_of_mem_normalVectors hz) fun z hz => ?_
  obtain ⟨σ, Y, h0, hY, hYx⟩ := exists_hasVelocity_basis x (abelianRep χ)
    (Z := fun i => su2Mat 0 (z (x i)).re (z (x i)).im) fun i => su2Mat_mem _ _ _
  refine ⟨σ, Y, fun t => mem_univ _, h0, hY, congrFun ?_⟩
  refine isCrossed_ext x hz (hY.isCrossed h0) fun i => ?_
  simp [hYx, su2Mat]

/-- The normal vectors of the representations that extend to a handlebody are the crossed
homomorphisms that do. -/
theorem normalVectors_movedRestrictions_id {p : F →* Γ}
    (hp : Function.Surjective p) {j : Γ →* G} (hj : Function.Surjective j)
    (x : FreeGroupBasis ι G) (χ : G →* Circle) :
    normalVectors (movedRestrictions p j id) (χ.comp (j.comp p)) =
      (fun z => z ∘ j.comp p) '' {z | IsCrossed χ z} := by
  rw [← normalVectors_univ x, ← normalVectors_image_comp (p := j.comp p) (hj.comp hp)]
  congr 1
  ext ρ
  simp [movedRestrictions, MonoidHom.comp_assoc, eq_comm]

end ComparisonTheorems.Walker
