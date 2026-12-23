/-
The values of the class of the group of a class of a space on the models of homomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SimplicialClasses

/-!
# The values of the class of a group on models

A homomorphism of groups covered by a map of models pulls the class of the group of a class of
the space back to the class pulled back to the smaller model.  So whether it vanishes along the
homomorphism is read on the model.

## Main results

* `StableMappingClass.Recon.cohomologyMap_map_groupClass`: the pull-back.
* `StableMappingClass.Recon.map_groupClass_eq_zero`,
  `StableMappingClass.Recon.map_groupClass_ne_zero`: vanishing is read on the model.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology DirectSum
open StableMappingClass.Classifying

noncomputable section

namespace StableMappingClass.Recon

variable {G G' : Type} [Group G] [Group G'] {X X' : SSet.{0}} {f : X ⟶ barSSet G}
  {f' : X' ⟶ barSSet G'} {Y : Type} [TopologicalSpace Y]

/-- Along a homomorphism covered by a map of models, the class of the group becomes the class
pulled back to the model. -/
theorem cohomologyMap_map_groupClass (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (v : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) {φ : G' →* G} {h : X' ⟶ X} {n : ℕ}
    (hh : ∀ a, cohomologyMap ℂ (h ≫ f) n a = cohomologyMap ℂ (f' ≫ barMap φ) n a)
    (ω : ComplexCohomology Y) :
    cohomologyMap ℂ f' n (barClass G' ℂ n (groupCohomology.map (A := Rep.trivial ℂ G ℂ)
        (B := Rep.trivial ℂ G' ℂ) φ (𝟙 _) n (groupClass hf v n ω))) =
      cohomologyMap ℂ (h ≫ v) n (simplicialClass n ω) := by
  rw [← cohomologyMap_barClass, ← cohomologyMap_comp, ← hh, cohomologyMap_comp, cohomologyMap_comp,
    cohomologyMap_groupClass]

/-- A class that vanishes on the model of a homomorphism vanishes along it. -/
theorem map_groupClass_eq_zero (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (v : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) {φ : G' →* G} {h : X' ⟶ X} {n : ℕ}
    (hh : ∀ a, cohomologyMap ℂ (h ≫ f) n a = cohomologyMap ℂ (f' ≫ barMap φ) n a)
    (hf' : Function.Injective (cohomologyMap ℂ f' n)) {ω : ComplexCohomology Y}
    (hω : cohomologyMap ℂ (h ≫ v) n (simplicialClass n ω) = 0) :
    groupCohomology.map (A := Rep.trivial ℂ G ℂ) (B := Rep.trivial ℂ G' ℂ) φ (𝟙 _) n
      (groupClass hf v n ω) = 0 := by
  refine (bijective_barClass n).injective (hf' ?_)
  rw [cohomologyMap_map_groupClass hf v hh, hω, map_zero, map_zero]

/-- A class that does not vanish on the model of a homomorphism does not vanish along it. -/
theorem map_groupClass_ne_zero (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (v : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) {φ : G' →* G} {h : X' ⟶ X} {n : ℕ}
    (hh : ∀ a, cohomologyMap ℂ (h ≫ f) n a = cohomologyMap ℂ (f' ≫ barMap φ) n a)
    {ω : ComplexCohomology Y} (hω : cohomologyMap ℂ (h ≫ v) n (simplicialClass n ω) ≠ 0) :
    groupCohomology.map (A := Rep.trivial ℂ G ℂ) (B := Rep.trivial ℂ G' ℂ) φ (𝟙 _) n
      (groupClass hf v n ω) ≠ 0 := fun e => hω <| by
  rw [← cohomologyMap_map_groupClass hf v hh, e, map_zero, map_zero]

end StableMappingClass.Recon
