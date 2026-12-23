/-
Cohomology classes of a disjoint union.
-/
import Canon.Lemmas.RelativeCohomology.DisjointUnion

/-!
# Cohomology classes of a disjoint union

A class on a disjoint union is given by its restrictions to the summands, which can be any classes.

## Main results

* `AlgebraicTopology.singularCohomologyB.existsUnique_map_sigmaMk`
-/

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A] {n : ℕ}
  {ι : Type u} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]

/-- A class on a disjoint union is given by its restrictions to the summands. -/
theorem singularCohomologyB.existsUnique_map_sigmaMk (c : ∀ i, singularCohomologyB R (Y i) A n) :
    ∃! a : singularCohomologyB R (Σ i, Y i) A n, ∀ i, map R A n (.sigmaMk i) a = c i := by
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb => ?_
  · choose φ hφ using fun i => exists_mk_eq (c i)
    obtain ⟨η, hη⟩ := exists_forall_singularCochainMap_sigmaMk_eq (R := R) fun i => (φ i).1
    refine ⟨Submodule.Quotient.mk ⟨η, LinearMap.mem_ker.2 (singularCochain_ext_sigmaMk (R := R)
      fun i => ?_)⟩, fun i => ?_⟩
    · rw [singularCochainMap_singularCoboundary, hη, map_zero]
      exact (φ i).2
    · rw [map_mk, ← hφ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (hη i))
  · rw [← sub_eq_zero]
    have h i : map R A n (.sigmaMk i) (a - b) = 0 := by rw [map_sub, ha, hb, sub_self]
    obtain ⟨φ, hφ⟩ := exists_mk_eq (a - b)
    rw [← hφ] at h ⊢
    simp only [map_mk, mk_eq_zero_iff, coe_singularCocycleMap] at h ⊢
    cases n with
    | zero => exact singularCochain_ext_sigmaMk (R := R) fun i => (h i).trans (map_zero _).symm
    | succ n =>
      choose η hη using h
      obtain ⟨χ, hχ⟩ := exists_forall_singularCochainMap_sigmaMk_eq (R := R) η
      exact ⟨χ, singularCochain_ext_sigmaMk (R := R) fun i => by
        rw [singularCochainMap_singularCoboundary, hχ, hη]⟩

end AlgebraicTopology
