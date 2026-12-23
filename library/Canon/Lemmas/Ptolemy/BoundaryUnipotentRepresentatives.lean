/-
Boundary-unipotence read on one peripheral subgroup of each boundary component.
-/
import Canon.Ptolemy.BoundaryUnipotent
import Canon.Lemmas.FundamentalGroup.Peripheral
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Boundary-unipotent representations, one peripheral subgroup for each component

For each component of the boundary one point and one path to the base point may be chosen: the
representation is unipotent on the boundary exactly when the subgroup of each of these choices
goes into a conjugate of `N`. For a product `M × [0, 1]`, with `M` path connected and without
boundary, the two peripheral subgroups are the whole group.

## Main results

* `FundamentalGroup.isUnipotentOn_iff_of_representatives`
* `FundamentalGroup.isUnipotentOn_boundary_prod_Icc_iff`
-/

noncomputable section

open Matrix Set
open scoped Manifold

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {A : Set X} {x : X} {n : ℕ}

/-- If `r i`, with paths `γ i` to the base point, meets every path component of `A` which can be
joined to the base point, then unipotence on `A` is unipotence of the subgroups read at these. -/
theorem isUnipotentOn_iff_of_representatives
    (ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ) {ι : Sort*} (r : ι → A)
    (γ : ∀ i, Path (r i : X) x) (hr : ∀ a : A, Joined (a : X) x → ∃ i, Joined (r i) a) :
    IsUnipotentOn A ρ ↔ ∀ i, ∃ P : SpecialLinearGroup (Fin n) ℂ,
      ∀ z ∈ peripheralSubgroupB A (r i) (γ i), P⁻¹ * ρ z * P ∈ Ptolemy.unipotentSubgroup n := by
  refine ⟨fun h i => h (r i) (γ i), fun h a δ => ?_⟩
  obtain ⟨i, hi⟩ := hr a ⟨δ⟩
  obtain ⟨P, hP⟩ := h i
  obtain ⟨η⟩ := hi
  rw [← peripheralSubgroup_path_in A η δ, peripheralSubgroup_eq_map_conj A (r i) (γ i)]
  set g := fromPath (Path.Homotopic.Quotient.mk
    ((γ i).symm.trans ((η.map continuous_subtype_val).trans δ)))
  refine ⟨ρ g * P, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have e : (ρ g * P)⁻¹ * ρ ((MulAut.conj g).toMonoidHom z) * (ρ g * P) = P⁻¹ * ρ z * P := by
    rw [show (MulAut.conj g).toMonoidHom z = g * z * g⁻¹ from rfl, map_mul, map_mul, map_inv]
    group
  rw [e]
  exact hP z hz

/-- On a union of slices `B × T`, with `B` path connected and `C` simply connected, unipotence is
that of the whole image. -/
theorem isUnipotentOn_univ_prod_iff {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [PathConnectedSpace B] [SimplyConnectedSpace C] {T : Set C} (hT : T.Nonempty) {x : B × C}
    (ρ : FundamentalGroup (B × C) x →* SpecialLinearGroup (Fin n) ℂ) :
    IsUnipotentOn (univ ×ˢ T) ρ ↔
      ∃ P : SpecialLinearGroup (Fin n) ℂ, ∀ z, P⁻¹ * ρ z * P ∈ Ptolemy.unipotentSubgroup n := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hT
    obtain ⟨P, hP⟩ := h ⟨(x.1, c), mem_univ _, hc⟩ (PathConnectedSpace.somePath _ _)
    exact ⟨P, fun z => hP z (by rw [peripheralSubgroup_univ_prod]; exact Subgroup.mem_top z)⟩
  · rintro ⟨P, hP⟩ a γ
    exact ⟨P, fun z _ => hP z⟩

/-- A representation of `π₁(M × [0, 1])`, for a path connected manifold `M` without boundary, is
boundary-unipotent exactly when its whole image is conjugate into `N`. -/
theorem isUnipotentOn_boundary_prod_Icc_iff {H E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [PathConnectedSpace M]
    {x : M × Icc (0 : ℝ) 1}
    (ρ : FundamentalGroup (M × Icc (0 : ℝ) 1) x →* SpecialLinearGroup (Fin n) ℂ) :
    IsUnipotentOn ((I.prod (𝓡∂ 1)).boundary (M × Icc (0 : ℝ) 1)) ρ ↔
      ∃ P : SpecialLinearGroup (Fin n) ℂ, ∀ z, P⁻¹ * ρ z * P ∈ Ptolemy.unipotentSubgroup n := by
  have := simplyConnectedSpace_unitInterval
  rw [boundary_product]
  exact isUnipotentOn_univ_prod_iff (Set.insert_nonempty _ _) ρ

end FundamentalGroup

end
