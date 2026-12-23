/-
The moduli space of stable curves is Hausdorff.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfDeformation
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CoordinateSystem
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Isomorphism

/-!
# The moduli space is Hausdorff

Deformations of a stable curve outside small discs are nearly within it, and curves that are not
isomorphic have a radius and a bound at which no curve is nearly within both.

## Main results

* `StableMappingClass.Moduli.t2Space`.
-/

open Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- **The moduli space of stable curves is Hausdorff.** -/
theorem t2Space (g n : ℕ) : T2Space (StableNodalCurve.Moduli g n) := by
  refine t2Space_iff_disjoint_nhds.2 ?_
  rintro x y hxy
  obtain ⟨C, rfl⟩ := Quot.exists_rep x
  obtain ⟨C', rfl⟩ := Quot.exists_rep y
  have := C.compactSpace
  have := C'.compactSpace
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem (specialPoint_injective C)
  obtain ⟨z', hz'⟩ := exists_isCoordinateSystem (specialPoint_injective C')
  obtain ⟨r, hr, ε, hε, hne⟩ := exists_forall_not_isNearlyWithin hz hz'
    fun h => hxy (mk_eq_mk_iff.2 h)
  have hK : ∀ (B : StableNodalCurve g n)
      (w : (Fin B.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph B.carrier ℂ),
      IsCoordinateSystem (specialPoint B) w →
        IsCompact (core w r) ∧ Disjoint (core w r) B.branchSet := fun B w hw => by
    have := B.compactSpace
    exact ⟨(hw.isClosed_core hr.2.le).isCompact,
      (hw.disjoint_core_range hr.1).mono_right (range_specialPoint B ▸ subset_union_left)⟩
  obtain ⟨hKc, hKd⟩ := hK C z hz
  obtain ⟨hKc', hKd'⟩ := hK C' z' hz'
  refine Filter.disjoint_iff.2
    ⟨_, (nhds_hasBasis C).mem_of_mem (i := (core z r, ε)) ⟨hKc, hKd, hε⟩,
      _, (nhds_hasBasis C').mem_of_mem (i := (core z' r, ε)) ⟨hKc', hKd', hε⟩,
      disjoint_left.2 ?_⟩
  rintro _ ⟨D, hD, rfl⟩ ⟨E, hE, he⟩
  exact hne D ⟨isNearlyWithin_of_isDeformationWithin hz hr.1 hr.2.le hD,
    isNearlyWithin_of_isDeformationWithin hz' hr.1 hr.2.le
      (isDeformationWithin_of_mk_eq hE hKc' hKd' he)⟩

end StableMappingClass.Moduli
