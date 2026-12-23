/-
The skein algebra of the fundamental group of a compact oriented surface is reduced.
-/
import Canon.Lemmas.Bordism.ClosedFundamentalGroup
import Canon.Lemmas.CharacterVariety.GroupSkeinPresented
import Canon.Lemmas.CharacterVariety.GroupSkeinRetract
import Canon.Lemmas.CharacterVariety.SurfaceGroup.SkeinReduced
import Canon.Lemmas.Surface.ClosedRetract
import Canon.Lemmas.Surface.StandardGroup

/-!
# The skein algebra of a surface group is reduced

For a compact oriented surface `F`, possibly with boundary, the skein algebra over `ℂ` of the group
`π₁(F, x)` has no nilpotent elements.

## Main results

* `Surface.isReduced_groupSkeinAlgebra_fundamentalGroup`

## Implementation notes

A nilpotent element involves finitely many generators and relations of the skein algebra, so it
comes from a free group of finite rank through a homomorphism killing finitely many relators
(`CharacterVariety.GroupSkeinAlgebra.isReduced_of_forall_freeGroup_factor`).  Such a homomorphism
factors through a retract of the fundamental group of a closed oriented surface
(`Surface.exists_factor_closed_retract`), which is the group of a standard surface
(`BordismB.exists_fundamentalGroup_mulEquiv_standard`), presented by the product of commutators
(`Surface.nonempty_fundamentalGroup_standard_mulEquiv`); the skein algebra of that group is reduced
(`CharacterVariety.isReduced_groupSkeinAlgebra_surfaceRelator`), and reducedness passes to retracts
(`CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract`).
-/

open scoped Manifold ContDiff

namespace Surface

/-- The skein algebra over `ℂ` of the fundamental group of a compact oriented surface is
reduced. -/
theorem isReduced_groupSkeinAlgebra_fundamentalGroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
    [T2Space F] [CompactSpace F] (o : Manifold.Orientation J F) (x : F) :
    IsReduced (CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup F x)) := by
  refine CharacterVariety.GroupSkeinAlgebra.isReduced_of_forall_freeGroup_factor
    fun k rels φ hφ => ?_
  obtain ⟨D, d, Γ, _, i, ρ, ι, φ', hρ, hφ', hι⟩ := exists_factor_closed_retract hE o x rels φ hφ
  obtain ⟨g, y, ⟨e₁⟩⟩ := BordismB.exists_fundamentalGroup_mulEquiv_standard D d
  obtain ⟨e₂⟩ := nonempty_fundamentalGroup_standard_mulEquiv g y
  refine ⟨Γ, _, ι, φ', hφ', hι, CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract i ρ hρ ?_⟩
  exact CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract (e₁.trans e₂).toMonoidHom
    (e₁.trans e₂).symm.toMonoidHom (fun a => by simp)
    (CharacterVariety.isReduced_groupSkeinAlgebra_surfaceRelator g)

end Surface
