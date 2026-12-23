/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.SurfaceAssembly

/-!
# Consequences of the reducedness of the skein algebra of a surface group

Let `S` be a compact connected surface and `π = π₁(S, x)`.  If the skein algebra of the group `π`
over `ℂ` has no nilpotent element other than `0`, then neither has the universal character ring
of `π`, the skein algebra of `π` is isomorphic to the ring of regular functions on the set of
characters of `π`, and for every orientation of `S` the Kauffman bracket skein algebra of `S`
over `ℂ` at `A = -1` is reduced.

## Main results

* `CharacterVariety.GroupSkeinAlgebra.exists_algEquiv_characterCoordinateRing_of_isReduced`:
  the isomorphism with the regular functions on the set of characters, for every finitely
  generated group.
* `Skein.isReduced_charRing_and_skeinModule_of_isReduced`: the consequences for a surface.
-/

open scoped Manifold ContDiff

namespace CharacterVariety.GroupSkeinAlgebra

open Matrix

/-- **The skein algebra of a group and the regular functions on its characters.**  If the skein
algebra over `ℂ` of a finitely generated group `G` is reduced, it is isomorphic to the ring of
regular functions on the set of characters of `G`, the class of `g` going to the function
`χ ↦ χ(g)`. -/
theorem exists_algEquiv_characterCoordinateRing_of_isReduced (G : Type*) [Group G] [Group.FG G]
    [IsReduced (GroupSkeinAlgebra ℂ G)] :
    ∃ φ : GroupSkeinAlgebra ℂ G ≃ₐ[ℂ] characterCoordinateRing G,
      ∀ g : G, (φ (of ℂ g) : characterSet G → ℂ) = traceFunction g := by
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_invariantRing_of_isReduced G
  have hcomp : (characterCoordinateRingEquivInvariantRing (G := G)).toAlgHom.comp
      (toCharacterCoordinateRing G) = ψ.toAlgHom := by
    refine algHom_ext fun g => Subtype.ext (funext fun ρ => ?_)
    have h1 := characterCoordinateRingEquivInvariantRing_apply
      (toCharacterCoordinateRing G (of ℂ g)) ρ
    rw [toCharacterCoordinateRing_of] at h1
    have h2 := congrFun (hψ g) ρ
    exact h1.trans h2.symm
  have hinj : Function.Injective (toCharacterCoordinateRing G) := by
    intro a b hab
    refine ψ.injective ?_
    have ha := DFunLike.congr_fun hcomp a
    have hb := DFunLike.congr_fun hcomp b
    rw [AlgHom.comp_apply] at ha hb
    exact ha.symm.trans ((congrArg _ hab).trans hb)
  exact ⟨AlgEquiv.ofBijective (toCharacterCoordinateRing G)
    ⟨hinj, toCharacterCoordinateRing_surjective⟩, fun g => toCharacterCoordinateRing_of g⟩

end CharacterVariety.GroupSkeinAlgebra

namespace Skein

open CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]

/-- **Consequences of the reducedness of the skein algebra of a surface group.**  Let `S` be a
compact connected surface such that the skein algebra over `ℂ` of the group `π₁(S, x)` is
reduced.  Then the universal character ring of `π₁(S, x)` over `ℂ` is reduced, the skein
algebra of the group is isomorphic to the ring of regular functions on the set of its
characters, the class of `g` going to the function `χ ↦ χ(g)`, and for every orientation of `S`
the Kauffman bracket skein algebra of `S` over `ℂ` at `A = -1` is reduced. -/
theorem isReduced_charRing_and_skeinModule_of_isReduced [T2Space S] [CompactSpace S]
    [ConnectedSpace S] (hE : Module.finrank ℝ E = 2) (x : S)
    (hred : IsReduced (GroupSkeinAlgebra ℂ (FundamentalGroup S x))) :
    IsReduced (CharRing ℂ (FundamentalGroup S x)) ∧
    IsReduced (GroupSkeinAlgebra ℂ (FundamentalGroup S x)) ∧
    (∃ φ : GroupSkeinAlgebra ℂ (FundamentalGroup S x) ≃ₐ[ℂ]
        characterCoordinateRing (FundamentalGroup S x),
      ∀ g : FundamentalGroup S x,
        (φ (GroupSkeinAlgebra.of ℂ g) : characterSet (FundamentalGroup S x) → ℂ) =
          traceFunction g) ∧
    ∀ o : Manifold.Orientation J S, IsReduced (SkeinModule (thickenedOrientation o) ℂ (-1)) := by
  have hfg : Group.FG (FundamentalGroup S x) := by
    have : LocallyPathConnectedSpace S :=
      ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
    exact (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners J S).fundamentalGroup_fg x
  refine ⟨?_, hred, GroupSkeinAlgebra.exists_algEquiv_characterCoordinateRing_of_isReduced _,
    fun o => ?_⟩
  · exact isReduced_of_injective (GroupSkeinAlgebra.equivCharRing ℂ (FundamentalGroup S x)).symm
      (GroupSkeinAlgebra.equivCharRing ℂ (FundamentalGroup S x)).symm.injective
  · obtain ⟨-, ψ, -⟩ := exists_algEquiv_invariantRing_of_isReduced hE o x hred
    have : IsReduced (invariantRing (FundamentalGroup S x)) :=
      isReduced_of_injective (invariantRing (FundamentalGroup S x)).val Subtype.val_injective
    exact isReduced_of_injective ψ ψ.injective

end Skein
