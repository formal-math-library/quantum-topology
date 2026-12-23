/-
The locality of the skein category of a surface, for Cooke, Excision of skein categories and
factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubeMember
import Canon.Lemmas.RibbonGraph.Surface.Locality.Extension
import Canon.Lemmas.RibbonGraph.Surface.Locality.Slicings

/-!
# Skein categories are local

Let `P` be a fine basis of an open subset `U` of a surface. A system of linear functors on the
skein categories of the members of `P` is the restriction of a linear functor on the skein
category of `U`, and the transformations of two such functors are the compatible transformations
of their restrictions. Both follow from slicings into members: every diagram has one up to
isotopy, and the values of two slicings of isotopic diagrams agree.

## Main statements

* `RibbonGraphB.SkeinSystem.exists_restrict_iso`
* `RibbonGraphB.SkeinSystem.restrictMap_bijective_of_isFineBasisOn`
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {P : Opens M → Prop}
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Every diagram is the morphism of a chain of diagrams over members. -/
theorem SurfaceDiagram.exists_chain (hP : IsFineBasisOn U P)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y) :
    ∃ L : SurfaceChain P X Y, L.toHom k hP.le = T.toHom k := by
  obtain ⟨T', hT, l, hl⟩ := T.exists_isomorphic_isCutList hP
  obtain ⟨L, hL⟩ := hl.exists_isSlicing zero_lt_one (T'.isSection_level false)
    (T'.isSection_level true)
  exact ⟨L, (hL.toHom_eq k hP.le hl zero_lt_one T' T'.slabPart_figure.symm).trans
    (SurfaceRibbonCat.toHom_eq_of_isomorphic k hT.isomorphic).symm⟩

namespace SkeinSystem

/-- **Locality of skein categories: existence.** A system on the members of a fine basis of an
open subset is the restriction of a linear functor on its skein category. -/
theorem exists_restrict_iso (hθ : TensorCat.IsRibbon θ) (Ψ : SkeinSystem k θ E P)
    (hP : IsFineBasisOn U P) :
    ∃ (Φ : SkeinCat k θ U ⥤ E) (_ : Φ.Additive) (_ : Φ.Linear k),
      Nonempty (SkeinSystem.restrict Φ hP.le ≅ Ψ) := by
  have hval : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y}
      {L : SurfaceChain P X Y} {l l' : List (Opens M × ℝ)}, T.IsCutList P 0 l 1 →
      L.IsSlicing T 0 l → T.SpaceIsotopic T' → ∀ h' : T'.IsCutList P 0 l' 1,
        Ψ.chainValue hP L = Ψ.diagramValue hP h' := fun {_ _ T T' _ _ _} h hL hTT' h' =>
    (Ψ.chainValue_eq_cutValue hP (T.isSection_level false) (T.isSection_level true) h hL).trans
      ((Ψ.hasValue_of_isCutList hP h).eq_of_isomorphic hTT' (Ψ.hasValue_of_isCutList hP h'))
  refine Ψ.exists_extension hθ hP (fun T L => ∃ l, T.IsCutList P 0 l 1 ∧ L.IsSlicing T 0 l)
    (fun T => ?_) ?_ (fun {W} hW {X Y} T => ⟨_, T.isCutList_inclusion hW (hP.le W hW)⟩) ?_
    (fun a T h => h.exists_member hP)
  · obtain ⟨T', hT, l, hl⟩ := T.exists_isomorphic_isCutList hP
    obtain ⟨L, hL⟩ := hl.exists_isSlicing zero_lt_one (T'.isSection_level false)
      (T'.isSection_level true)
    exact ⟨T', L, hT, l, hl, hL⟩
  · rintro X Y T T' L L' ⟨l, hl, hL⟩ ⟨l', hl', hL'⟩ hTT'
    exact (hval hl hL hTT' hl').trans (hval hl' hL' (Relation.EqvGen.refl _) hl').symm
  · rintro X Y Z F F' G G' H L L' hH hF ⟨l, hl, hL⟩ hG ⟨l', hl', hL'⟩
    obtain ⟨F₂, G₂, H₂, hF₂, hG₂, hH₂, hst, ⟨l₁, h₁⟩, l₂, h₂⟩ :=
      hH.exists_isomorphic_isCutList hP
    obtain ⟨L'', hL''⟩ := (hst.isCutList_append h₁ h₂).exists_isSlicing zero_lt_one
      (H₂.isSection_level false) (H₂.isSection_level true)
    refine ⟨H₂, L'', hH₂, ⟨_, hst.isCutList_append h₁ h₂, hL''⟩, ?_⟩
    have hH2f : X.IsSection H₂.figure 0 := H₂.isSection_level false
    have hH2t : Z.IsSection H₂.figure 1 := H₂.isSection_level true
    refine (Ψ.chainValue_eq_cutValue hP hH2f hH2t (hst.isCutList_append h₁ h₂) hL'').trans
      ((Ψ.cutValue_stack hP hst h₁ h₂ (F₂.isSection_level false) (F₂.isSection_level true)
        (G₂.isSection_level false) (G₂.isSection_level true) hH2f hH2t).trans ?_)
    rw [hval hl hL ((hF.symm).trans _ _ _ hF₂) h₁, hval hl' hL' ((hG.symm).trans _ _ _ hG₂) h₂]
    rfl

/-- **Locality of skein categories: transformations.** The transformations of two linear functors
on the skein category of an open subset are the compatible transformations of their restrictions
to the members of a fine basis. -/
theorem restrictMap_bijective_of_isFineBasisOn (hP : IsFineBasisOn U P)
    {F G : SkeinCat k θ U ⥤ E} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k] :
    Function.Bijective (fun η : F ⟶ G => SkeinSystem.restrictMap F hP.le η) :=
  SkeinSystem.restrictMap_bijective hP fun T => T.exists_chain hP

end SkeinSystem

end RibbonGraphB

end
