/-
The solid ball with a coupon in the spaces of marked spheres.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Sphere
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.MarkRays

/-!
# The solid ball with a coupon in the spaces of marked spheres

The vector that a morphism into a word of colours has in the space of a marked sphere is that of
the solid ball with this morphism on a coupon, after a mapping cylinder of one diffeomorphism, the
same for all colours.

## Main results

* `RefinedNotions.InvariantStates.exists_map_ball`.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR Set
open BordismPresentation.ModularFunctor FarTopology.ConformalBlocks
open FarTopology.ConformalBlocks.Skein
open DefectTQFT.MappingCylinder
open TensorCat (tensorWord)
open ParametrizedSurface (StandardSphere Morphism)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace RefinedNotions.InvariantStates

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {Th : GraphTheory C} {e : ∀ S : DecoratedSurface C, Th.functor.obj ⟨S⟩ ≃ₗ[ℂ] obj S}
  {S : MarkedSurface} {n : ℕ}

/-- **The ball with a coupon.**  On a marked sphere without first cohomology there is a
diffeomorphism `g` from the round sphere, the same for all colours, whose mapping cylinders carry
the solid ball with the coupon `u` to the vector of `u`. -/
theorem exists_map_ball (hZ : IsGraphFunctor obj map μ η)
    (he : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
      e T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e S x))
    (hη : e DecoratedSurface.empty (Th.monoidal.εIso.hom (1 : ℂ)) = η.hom.hom (1 : ℂ))
    (M₀ : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    (D : DiscFamily S) (P : StandardSphere D.parametrized n) (hn : n ≠ 0)
    (δ : SurfaceDecoration S)
    (hS : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    ∃ g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      ∀ (l : S.points → C) (L : List C) (hL : L = List.ofFn fun k => l (P.order k)),
        (∃ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow L)))
          (δ.decorate l univ), K.IsMappingCylinder g) ∧
        ∀ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow L)))
          (δ.decorate l univ), K.IsMappingCylinder g →
        ∀ B : DecoratedCobordism (D.model.decorate l) (δ.decorate l univ),
          B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) →
        ∀ u : 𝟙_ C ⟶ tensorWord L,
          (map B).hom (e _ (D.readVec M₀ hθ hproj P l (u ≫ eqToHom (congrArg tensorWord hL)))) =
            (map K).hom (DefectTQFT.fillingVector map η (drawnBall M₀ (couponDrawing
              (RibbonDiagramB.id (wordRow L)) (u ≫ eqToHom (obj_wordRow L).symm)))) := by
  obtain ⟨h, hh⟩ := Quot.exists_rep (Morphism.id D.parametrized).isotopyClass
  obtain ⟨g, hg, -⟩ := (wordModel P).exists_discDiffeomorph D.model h (r := 0) (by norm_num)
  have hsub : ∀ L L' : Submodule ℝ
      (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1), L = L' :=
    fun L L' => Submodule.ext fun x => by rw [Subsingleton.elim x 0]; simp
  refine ⟨g, fun l L hL => ?_⟩
  subst hL
  let i := (wordPlacement n).placeIso P _ l (boundary_wordRow_ofFn P l)
  obtain ⟨A, hAa, hA⟩ := DecoratedCobordism.exists_isMappingCylinder i
  obtain ⟨N, hN⟩ := IsWeightedCylinder.exists_of_image_marks (S := (wordModel P).decorate l)
    (T := D.model.decorate l) hg.preserves (hg.image_marks l) 0
  have hNg : N.IsMappingCylinder g := by
    have h1 := hN.1
    have h2 := hN.2
    rwa [show ({ N with weight := 0 } : DecoratedCobordism _ _) = N by
      cases N; cases h2; rfl] at h1
  have comps : ∀ B : DecoratedCobordism (D.model.decorate l) (δ.decorate l univ),
      B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) →
        DefectTQFT.IsCylinderOperator map g (map A ≫ map N ≫ map B) := fun B hB => by
    obtain ⟨Y, hY, hYe⟩ := comp_of_sameRays (R := (wordModel P).decorate l)
      (S := D.model.decorate l) (T := δ.decorate l univ)
      (g := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (Manifold.Orientation.Preserves.id _)
      (hsub _ _) (sameRays_of_isMappingCylinder hB) hZ (f := g) (φ := map N) (ψ := map B)
      ⟨N, hNg, rfl⟩ ⟨B, hB, rfl⟩
    exact comp_of_sameRays (R := faceSphere (RibbonDiagramB.boundary (wordRow _)))
      (S := (wordModel P).decorate l) (T := δ.decorate l univ) (g := g) hg.preserves
      (hsub _ _) (sameRays_of_isMappingCylinder hY) hZ (f := i.toDiffeomorph) (φ := map A)
      (ψ := map N ≫ map B) ⟨A, hA, rfl⟩ ⟨Y, hY, hYe⟩
  refine ⟨?_, fun K hK B hB u => ?_⟩
  · obtain ⟨B, hB⟩ := D.exists_cylinder_symm δ l
    obtain ⟨K, hK, -⟩ := comps B hB
    exact ⟨K, hK⟩
  · obtain ⟨K', hK', hKe⟩ := comps B hB
    have hKN : map K = map A ≫ map N ≫ map B := (map_eq_of_isMappingCylinder hZ hK hK').trans hKe
    rw [hKN]
    show (map B).hom _ = (map B).hom ((map N).hom ((map A).hom _))
    refine congrArg (map B).hom ((congrArg (fun w => e _ (D.readVec M₀ hθ hproj P l w))
      (Category.comp_id u)).trans ?_)
    have e₁ : D.readVec M₀ hθ hproj P l u =
        Th.functor.map (cylinderMor (wordModel P) D.model (Morphism.id D.parametrized) l)
          (placedVec M₀ hθ hproj P l _ (boundary_wordRow_ofFn P l) u) :=
      (map_map_apply Th _ _ _).trans (congrArg (fun φ => Th.functor.map φ _)
        (cylinderMor_id_comp _ _ _ (Morphism.id D.parametrized) l))
    rw [e₁, cylinderMor_eq_homMk (X := wordModel P) (Y := D.model) (Morphism.id D.parametrized) l
      hh hg hN]
    refine (he N hN.isAdmissible _).trans (congrArg (map N).hom ?_)
    show e _ (Th.functor.map (Cob.ofIso i) (wordBall M₀ hθ hproj _ u)) = _
    rw [Cob.ofIso_eq_homMk i hAa hA]
    refine (he A hAa _).trans (congrArg (map A).hom ?_)
    rw [wordBall_of_ne_nil M₀ hθ hproj (ofFn_order_ne_nil P l hn)]
    exact (he _ _ _).trans (congrArg _ hη)

end RefinedNotions.InvariantStates
