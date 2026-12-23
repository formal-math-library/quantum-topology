/-
Invariant states of surfaces and mapping cylinders between surfaces.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.DoubleSurface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.MorphismCylinder

/-!
# Invariant states and mapping cylinders

The invariant states of a surface are the vectors that the mapping cylinders of given maps fix.  A
mapping cylinder of `g` carries them to those for the conjugates of the maps with `g`.

## Main definitions and results

* `RefinedNotions.InvariantStates.invariantStates`: the vectors that mapping cylinders fix.
* `RefinedNotions.InvariantStates.map_mem_invariantStates_iff`: mapping cylinders carry invariant
  states to such.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR Set
open DefectTQFT.MappingCylinder
open DefectTQFT (RTTheory)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace RefinedNotions.InvariantStates

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  (Z : RTTheory k θ r)

/-- The **invariant states** of the surface `S` for the maps `F`: the vectors `ψ` of its space with
`Z(H_f) ψ = ψ` for all `f` in `F`.

This is (2.62) of Carqueville, Runkel and Schaumann, *Orbifolds of n-dimensional defect TQFTs*.  The
bordism `H_f` is what remains of a ball without its image under an embedding that is `f` on the
sphere: the mapping cylinder of `f`, whose outer end is read by the identity and whose inner one by
`f`. -/
def invariantStates (S : DecoratedSurface C)
    (F : Set (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)) : Submodule k (Z.obj S) where
  carrier := {ψ | ∀ f ∈ F, ∀ H : DecoratedCobordism S S, H.IsMappingCylinder f →
    (Z.map H).hom ψ = ψ}
  add_mem' h h' f hf H hH := (map_add _ _ _).trans (congrArg₂ _ (h f hf H hH) (h' f hf H hH))
  zero_mem' _ _ _ _ := map_zero _
  smul_mem' _ _ h f hf H hH := (map_smul _ _ _).trans (congrArg _ (h f hf H hH))

variable {R S T : DecoratedSurface C} {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  {A : DecoratedCobordism R S} {B : DecoratedCobordism S T}

omit [Preadditive C] [BraidedCategory C] in
/-- The inverse of a diffeomorphism with a mapping cylinder has one. -/
theorem exists_isMappingCylinder_symm (hA : A.IsMappingCylinder f) :
    ∃ B : DecoratedCobordism S R, B.IsMappingCylinder f.symm := by
  obtain ⟨ψ, hψ, -⟩ := id hA
  refine exists_cylinder_of_preserves _
    (hψ.preserves.of_inverse f.apply_symm_apply (f.mdifferentiable (by simp))
      (f.symm.mdifferentiable (by simp))) ?_
  have h := (sameRays_of_isMappingCylinder hA).symm.map f.symm
  rw [image_image, image_congr fun p _ => (MarkedPoint.map_trans f f.symm p).symm] at h
  have e : f.trans f.symm = Diffeomorph.refl (𝓡 2) _ ∞ := Diffeomorph.ext f.symm_apply_apply
  rwa [e, image_congr fun p _ => MarkedPoint.map_refl p, image_id'] at h

/-- Mapping cylinders of maps between surfaces without first cohomology compose. -/
theorem exists_map_eq_comp (hT : Subsingleton (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder g) :
    ∃ X : DecoratedCobordism R T, X.IsMappingCylinder (f.trans g) ∧
      Z.map X = Z.map A ≫ Z.map B := by
  obtain ⟨ψ, hψ, -⟩ := id hB
  exact comp_of_sameRays hψ.preserves (Submodule.ext fun x => by
    obtain rfl : x = 0 := hT.elim _ _
    simp only [Submodule.zero_mem]) (sameRays_of_isMappingCylinder hB) Z.isGraphTQFT.1 ⟨A, hA, rfl⟩
      ⟨B, hB, rfl⟩

/-- The mapping cylinders of a map and of its inverse are inverse to each other. -/
theorem map_comp_map_symm (hR : Subsingleton (singularCohomologyB ℝ R.surface.carrier ℝ 1))
    (hA : A.IsMappingCylinder f) {B : DecoratedCobordism S R} (hB : B.IsMappingCylinder f.symm) :
    Z.map A ≫ Z.map B = 𝟙 _ := by
  obtain ⟨X, hX, e⟩ := exists_map_eq_comp Z hR hA hB
  rw [← e]
  have e' : f.trans f.symm = Diffeomorph.refl (𝓡 2) _ ∞ := Diffeomorph.ext f.symm_apply_apply
  exact Z.isGraphTQFT.1.map_id _ X (e' ▸ hX)

/-- They are inverse to each other on the other side too. -/
theorem map_symm_comp_map (hS : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hA : A.IsMappingCylinder f) {B : DecoratedCobordism S R} (hB : B.IsMappingCylinder f.symm) :
    Z.map B ≫ Z.map A = 𝟙 _ :=
  map_comp_map_symm Z hS hB (f := f.symm) hA

/-- The map of a mapping cylinder is injective. -/
theorem injective_map_of_isMappingCylinder (hA : A.IsMappingCylinder f)
    (hR : Subsingleton (singularCohomologyB ℝ R.surface.carrier ℝ 1)) :
    Function.Injective (Z.map A).hom := by
  obtain ⟨B, hB⟩ := exists_isMappingCylinder_symm hA
  exact Function.LeftInverse.injective (g := (Z.map B).hom) fun x =>
    congrArg (fun u => u.hom x) (map_comp_map_symm Z hR hA hB)

/-- Mapping cylinders carry invariant states to such for the conjugate maps. -/
theorem map_mem_invariantStates (hR : Subsingleton (singularCohomologyB ℝ R.surface.carrier ℝ 1))
    (hS : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)) (hA : A.IsMappingCylinder f)
    {F : Set (R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier)}
    {F' : Set (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)}
    (hF : ∀ φ ∈ F', ∀ M : DecoratedCobordism S S, M.IsMappingCylinder φ →
      (f.trans φ).trans f.symm ∈ F) {ψ : Z.obj R} (hψ : ψ ∈ invariantStates Z R F) :
    (Z.map A).hom ψ ∈ invariantStates Z S F' := by
  intro φ hφ M hM
  obtain ⟨B, hB⟩ := exists_isMappingCylinder_symm hA
  obtain ⟨X, hX, e⟩ := exists_map_eq_comp Z hS hA hM
  obtain ⟨Y, hY, e'⟩ := exists_map_eq_comp Z hR hX hB
  have h := hψ _ (hF φ hφ M hM) Y hY
  rw [e', e] at h
  have h' := congrArg (fun u => (Z.map A).hom u) h
  exact (congrArg (fun u => u.hom ((Z.map M).hom ((Z.map A).hom ψ)))
    (map_symm_comp_map Z hS hA hB)).symm.trans h'

/-- **Mapping cylinders carry the invariant states to those for the conjugate maps**, and no other
vectors. -/
theorem map_mem_invariantStates_iff
    (hR : Subsingleton (singularCohomologyB ℝ R.surface.carrier ℝ 1))
    (hS : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)) (hA : A.IsMappingCylinder f)
    {F : Set (R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier)}
    {F' : Set (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)}
    (hF : ∀ φ (M : DecoratedCobordism S S), M.IsMappingCylinder φ →
      (φ ∈ F' ↔ (f.trans φ).trans f.symm ∈ F)) {ψ : Z.obj R} :
    (Z.map A).hom ψ ∈ invariantStates Z S F' ↔ ψ ∈ invariantStates Z R F := by
  refine ⟨fun h => ?_, map_mem_invariantStates Z hR hS hA fun φ hφ M hM => (hF φ M hM).1 hφ⟩
  obtain ⟨B, hB⟩ := exists_isMappingCylinder_symm hA
  have e : (Z.map B).hom ((Z.map A).hom ψ) = ψ :=
    congrArg (fun u => u.hom ψ) (map_comp_map_symm Z hR hA hB)
  rw [← e]
  refine map_mem_invariantStates Z hS hR hB (fun φ hφ M hM => ?_) h
  obtain ⟨X, hX, -⟩ := exists_map_eq_comp Z hR hB hM
  obtain ⟨Y, hY, -⟩ := exists_map_eq_comp Z hS hX hA
  refine (hF _ Y hY).2 ?_
  convert hφ using 1
  exact Diffeomorph.ext fun x => by simp

end RefinedNotions.InvariantStates
