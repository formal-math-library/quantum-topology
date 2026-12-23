/-
Invariant ball states with and without the transparent last letter.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.OnePoint
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.RestingBlock
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.Stub
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.StubCylinder

/-!
# Ball states with and without the transparent letter

The standard spheres have a transparent first point, the end of the last letter `𝟙` of a word.  The
vector of a solid ball with a coupon is invariant exactly if that of the ball with this letter is.

## Main results

* `RefinedNotions.InvariantStates.ballState_mem_invariantStates_iff`: the comparison.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set Function
open DefectTQFT.MappingCylinder
open DefectTQFT.RTDefect (orderedTensor)
open FarTopology.ConformalBlocks (SurfaceDecoration)
open FarTopology.ConformalBlocks.Skein BordismPresentation.ModularFunctor
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.InvariantStates

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  (Z : DefectTQFT.RTTheory ℂ θ r) (M₀ : CGP.UnitBall.Model) {n : ℕ}
  {δ : SurfaceDecoration (standardSphere (n + 1))}

/-- **A ball state is invariant exactly if it is with the transparent letter.** -/
theorem ballState_mem_invariantStates_iff (hC : ∃ A : C, A ≠ 𝟙_ C)
    {g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSphere (n + 1)).surface.carrier}
    (hg : ∀ X : Fin n → C, ∃ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary
      (wordRow (rowWord X)))) (colouredSphere δ (rowColour X)), K.IsMappingCylinder g)
    {X : Fin n → C} {like : Fin n → Fin n → Prop} (hX : ∀ i j, like i j → X j = X i)
    {K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow (rowWord X))))
      (colouredSphere δ (rowColour X))} (hK : K.IsMappingCylinder g) (u : 𝟙_ C ⟶ orderedTensor X) :
    (Z.map K).hom (ballState Z M₀ (u ≫ (rowIso X).hom)) ∈
        invariantStates Z (colouredSphere δ (rowColour X))
          {f | Morphism.IsMarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)) f ∧
            f (standardPoint (n + 1) 0) = standardPoint (n + 1) 0 ∧ ∀ i j : Fin n,
              f (standardPoint (n + 1) i.rev.succ) = standardPoint (n + 1) j.rev.succ → like i j} ↔
      ballState Z M₀ (u ≫ eqToHom (orderedTensor_eq X)) ∈
        invariantStates Z (faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X))))
          {f | ∀ i j : Fin n, f (letterMark i (X i)).pt = (letterMark j (X j)).pt → like i j} := by
  cases n with
  | zero =>
    refine iff_of_true (fun f hf H hH => ?_) fun f hf H hH => ?_
    · rw [map_eq_id_onePoint Z (φ := ⟨f, hf.1⟩) hH]
      rfl
    · obtain ⟨K', hK'⟩ := exists_ballCylinder hC hg X
      refine (map_mem_invariantStates_iff Z (subsingleton_faceSphere _)
        (subsingleton_decorate _ _ _) hK' (F := univ) (F' := univ)
          fun _ _ _ => by simp only [mem_univ]).1
          (fun φ _ M hM => ?_) f (mem_univ f) H hH
      obtain ⟨ψ, -, -, hM⟩ := exists_markedDiffeo_of_isMappingCylinder hM
      rw [map_eq_id_onePoint Z hM]
      rfl
  | succ n =>
    rw [← map_stub_ballState Z M₀ X]
    refine mem_invariantStates_iff_of_stub Z hC hg hX (D := facePoint '' lastBlock (n + 1))
      (fun φ hφ => ?_) (injective_map_stub Z X) (fun f hf A B hA hB =>
        map_cylinder_comp_stub Z.isGraphTQFT.1 (rowWord_eq X)
          (fun q hq => hf _ (mem_image_of_mem _ (by rwa [List.length_ofFn] at hq))) hA hB) hK _
    obtain ⟨ψ, hψ, h⟩ := exists_isotopic_resting_lastBlock g (apply_letterMark_last hC hg (𝟙_ _))
      (fun l => ⟨l.rev, l.rev.isLt, (congrArg (fun i => standardPoint _ (Fin.succ i))
        (Fin.rev_rev l)).symm.trans (apply_letterMark hC hg l.rev (𝟙_ _)).symm⟩) φ hφ
    exact ⟨ψ, hψ, forall_mem_image.2 h⟩

end RefinedNotions.InvariantStates
