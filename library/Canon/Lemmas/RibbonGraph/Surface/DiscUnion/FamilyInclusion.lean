/-
Juxtaposition commutes with shrinking the pieces.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Family
import Canon.Lemmas.RibbonGraph.Surface.Locality.System

/-!
# Juxtaposition and inclusions

If every piece `W i` lies in the piece `V i`, juxtaposing over the smaller pieces and then
including is the same as including each piece and then juxtaposing.

## Main statements

* `RibbonGraphB.SkeinCat.pi_inclusion_comp_juxtaposeFamily`: the equality of functors.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {n : ℕ} {V W : Fin n → Opens M} {U U' : Opens M}
  (hV : ∀ i, V i ≤ U) (hVd : Pairwise fun i j => Disjoint (V i : Set M) (V j))
  (hW : ∀ i, W i ≤ U') (hWd : Pairwise fun i j => Disjoint (W i : Set M) (W j))
  (h : ∀ i, W i ≤ V i) (h' : U' ≤ U)

/-- Juxtaposition commutes with inclusions of the pieces. -/
theorem pi_inclusion_comp_juxtaposeFamily :
    Functor.pi (fun i => inclusion k θ (h i)) ⋙ juxtaposeFamily k θ hV hVd =
      juxtaposeFamily k θ hW hWd ⋙ inclusion k θ h' := by
  have := inclusion_additive k θ h'
  refine CategoryTheory.Functor.ext (fun P => rfl) fun P Q f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hJ := isMultilinear_juxtaposeFamily k θ hW hWd
  have hJ' := isMultilinear_juxtaposeFamily k θ hV hVd
  have hupd : ∀ {P Q : ∀ i, SkeinCat k θ (W i)} (f : P ⟶ Q) (j : Fin n) (g : P j ⟶ Q j),
      (Functor.pi (fun i => inclusion k θ (h i))).map (Function.update f j g) =
        Function.update ((Functor.pi (fun i => inclusion k θ (h i))).map f) j
          ((inclusion k θ (h j)).map g) := fun f j g => funext fun i => by
    rcases eq_or_ne i j with rfl | hij
    · exact (congrArg (inclusion k θ (h i)).map (Function.update_self i g f)).trans
        (Function.update_self i ((inclusion k θ (h i)).map g)
          ((Functor.pi fun i => inclusion k θ (h i)).map f)).symm
    · exact (congrArg (inclusion k θ (h i)).map (Function.update_of_ne hij g f)).trans
        (Function.update_of_ne hij ((inclusion k θ (h j)).map g)
          ((Functor.pi fun i => inclusion k θ (h i)).map f)).symm
  induction f using pi_hom_induction with
  | @diagrams P Q T =>
    obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hW hWd T
    have e : (Functor.pi (fun i => inclusion k θ (h i))).map
        (fun i => homMk k θ (T i) : P ⟶ Q) = fun i => homMk k θ ((T i).inclusion (h i)) :=
      funext fun i => inclusion_map_homMk k θ (h i) (T i)
    have e₁ : (juxtaposeFamily k θ hV hVd).map
        (fun i => homMk k θ ((T i).inclusion (h i)) :
          (fun i => obj k θ ((boundary k θ (P i)).inclusion (h i))) ⟶
            fun i => obj k θ ((boundary k θ (Q i)).inclusion (h i))) =
        homMk k θ (D.inclusion h') :=
      juxtaposeFamily_map_homMk k θ hV hVd (fun i => (T i).inclusion (h i))
        (D := D.inclusion h') hD
    have e₂ : (inclusion k θ h').map ((juxtaposeFamily k θ hW hWd).map
        (fun i => homMk k θ (T i) : P ⟶ Q)) = homMk k θ (D.inclusion h') :=
      (congrArg (inclusion k θ h').map (juxtaposeFamily_map_homMk k θ hW hWd T hD)).trans
        (inclusion_map_homMk k θ h' D)
    exact ((congrArg (juxtaposeFamily k θ hV hVd).map e).trans e₁).trans e₂.symm
  | comp f g hf hg =>
    exact (Functor.map_comp _ f g).trans
      ((congrArg₂ CategoryStruct.comp hf hg).trans (Functor.map_comp _ f g).symm)
  | zero f j =>
    refine ((congrArg (juxtaposeFamily k θ hV hVd).map (hupd f j 0)).trans ?_).trans
      ((congrArg (inclusion k θ h').map (hJ.map_update_zero f j)).trans
        (Functor.map_zero _ _ _)).symm
    have := inclusion_additive k θ (h j)
    rw [Functor.map_zero]
    exact hJ'.map_update_zero _ j
  | add f j g g' hg hg' =>
    have := inclusion_additive k θ (h j)
    simp only [Functor.comp_map, hupd] at hg hg' ⊢
    rw [hJ.map_update_add, Functor.map_add, Functor.map_add]
    exact (hJ'.map_update_add _ j _ _).trans (congrArg₂ (· + ·) hg hg')
  | smul f j a g hg =>
    simp only [Functor.comp_map, hupd] at hg ⊢
    rw [hJ.map_update_smul, inclusion_map_smul, inclusion_map_smul]
    exact (hJ'.map_update_smul _ j a _).trans (congrArg (a • ·) hg)

end SkeinCat

end RibbonGraphB

end
