/-
Cube relations come from cube relations over members, for the locality of skein categories in
Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.CubeShrink
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubeFactor
import Canon.Lemmas.RibbonGraph.Surface.Skein

/-!
# Cube relations over members

The inner parts of a cube relation are figures of diagrams over the square, so a relation moves
to a small cube and factors through a relation over a member of a fine basis.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubeRelation.exists_member`
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- **Cube relations come from members.** The diagrams of a cube relation can be moved to stacks of
the diagrams of a cube relation over a member of a fine basis and one common diagram above them. -/
theorem IsCubeRelation.exists_member {P : Opens M → Prop} (hP : IsFineBasisOn U P) {n : ℕ}
    {a : Fin n → k} {T : Fin n → SurfaceDiagram U X Y} (h : IsCubeRelation k θ a T) :
    ∃ (W : Opens M) (hW : P W) (hX : ∀ a ∈ X.pts, a.1.proj ∈ W)
      (Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) (T' : Fin n → SurfaceDiagram W (X.restrict W hX) Z)
      (R : SurfaceDiagram U (Z.inclusion (hP.le W hW)) Y),
      IsCubeRelation k θ a T' ∧ ∀ i, ∃ H : SurfaceDiagram U X Y,
        ((T' i).inclusion (hP.le W hW)).IsStack R H ∧ (T i).SpaceIsotopic H := by
  obtain ⟨hθ, ε, A, B, D, hε, hin, hout, hsum⟩ := h
  choose E E' hdef hE' hin using hin
  have hpic : IsCubePicture ε (fun i => (E i).figure) T := ⟨hε, hin, hout⟩
  obtain ⟨W, hW, hX, Z, T', ε', R, h', e⟩ := hpic.exists_factor
    (fun i w hw q => (E i).range_subset_openCube_of_mem_figure hw ⟨q, rfl⟩) hP
    (hpic.exists_small E)
  exact ⟨W, hW, hX, Z, T', R, ⟨hθ, ε', A, B, D, h'.cube,
    fun i => ⟨E i, E' i, hdef i, hE' i, h'.inside_eq i⟩, h'.outside_eq, hsum⟩, e⟩

end RibbonGraphB.SurfaceDiagram

end
