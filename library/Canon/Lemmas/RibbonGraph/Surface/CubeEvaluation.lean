/-
The relation that defines the skein category of a surface, through the evaluation functor, after
Cooke, Excision of skein categories and factorisation homology, Definition 1.9.
-/
import Canon.Lemmas.RibbonGraph.Eval.RowStack
import Canon.Lemmas.RibbonGraph.FramedRow
import Canon.Lemmas.RibbonGraph.Surface.CubeLevels

/-!
# The relation in a cube and the evaluation functor

* `RibbonGraphB.SurfaceDiagram.isCubeRelation_iff_evaluation`: diagrams over a surface vanish in a
  cube exactly when they agree outside it and the evaluation functor of Reshetikhin and Turaev sends
  the combination of their parts in it to zero, whatever the bottom and the top of the parts are.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Manifold
open FurtherNotions.RibbonIsotopy (evaluation evaluation_map_eq_of_isDeformableTo)
open scoped ContDiff

universe w v u

noncomputable section

namespace RibbonGraphB

open RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ}

/-- **The relation in a cube, through the evaluation functor.** A linear combination of diagrams
`T i` over a surface vanishes in a cube exactly when, for some orientation preserving embedding of
the cube, the `T i` agree outside the cube, each meets it in a ribbon diagram `P i` over the square,
with any bottom `A` and any top `B` common to them, and the evaluation functor of Reshetikhin and
Turaev sends the combination of the `P i` to zero. -/
theorem SurfaceDiagram.isCubeRelation_iff_evaluation (hθ : TensorCat.IsRibbon θ) (c : Fin n → k)
    (T : Fin n → SurfaceDiagram U X Y) :
    SurfaceDiagram.IsCubeRelation k θ c T ↔
      ∃ (ε : ℝ × ℝ × ℝ → M × ℝ) (A B : Boundary C) (P : Fin n → Diagram A B),
        IsSurfaceCube U ε ∧
        (∀ i, (T i).figure.inside (ε '' Icc 0 1) = (P i).figure.push ε) ∧
        (∀ i j, (T i).figure.outside (ε '' Icc 0 1) = (T j).figure.outside (ε '' Icc 0 1)) ∧
        ∑ i, c i • (evaluation k hθ).map ((P i).hom k : @Quiver.Hom (RibbonCat k C) _ A B) = 0 := by
  obtain ⟨u, hu⟩ := exists_evaluation_map_drawn k hθ
  constructor
  · rintro ⟨-, ε, A, B, D, hε, hin, hout, hsum⟩
    choose E E' hdef hfig hin using hin
    refine ⟨ε, _, _, E, hε, hin, hout, ?_⟩
    have e : ∀ i, (evaluation k hθ).map (X := RibbonDiagramB.boundary A)
        (Y := RibbonDiagramB.boundary B) ((E i).hom k) =
        (u A).hom ≫ RibbonDiagramB.eval θ (D i) ≫ (u B).inv := fun i =>
      (evaluation_map_eq_of_isDeformableTo k hθ _ _ (hdef i)).trans (hu A B (D i) (E' i) (hfig i))
    exact sum_smul_eq_zero_of_conj c (Iso.refl _) (Iso.refl _) (fun i => by
      rw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, e]) hsum
  · rintro ⟨ε, A, B, P, hε, hin, hout, hsum⟩
    obtain ⟨X', Θ, hΘ, hX'⟩ := A.exists_row_motion
    obtain ⟨B₁, hB₁⟩ := B.exists_image hΘ
    obtain ⟨P₁, a, b, hP₁, hab⟩ := Diagram.exists_moved k hΘ hX' hB₁ P
    obtain ⟨Y', Ξ, hΞ, hY'⟩ := B₁.exists_row_motion
    obtain ⟨P₂, b', hP₂, hb'⟩ := Diagram.exists_moved_top k hΞ hY' P₁
    have h : IsCubePicture ε (fun i => (P i).figure) T := ⟨hε, hin, hout⟩
    obtain ⟨ε₁, h₁⟩ := h.exists_moved hΘ contDiff_const contDiff_id (by simp) rfl rfl
      Function.surjective_id hP₁
    obtain ⟨ε₂, h₂⟩ := h₁.exists_moved hΞ SkeinCat.traced.contDiff_time
      (contDiff_bendHeight _ _) (deriv_bendHeight_pos _ (by norm_num))
      isLevelChange_bend.height_zero isLevelChange_bend.height_one
      (surjective_bendHeight _ _) hP₂
    choose D E hE hdef using fun i => (P₂ i).exists_isDeformableTo_drawn
    have hmap : ∀ {P Q R S : RibbonCat k C} (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ S),
        (evaluation k hθ).map (f ≫ g ≫ h) = (evaluation k hθ).map f ≫ (evaluation k hθ).map g ≫
          (evaluation k hθ).map h := fun f g h => by rw [Functor.map_comp, Functor.map_comp]
    refine ⟨hθ, ε₂, X', Y', D, h₂.cube, fun i => ⟨P₂ i, E i, hdef i, hE i, h₂.inside_eq i⟩,
      h₂.outside_eq, sum_smul_eq_zero_of_conj c (u X') (u Y')
        (a := (evaluation k hθ).map (X := RibbonDiagramB.boundary X') (Y := A) a)
        (b := (evaluation k hθ).map (X := B) (Y := RibbonDiagramB.boundary Y') (stackHom k b b'))
        (fun i => ?_) hsum⟩
    have e : (E i).toHom k = stackHom k a (stackHom k ((P i).toHom k) (stackHom k b b')) := by
      rw [← Diagram.toHom_eq_of_isomorphic k (hdef i).isomorphic, hb', hab, stackHom_assoc,
        stackHom_assoc]
    exact (hu X' Y' (D i) (E i) (hE i)).symm.trans
      ((congrArg (evaluation k hθ).map e).trans (hmap _ _ _))

end RibbonGraphB

end
