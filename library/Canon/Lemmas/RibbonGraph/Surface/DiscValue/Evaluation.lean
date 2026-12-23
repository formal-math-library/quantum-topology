/-
An evaluation of ribbon diagrams that is sound for the cube relations evaluates the skein
category of the open square.
-/
import Canon.Lemmas.RibbonGraph.Eval.Functor
import Canon.Lemmas.RibbonGraph.TubeAlgebra
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.StackRelation
import Canon.Lemmas.RibbonGraph.Surface.SquareHom

/-!
# Evaluations on the skein category of the open square

An evaluation of the diagrams over the square between centred boundaries is sound when it sends
to zero every combination of such diagrams that vanishes in a cube. The relations of the skein
category are composites with diagrams whose boundaries need not be centred; over the square
these composites are stacks, which again vanish in a cube. So a sound evaluation is a linear map
on the morphisms of the skein category between centred boundaries.

## Main statements

* `RibbonGraphB.IsCentredEvaluation.evalHom_eq_zero_of_mem_skeinIdeal`: the evaluation kills the
  relations of the skein category.
* `RibbonGraphB.IsCentredEvaluation.exists_linearMap_homMk`: it factors through the morphisms of
  the skein category.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {ev : ∀ {A B : Boundary C}, A.IsCentred → B.IsCentred → Diagram A B →
    (A.evalObj ⟶ B.evalObj)}

namespace IsCentredEvaluation

variable (hev : IsCentredEvaluation θ ev)
  (hsound : ∀ {n : ℕ} (c : Fin n → k) {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    (T : Fin n → Diagram A B), SurfaceDiagram.IsCubeRelation k θ c (fun i => (T i).toSurface) →
      ∑ i, c i • ev hA hB (T i) = 0)

include hsound in
/-- A combination vanishing in a cube, composed with arbitrary morphisms of ribbon diagrams to
centred boundaries, has the value zero. -/
theorem evalHom_stackHom_sum_eq_zero {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    {X Y : Boundary C} {n : ℕ} (c : Fin n → k) (T : Fin n → Diagram X Y)
    (hT : SurfaceDiagram.IsCubeRelation k θ c fun i => (T i).toSurface)
    (a : RibbonCat.Hom k A X) (b : RibbonCat.Hom k Y B) :
    hev.evalHom k hA hB
      (RibbonCat.stackHom k a (RibbonCat.stackHom k (∑ i, c i • (T i).toHom k) b)) = 0 := by
  induction a using RibbonCat.hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, add_zero]
  | smul x F =>
    induction b using RibbonCat.hom_induction with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg, add_zero]
    | smul y G =>
      choose K hK using fun i => (T i).exists_isStack G
      choose H hH using fun i => F.exists_isStack (K i)
      have h1 : SurfaceDiagram.IsCubeRelation k θ c fun i => (K i).toSurface :=
        hT.stack_below G.toSurface fun i => (Diagram.isStack_toSurface_iff _ _ _).2 (hK i)
      have h2 : SurfaceDiagram.IsCubeRelation k θ c fun i => (H i).toSurface :=
        h1.stack_above F.toSurface fun i => (Diagram.isStack_toSurface_iff _ _ _).2 (hH i)
      simp only [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
        RibbonCat.stackHom_toHom k (hK _), RibbonCat.stackHom_toHom k (hH _), evalHom_toHom,
        smul_comm (c _) x, ← Finset.smul_sum]
      rw [hsound c hA hB H h2, smul_zero, smul_zero]

include hsound in
/-- An evaluation that is sound for the cube relations kills everything that the relations of the
skein category of the open square set to zero between centred boundaries. -/
theorem evalHom_eq_zero_of_mem_skeinIdeal {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred) {x : SurfaceRibbonCat.of k A.toSurface ⟶ SurfaceRibbonCat.of k B.toSurface}
    (hx : x ∈ skeinIdeal k θ openSquareOpens (SurfaceRibbonCat.of k A.toSurface)
      (SurfaceRibbonCat.of k B.toSurface)) :
    hev.evalHom k hA hB (squareHom k x) = 0 := by
  unfold skeinIdeal at hx
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨_, ⟨X', Y', n, c, T', hT, rfl⟩, a, b, rfl⟩ := hf
    obtain ⟨X, rfl⟩ : ∃ X : Boundary C, X.toSurface = X' :=
      ⟨_, Boundary.surfaceEquiv.right_inv X'⟩
    obtain ⟨Y, rfl⟩ : ∃ Y : Boundary C, Y.toSurface = Y' :=
      ⟨_, Boundary.surfaceEquiv.right_inv Y'⟩
    choose T hTT using fun i => Diagram.surfaceEquiv.surjective (T' i)
    obtain rfl : T' = fun i => (T i).toSurface := funext fun i => (hTT i).symm
    have hsum : squareHom k (∑ i, c i • (T i).toSurface.toHom k) = ∑ i, c i • (T i).toHom k := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul (squareHom k) _ _).trans
        (congrArg (c i • ·) (squareHom_toHom k (T i)))
    rw [squareHom_comp, squareHom_comp, hsum]
    exact hev.evalHom_stackHom_sum_eq_zero k hsound hA hB c T hT _ _
  | zero => rw [map_zero, map_zero]
  | add f g _ _ ihf ihg => rw [map_add, map_add, ihf, ihg, add_zero]
  | smul r f _ ih => rw [map_smul, map_smul, ih, smul_zero]

include hev hsound in
/-- **An evaluation that is sound for the cube relations evaluates the skein category of the open
square**: between centred boundaries there is a linear map on morphisms whose value on the
morphism of a diagram is the value of the diagram. -/
theorem exists_linearMap_homMk {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ L : (SkeinCat.obj k θ A.toSurface ⟶ SkeinCat.obj k θ B.toSurface) →ₗ[k]
        (A.evalObj ⟶ B.evalObj),
      ∀ T : Diagram A B, L (SkeinCat.homMk k θ T.toSurface) = ev hA hB T := by
  let π : (SurfaceRibbonCat.of k A.toSurface ⟶ SurfaceRibbonCat.of k B.toSurface) →ₗ[k]
      (SkeinCat.obj k θ A.toSurface ⟶ SkeinCat.obj k θ B.toSurface) :=
    (SkeinCat.proj k θ openSquareOpens).mapLinearMap k
  have hπ : Function.Surjective π := SkeinCat.proj_map_surjective k θ _ _
  have hker : LinearMap.ker π ≤ LinearMap.ker ((hev.evalHom k hA hB).comp (squareHom k)) :=
    fun x hx => hev.evalHom_eq_zero_of_mem_skeinIdeal k hsound hA hB
      ((SkeinCat.proj_map_eq_zero_iff k θ x).1 hx)
  refine ⟨((LinearMap.ker π).liftQ _ hker).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap,
    fun T => ?_⟩
  have e : (π.quotKerEquivOfSurjective hπ).symm (SkeinCat.homMk k θ T.toSurface) =
      Submodule.Quotient.mk (T.toSurface.toHom k) :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  exact (congrArg (hev.evalHom k hA hB) (squareHom_toHom k T)).trans
    (hev.evalHom_toHom k hA hB T)

end IsCentredEvaluation

end RibbonGraphB

end
