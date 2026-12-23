/-
The functor of points and coupons into the skein category of the plane is an equivalence, given
an evaluation of diagrams that is sound for the cube relations and the reduction of diagrams
between points to drawings.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Structure
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Evaluation
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.RowCoupon
import Canon.Lemmas.RibbonGraph.Surface.PlaneInclusion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PointFunctor
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# The value of the skein category at a disc

The functor of points and coupons sends a colour to its point at the centre of the unit square
and a morphism to its coupon in the plane. It is faithful because an evaluation that is sound for
the cube relations takes the coupon back to the morphism, and full because a diagram between two
such points that is equal in the skein category to a drawing is a coupon. Every object being a
point, it is an equivalence.

## Main statements

* `RibbonGraphB.SkeinCat.faithful_pointCoupon`: faithfulness.
* `RibbonGraphB.SkeinCat.full_pointCoupon`: fullness.
* `RibbonGraphB.SkeinCat.isEquivalence_pointCoupon`: the equivalence.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- **The functor of points and coupons is faithful**, if an evaluation of diagrams that is sound
for the cube relations gives every coupon between two points its colour. -/
theorem faithful_pointCoupon
    {ev : ∀ {A B : Boundary C}, A.IsCentred → B.IsCentred → Diagram A B →
      (A.evalObj ⟶ B.evalObj)}
    (hev : IsCentredEvaluation θ ev)
    (hsound : ∀ {n : ℕ} (c : Fin n → k) {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
      (T : Fin n → Diagram A B),
      SurfaceDiagram.IsCubeRelation k θ c (fun i => (T i).toSurface) →
        ∑ i, c i • ev hA hB (T i) = 0)
    (hcoupon : ∀ (V W : C) (f : V ⟶ W), RibbonDiagramB.HasValue θ ev
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f)) :
    (pointCoupon k θ hθ).Faithful where
  map_injective {V W} f g h := by
    have hincl := isEquivalence_inclusion_openSquare (C := C) k θ hθ
    have h₀ : homMk k θ (couponDiagram f).toSurface = homMk k θ (couponDiagram g).toSurface := by
      refine (inclusion k θ (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).map_injective ?_
      rw [inclusion_map_homMk, inclusion_map_homMk]
      exact h
    have hV := RibbonDiagramB.isCentred_boundary (FreeMonoidalCategory.of (V, true))
    have hW := RibbonDiagramB.isCentred_boundary (FreeMonoidalCategory.of (W, true))
    obtain ⟨L, hL⟩ := hev.exists_linearMap_homMk k hsound hV hW
    have e := (hL (couponDiagram f)).symm.trans ((congrArg L h₀).trans (hL (couponDiagram g)))
    have hval : ∀ f : V ⟶ W, ev hV hW (couponDiagram f) =
        (RibbonDiagramB.rowEval (FreeMonoidalCategory.of (V, true))).hom ≫
          RibbonDiagramB.eval θ (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (W, true)) f) ≫
          (RibbonDiagramB.rowEval (FreeMonoidalCategory.of (W, true))).inv :=
      fun f => hcoupon V W f (couponDiagram f) (couponDiagram_figure f)
    rw [hval, hval] at e
    exact (cancel_mono (RibbonDiagramB.rowEval (FreeMonoidalCategory.of (W, true))).inv).1
      ((cancel_epi (RibbonDiagramB.rowEval (FreeMonoidalCategory.of (V, true))).hom).1 e)

/-- The functor of points and coupons is additive. -/
theorem additive_pointCoupon : (pointCoupon k θ hθ).Additive where
  map_add {V W f g} := by
    have h := pointCoupon_map_smul_add k θ hθ (1 : k) f g
    rwa [one_smul, one_smul] at h

/-- The functor of points and coupons is linear. -/
theorem linear_pointCoupon :
    haveI := additive_pointCoupon k hθ
    (pointCoupon k θ hθ).Linear k :=
  haveI := additive_pointCoupon k hθ
  { map_smul := fun f a => by
      have h := pointCoupon_map_smul_add k θ hθ a f 0
      rwa [add_zero, CategoryTheory.Functor.map_zero, add_zero] at h }

/-- **The functor of points and coupons is full**, if every diagram over the square between two
points at the centre is, in the skein category of the plane, the drawing of an expression. -/
theorem full_pointCoupon
    (hfull : ∀ (V W : C) (T : Diagram (RibbonDiagramB.point (V, true))
      (RibbonDiagramB.point (W, true))),
      ∃ (D : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (W, true)))
        (E : Diagram (RibbonDiagramB.point (V, true)) (RibbonDiagramB.point (W, true))),
        E.figure = RibbonDiagramB.figure D ∧
          homMk k θ (T.toSurface.inclusion (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))) =
            homMk k θ (E.toSurface.inclusion le_top)) :
    (pointCoupon k θ hθ).Full where
  map_surjective {V W} g := by
    have hincl := isEquivalence_inclusion_openSquare (C := C) k θ hθ
    have := additive_pointCoupon k hθ
    have := linear_pointCoupon k hθ
    let ι := inclusion (C := C) k θ (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))
    have : ι.Additive := inclusion_additive k θ _
    have : ι.Linear k := { map_smul := fun f r => inclusion_map_smul k θ _ r f }
    let ψ : (SurfaceRibbonCat.of k (RibbonDiagramB.point (V, true)).toSurface ⟶
          SurfaceRibbonCat.of k (RibbonDiagramB.point (W, true)).toSurface)
        →ₗ[k] ((pointCoupon k θ hθ).obj V ⟶ (pointCoupon k θ hθ).obj W) :=
      (ι.mapLinearMap k).comp ((proj k θ openSquareOpens).mapLinearMap k)
    have hψ : Function.Surjective ψ := ι.map_surjective.comp (proj_map_surjective k θ _ _)
    obtain ⟨x, rfl⟩ := hψ g
    induction SurfaceRibbonCat.mem_span_range_toHom k
      (fun F G => SurfaceDiagram.exists_isStack_of_plane F G) x using Submodule.span_induction with
    | zero => exact ⟨0, by rw [map_zero]; exact (pointCoupon k θ hθ).map_zero V W⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨f₁, hf₁⟩ := h₁
      obtain ⟨f₂, hf₂⟩ := h₂
      exact ⟨f₁ + f₂, by rw [map_add, ← hf₁, ← hf₂]; exact (pointCoupon k θ hθ).map_add⟩
    | smul a x _ h =>
      obtain ⟨f, hf⟩ := h
      exact ⟨a • f, by rw [map_smul, ← hf]; exact Functor.map_smul (pointCoupon k θ hθ) a f⟩
    | mem x hx =>
      obtain ⟨T', rfl⟩ := hx
      obtain ⟨T, rfl⟩ := Diagram.surfaceEquiv.surjective T'
      obtain ⟨D, E, hE, hT⟩ := hfull V W T
      refine ⟨RibbonDiagramB.eval θ D, Eq.trans ?_
        ((inclusion_map_homMk k θ le_top T.toSurface).trans hT).symm⟩
      exact homMk_toSurface_eq_of_eval_eq k θ hθ (U := (⊤ : Opens (ℝ × ℝ)))
        (fun _ _ => trivial) le_top (couponDiagram_figure (RibbonDiagramB.eval θ D)) hE rfl

/-- **The skein category of the plane is the category of colours.** The functor of points and
coupons is an equivalence, given a sound evaluation and the reduction of diagrams between points
to drawings. -/
theorem isEquivalence_pointCoupon
    {ev : ∀ {A B : Boundary C}, A.IsCentred → B.IsCentred → Diagram A B →
      (A.evalObj ⟶ B.evalObj)}
    (hev : IsCentredEvaluation θ ev)
    (hsound : ∀ {n : ℕ} (c : Fin n → k) {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
      (T : Fin n → Diagram A B),
      SurfaceDiagram.IsCubeRelation k θ c (fun i => (T i).toSurface) →
        ∑ i, c i • ev hA hB (T i) = 0)
    (hcoupon : ∀ (V W : C) (f : V ⟶ W), RibbonDiagramB.HasValue θ ev
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f))
    (hfull : ∀ (V W : C) (T : Diagram (RibbonDiagramB.point (V, true))
      (RibbonDiagramB.point (W, true))),
      ∃ (D : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (W, true)))
        (E : Diagram (RibbonDiagramB.point (V, true)) (RibbonDiagramB.point (W, true))),
        E.figure = RibbonDiagramB.figure D ∧
          homMk k θ (T.toSurface.inclusion (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))) =
            homMk k θ (E.toSurface.inclusion le_top)) :
    (pointCoupon k θ hθ).IsEquivalence := by
  have := faithful_pointCoupon k hθ hev hsound hcoupon
  have := full_pointCoupon k hθ hfull
  have : (pointCoupon k θ hθ).EssSurj :=
    essSurj_couponFunctorAux k θ hθ (U := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial)
      (fun _ _ => trivial) convex_univ
  exact { }

end RibbonGraphB.SkeinCat

end
