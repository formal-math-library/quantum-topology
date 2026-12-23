import Canon.Lemmas.Skein.RelativeRibbon.Closed
import Canon.Lemmas.Skein.RelativeRibbon.SlabRelation
import Canon.Lemmas.Skein.RibbonSkein.CouponForm

/-!
# A linear form on the relative skein module of a pointed category over `ℤ/2`

Let `V = TensorCat.Pointed b` be the pointed category of a bicharacter with values in `ℤ/2`.
A ribbon graph with ends on the boundary of an oriented manifold is *unital* when all its
coupons are coloured by the scalar `1` (`RibbonGraphB.ManifoldFigure.IsUnital`).  Isotopies
fixing the boundary keep this property, and in an instance of the skein relation the
coefficients of the unital graphs add up to zero (`RibbonGraphB.IsCubeRelation.sum_isUnital`).
Hence the function which is `1` on the unital graphs and `0` on the other ones is a linear form
on the relative skein module, for every twist and in particular for a ribbon structure, and
the class of a unital graph is not zero.

## Main results

* `RibbonSkein.relativeCouponForm θ o Bin X Y`: the linear form on the relative skein module
  over `ℤ/2`, with `RibbonSkein.relativeCouponForm_mk`: its value on the class of a graph.
* `RibbonSkein.relativeSkeinModule.mk_ne_zero_of_isUnital`: the class of a unital graph is not
  zero.
* `RibbonSkein.isUnital_slabDiagramGraph_iff`, `RibbonSkein.isUnital_ofClosed_drawnGraph_iff`:
  the graphs of the slab and of space drawn by an expression are unital exactly when the
  expression evaluates to the scalar `1`.
-/

universe u

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat TensorCat.Pointed
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The image in a manifold of a figure of space under a map given on a set is unital exactly
when the morphisms that colour the squares of the figure are the scalar `1`. -/
theorem Figure.isUnital_imageWithin_iff (ψ : ℝ × ℝ × ℝ → M) (S : Set (ℝ × ℝ × ℝ))
    (F : Figure (Pointed b)) :
    ManifoldFigure.IsUnital (Figure.imageWithin I ψ S F) ↔ ∀ a ∈ F.arrows, scalar a.hom = 1 := by
  constructor
  · rintro h _ ⟨w₀, hw₀, rfl⟩
    exact h (ψ ∘ w₀.1, w₀.2) ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩
  · rintro h w ⟨w₀, hw₀, hw, -⟩
    rw [hw]
    exact h _ ⟨w₀, hw₀, rfl⟩

end RibbonGraphB

namespace RibbonSkein

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Bin : Set M}
  {X Y : Set (Σ x : M, TangentSpace I x × Pointed b)}

namespace RelativeGraph

/-- An ambient isotopy fixing the boundary keeps the colours of the coupons: the second graph is
unital exactly when the first one is. -/
theorem IsAmbientIsotopy.isUnital_iff {Φ : ℝ → M → M}
    {T T' : RelativeGraph (Pointed b) o Bin X Y} (h : IsAmbientIsotopy Φ T T') :
    ManifoldFigure.IsUnital T'.figure ↔ ManifoldFigure.IsUnital T.figure := by
  have h5 := congrArg Prod.snd h.2.2.2.2
  constructor
  · intro h' w hw
    refine h' (Φ 1 ∘ w.1, w.2) ?_
    rw [h5]
    exact mem_image_of_mem _ hw
  · intro h' w hw
    rw [h5] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    exact h' w₀ hw₀

/-- Isotopic ribbon graphs with ends on the boundary are unital together. -/
theorem Isotopic.isUnital_iff {T T' : RelativeGraph (Pointed b) o Bin X Y}
    (h : Isotopic T T') :
    ManifoldFigure.IsUnital T.figure ↔ ManifoldFigure.IsUnital T'.figure := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, hΦ⟩ | h := h
    · exact hΦ.isUnital_iff.symm
    · exact ManifoldFigure.isUnital_congr h.couponColours_eq
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

open Classical in
/-- The function on the isotopy classes of ribbon graphs with given ends which is `1` on the
classes of the unital graphs and `0` on the other ones. -/
def Class.unital : Class (Pointed b) o Bin X Y → ZMod 2 :=
  Quotient.lift (fun T : RelativeGraph (Pointed b) o Bin X Y =>
    (if ManifoldFigure.IsUnital T.figure then 1 else 0 : ZMod 2))
    (fun _ _ h => if_congr (Isotopic.isUnital_iff h) rfl rfl)

open Classical in
/-- The value of the function on the class of a graph. -/
theorem Class.unital_mk (T : RelativeGraph (Pointed b) o Bin X Y) :
    Class.unital (Class.mk T) = if ManifoldFigure.IsUnital T.figure then 1 else 0 :=
  rfl

end RelativeGraph

open Classical in
/-- The linear form on the relative skein module over `ℤ/2` of the pointed category of a
bicharacter with values in `ℤ/2`, in any oriented manifold, for any labelled points and for any
twist: its value on the class of a ribbon graph is `1` when every coupon of the graph is
coloured by the scalar `1`, and `0` otherwise. -/
def relativeCouponForm (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (o : Manifold.Orientation I M)
    (Bin : Set M) (X Y : Set (Σ x : M, TangentSpace I x × Pointed b)) :
    relativeSkeinModule (ZMod 2) θ o Bin X Y →ₗ[ZMod 2] ZMod 2 :=
  (Submodule.span (ZMod 2) (relativeRelations (k := ZMod 2) θ o Bin X Y)).liftQ
    (Finsupp.linearCombination (ZMod 2) RelativeGraph.Class.unital) <| by
      rw [Submodule.span_le]
      rintro x ⟨n, c, T, β, P, Q, D, h, rfl⟩
      show Finsupp.linearCombination (ZMod 2) RelativeGraph.Class.unital _ = 0
      rw [map_sum]
      simp only [Finsupp.linearCombination_single, RelativeGraph.Class.unital_mk, smul_eq_mul]
      exact IsCubeRelation.sum_isUnital h

variable {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)}

open Classical in
/-- The value of the linear form on the class of a ribbon graph. -/
theorem relativeCouponForm_mk (T : RelativeGraph (Pointed b) o Bin X Y) :
    relativeCouponForm θ o Bin X Y (relativeSkeinModule.mk (ZMod 2) θ T) =
      if ManifoldFigure.IsUnital T.figure then 1 else 0 := by
  show Finsupp.linearCombination (ZMod 2) RelativeGraph.Class.unital
    (Finsupp.single (RelativeGraph.Class.mk T) 1) = _
  rw [Finsupp.linearCombination_single, RelativeGraph.Class.unital_mk, one_smul]

namespace relativeSkeinModule

/-- The class in the relative skein module of a ribbon graph all of whose coupons are coloured
by the scalar `1` is not zero, for every twist. -/
theorem mk_ne_zero_of_isUnital {T : RelativeGraph (Pointed b) o Bin X Y}
    (h : ManifoldFigure.IsUnital T.figure) : mk (ZMod 2) θ T ≠ 0 := by
  intro h0
  have h1 := relativeCouponForm_mk (θ := θ) T
  rw [h0, map_zero, if_pos h] at h1
  exact zero_ne_one h1

end relativeSkeinModule

/-- The graph of the slab drawn by an expression is unital exactly when the expression
evaluates to the scalar `1`. -/
theorem isUnital_slabDiagramGraph_iff (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
    {P Q : FreeMonoidalCategory (Pointed b × Bool)} (D : RibbonDiagramB (Pointed b) P Q)
    (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true) :
    ManifoldFigure.IsUnital (slabDiagramGraph D hP hQ).figure ↔
      scalar (RibbonDiagramB.eval θ D) = 1 := by
  rw [figure_slabDiagramGraph, Figure.isUnital_imageWithin_iff, RibbonDiagramB.arrows_figure,
    ← RibbonDiagramB.scalar_eval_eq_one_iff θ D]

/-- The graph of space drawn by a closed expression, as a graph compatible with no labelled
points, is unital exactly when the expression evaluates to the scalar `1`. -/
theorem isUnital_ofClosed_drawnGraph_iff (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
    (Bin : Set (ℝ × ℝ × ℝ)) (hM : (𝓘(ℝ, ℝ × ℝ × ℝ)).boundary (ℝ × ℝ × ℝ) = ∅)
    (D : RibbonDiagramB (Pointed b) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hD : D.IsDrawn) :
    ManifoldFigure.IsUnital (RelativeGraph.ofClosed Bin hM (drawnGraph D hD)).figure ↔
      scalar (RibbonDiagramB.eval θ D) = 1 := by
  change ManifoldFigure.IsUnital (InManifold.figure (drawnGraph D hD)) ↔ _
  rw [figure_drawnGraph, Figure.isUnital_image_iff, RibbonDiagramB.arrows_figure,
    ← RibbonDiagramB.scalar_eval_eq_one_iff θ D]

end RibbonSkein

end
