import Canon.Lemmas.Skein.RibbonSkein.Isotopy
import Canon.Lemmas.RibbonDiagram.PointedEval
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# A linear form on the skein module of a pointed category over `ℤ/2`

Let `V = TensorCat.Pointed b` be the pointed category of a bicharacter with values in `ℤ/2`:
its morphisms are the scalars `0` and `1`, and all its isomorphisms are the scalar `1`.  Call a
ribbon graph in an oriented manifold *unital* when all its coupons are coloured by the scalar
`1`.  This is a property of the set of the colours of the coupons, so it is kept by isotopy; and
in an instance of the skein relation the graphs are unital exactly when their common part
outside the cube is and the diagram that draws them in the cube evaluates to `1`.  Hence the
function which is `1` on the unital graphs and `0` on the other ones is a linear form on the
skein module.

## Main results

* `RibbonSkein.couponForm θ o`: the linear form on the skein module over `ℤ/2`, with
  `RibbonSkein.couponForm_mk`: its value on the class of a graph.
* `RibbonSkein.mk_ne_zero_of_isUnital`: the class of a unital graph is not zero.
* `RibbonSkein.mk_void_ne_zero`, `RibbonSkein.nontrivial_skeinModule`: the class of the empty
  graph is not zero, and the skein module of every oriented manifold is not zero.
-/

universe u

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat TensorCat.Pointed
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A figure in a manifold, coloured in the pointed category of a bicharacter with values in
`ℤ/2`, is unital: every square of the figure is coloured by the scalar `1`. -/
def ManifoldFigure.IsUnital (F : ManifoldFigure (Pointed b) I M) : Prop :=
  ∀ w ∈ F.2, scalar w.2.hom = 1

/-- Figures whose squares have the same colours are unital together. -/
theorem ManifoldFigure.isUnital_congr {F F' : ManifoldFigure (Pointed b) I M}
    (h : F.couponColours = F'.couponColours) : F.IsUnital ↔ F'.IsUnital := by
  have key : ∀ F : ManifoldFigure (Pointed b) I M,
      F.IsUnital ↔ ∀ a ∈ F.couponColours, scalar a.hom = 1 := fun F =>
    ⟨by rintro hF _ ⟨w, hw, rfl⟩; exact hF w hw, fun hF w hw => hF _ ⟨w, hw, rfl⟩⟩
  rw [key, key, h]

/-- A figure is unital exactly when its part in a set and its part in the complement are. -/
theorem ManifoldFigure.isUnital_iff_part (F : ManifoldFigure (Pointed b) I M) (K : Set M) :
    F.IsUnital ↔ (F.part K).IsUnital ∧ (F.part Kᶜ).IsUnital := by
  constructor
  · intro h
    exact ⟨fun w hw => h w hw.1, fun w hw => h w hw.1⟩
  · rintro ⟨h₁, h₂⟩ w hw
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    by_cases hK : w.1 ⟨(0, 0), h0⟩ ∈ K
    · exact h₁ w ⟨hw, _, mem_range_self _, hK⟩
    · exact h₂ w ⟨hw, _, mem_range_self _, hK⟩

/-- The image in a manifold of a figure of space is unital exactly when the morphisms that
colour the squares of the figure are the scalar `1`. -/
theorem Figure.isUnital_image_iff (ψ : ℝ × ℝ × ℝ → M) (F : Figure (Pointed b)) :
    ManifoldFigure.IsUnital (Figure.image I ψ F) ↔ ∀ a ∈ F.arrows, scalar a.hom = 1 := by
  constructor
  · rintro h _ ⟨w₀, hw₀, rfl⟩
    exact h (ψ ∘ w₀.1, w₀.2) ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩
  · rintro h w ⟨w₀, hw₀, hw, -⟩
    rw [hw]
    exact h _ ⟨w₀, hw₀, rfl⟩

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)}

/-- The scalar of a finite sum of morphisms of a pointed category. -/
theorem scalar_sum_smul {x y : Pointed b} {ι : Type*} (s : Finset ι) (c : ι → ZMod 2)
    (f : ι → (x ⟶ y)) : scalar (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * scalar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, scalar_add, ih, scalar_smul, smul_eq_mul]

open Classical in
/-- In an instance of the skein relation in a cube, for the pointed category of a bicharacter
with values in `ℤ/2`, the coefficients of the unital figures add up to zero. -/
theorem IsCubeRelation.sum_isUnital {n : ℕ} {c : Fin n → ZMod 2}
    {F : Fin n → ManifoldFigure (Pointed b) I M} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (Pointed b × Bool)} {D : Fin n → RibbonDiagramB (Pointed b) X Y}
    (h : IsCubeRelation θ o c F β D) :
    ∑ i, c i * (if (F i).IsUnital then 1 else 0 : ZMod 2) = 0 := by
  obtain ⟨-, -, hout, hin, hsum⟩ := h
  have key : ∀ i, (if (F i).IsUnital then 1 else 0 : ZMod 2) =
      (if ∀ j, ((F j).part (β '' Icc 0 1)ᶜ).IsUnital then 1 else 0) *
        scalar (RibbonDiagramB.eval θ (D i)) := by
    intro i
    have h1 : (F i).IsUnital ↔ scalar (RibbonDiagramB.eval θ (D i)) = 1 ∧
        ∀ j, ((F j).part (β '' Icc 0 1)ᶜ).IsUnital := by
      rw [ManifoldFigure.isUnital_iff_part (F i) (β '' Icc 0 1), hin i,
        Figure.isUnital_image_iff, RibbonDiagramB.arrows_figure,
        ← RibbonDiagramB.scalar_eval_eq_one_iff θ (D i)]
      exact and_congr_right fun _ =>
        ⟨fun h j => hout i j ▸ h, fun h => h i⟩
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    by_cases hA : scalar (RibbonDiagramB.eval θ (D i)) = 1
    · by_cases hB : ∀ j, ((F j).part (β '' Icc 0 1)ᶜ).IsUnital
      · rw [if_pos (h1.mpr ⟨hA, hB⟩), if_pos hB, hA, mul_one]
      · rw [if_neg fun h => hB (h1.mp h).2, if_neg hB, zero_mul]
    · have hA0 : scalar (RibbonDiagramB.eval θ (D i)) = 0 := (h2 _).resolve_right hA
      rw [if_neg fun h => hA (h1.mp h).1, hA0, mul_zero]
  have h3 := congrArg scalar hsum
  rw [scalar_sum_smul, scalar_zero] at h3
  simp only [key]
  calc ∑ i, c i * ((if ∀ j, ((F j).part (β '' Icc 0 1)ᶜ).IsUnital then 1 else 0) *
        scalar (RibbonDiagramB.eval θ (D i)))
      = (if ∀ j, ((F j).part (β '' Icc 0 1)ᶜ).IsUnital then 1 else 0) *
        ∑ i, c i * scalar (RibbonDiagramB.eval θ (D i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h3, mul_zero]

end RibbonGraphB

namespace RibbonSkein

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

namespace EmbeddedRibbonGraph

/-- A map that carries a ribbon graph onto another one keeps the colours of the coupons: the
second graph is unital exactly when the first one is. -/
theorem isUnital_iff_of_carries {φ : M → M} {T T' : InManifold (Pointed b) o}
    (h : InManifold.Carries φ T T') :
    ManifoldFigure.IsUnital T'.figure ↔ ManifoldFigure.IsUnital T.figure := by
  obtain ⟨-, hc⟩ := InManifold.carries_iff.1 h
  constructor
  · intro h' w hw
    refine h' (φ ∘ w.1, w.2) ?_
    show (φ ∘ w.1, w.2) ∈ T'.coupons
    rw [hc]
    exact mem_image_of_mem _ hw
  · intro h' w hw
    have hw' : w ∈ T'.coupons := hw
    rw [hc] at hw'
    obtain ⟨w₀, hw₀, rfl⟩ := hw'
    exact h' w₀ hw₀

/-- Isotopic ribbon graphs are unital together. -/
theorem Isotopic.isUnital_iff {T T' : InManifold (Pointed b) o} (h : Isotopic T T') :
    ManifoldFigure.IsUnital T.figure ↔ ManifoldFigure.IsUnital T'.figure := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, -, -, -, hC⟩ | h := h
    · exact (isUnital_iff_of_carries hC.carries).symm
    · exact ManifoldFigure.isUnital_congr h.couponColours_eq
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

end EmbeddedRibbonGraph

open Classical in
/-- The linear form on the skein module over `ℤ/2` of the pointed category of a bicharacter
with values in `ℤ/2`, in any oriented manifold and for any twist: its value on the class of a
ribbon graph is `1` when every coupon of the graph is coloured by the scalar `1`, and `0`
otherwise. -/
def couponForm (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (o : Manifold.Orientation I M) :
    skeinModule (ZMod 2) θ o →ₗ[ZMod 2] ZMod 2 :=
  skeinModule.lift (ZMod 2) θ
    (fun T : InManifold (Pointed b) o =>
      (if ManifoldFigure.IsUnital T.figure then 1 else 0 : ZMod 2))
    (fun _ _ h => if_congr h.isUnital_iff rfl rfl)
    (fun _ _ _ _ _ _ _ h => IsCubeRelation.sum_isUnital h)

variable {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)}

open Classical in
/-- The value of the linear form on the class of a ribbon graph. -/
theorem couponForm_mk (T : InManifold (Pointed b) o) :
    couponForm θ o (skeinModule.mk (ZMod 2) θ T) =
      if ManifoldFigure.IsUnital T.figure then 1 else 0 :=
  skeinModule.lift_mk _ _ _ T

/-- The linear form is `1` on the class of a ribbon graph all of whose coupons are coloured by
the scalar `1`. -/
theorem couponForm_mk_of_isUnital {T : InManifold (Pointed b) o}
    (h : ManifoldFigure.IsUnital T.figure) : couponForm θ o (skeinModule.mk (ZMod 2) θ T) = 1 := by
  rw [couponForm_mk, if_pos h]

/-- A ribbon graph without points is unital: it has no coupon. -/
theorem isUnital_of_support_eq_empty {T : InManifold (Pointed b) o}
    (h : T.support = ∅) : ManifoldFigure.IsUnital T.figure := fun w hw => by
  rw [InManifold.figure_eq_empty_of_support_eq_empty T h] at hw
  exact absurd hw (notMem_empty w)

/-- The linear form is `1` on the class of the empty graph. -/
theorem couponForm_mk_void :
    couponForm θ o (skeinModule.mk (ZMod 2) θ
      (InManifold.void o : InManifold (Pointed b) o)) = 1 :=
  couponForm_mk_of_isUnital (isUnital_of_support_eq_empty (InManifold.void_support o))

/-- The class in the skein module of a ribbon graph all of whose coupons are coloured by the
scalar `1` is not zero. -/
theorem mk_ne_zero_of_isUnital {T : InManifold (Pointed b) o}
    (h : ManifoldFigure.IsUnital T.figure) : skeinModule.mk (ZMod 2) θ T ≠ 0 := by
  intro h0
  have h1 := couponForm_mk_of_isUnital (θ := θ) h
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The class of the empty graph in the skein module is not zero. -/
theorem mk_void_ne_zero :
    skeinModule.mk (ZMod 2) θ (InManifold.void o : InManifold (Pointed b) o) ≠ 0 :=
  mk_ne_zero_of_isUnital (isUnital_of_support_eq_empty (InManifold.void_support o))

/-- The skein module over `ℤ/2` of the pointed category of a bicharacter with values in `ℤ/2`
is not zero, in any oriented manifold. -/
theorem nontrivial_skeinModule : Nontrivial (skeinModule (ZMod 2) θ o) :=
  ⟨⟨_, 0, mk_void_ne_zero⟩⟩

end RibbonSkein

end
