/-
The skein category of a surface with coefficients in graded lines over the field with two
elements is not zero.
-/
import Canon.Lemmas.RibbonDiagram.LineWeight
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Surface.DeformationGraph
import Canon.Lemmas.RibbonGraph.Surface.Skein

/-!
# A linear functor that detects the morphisms of a skein category

Let the coefficients of the skein category of a surface be the lines graded by a commutative
group, over the field with two elements. Every diagram over the surface has a weight in this
field: `1` when none of its coupons is coloured by a zero morphism, and `0` otherwise. The
weight is the same for isomorphic diagrams, it is multiplicative for stacks, it is `1` for
vertical ribbons, and a linear combination of diagrams that vanishes in a cube has weight zero,
because the Reshetikhin–Turaev functor on graded lines over the field with two elements is the
weight of the drawing (`RibbonDiagramB.v_eval`). So the weight is a linear functor from the skein
category to the vector spaces over the field with two elements, and the skein category of
every surface, empty or not, is not zero.

## Main results

* `RibbonGraphB.SurfaceDiagram.weight`: the weight of a diagram.
* `RibbonGraphB.SkeinCat.weightFunctor`: the linear functor given by the weight.
* `RibbonGraphB.SkeinCat.id_ne_zero_of_lines`: the identities of the skein category are not
  zero.
* `RibbonGraphB.SurfaceDiagram.not_isCubeRelation_single`: a single diagram of weight `1` does
  not vanish in a cube.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace FurtherNotions.CouponTurn
open scoped ContDiff Manifold

noncomputable section

namespace RibbonGraphB

universe v u

section Colours

variable {C : Type u} [Category.{v} C] {M : Type*}

/-- The morphisms that colour the coupons of a figure over a surface. -/
def SurfaceFigure.couponColours (T : SurfaceFigure M C) : Set (Arrow C) :=
  Prod.snd '' T.2

/-- Moving a figure over a surface by a map of `M × ℝ` does not change the morphisms that colour its
coupons. -/
theorem SurfaceFigure.couponColours_mapSpace [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    (G : M × ℝ → M × ℝ) (T : SurfaceFigure M C) : (T.mapSpace G).couponColours = T.couponColours := by
  ext φ
  simp only [SurfaceFigure.couponColours, SurfaceFigure.mapSpace, mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

/-- Pushing a figure in space to a surface by a map `ε` does not change the morphisms that colour
its coupons. -/
theorem Figure.couponColours_push [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    (ε : ℝ × ℝ × ℝ → M × ℝ) (T : Figure C) :
    SurfaceFigure.couponColours (T.push ε) = T.couponColours := by
  ext φ
  simp only [SurfaceFigure.couponColours, Figure.couponColours, Figure.push, mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

/-- Every coupon of a figure over a surface meets a given set or is disjoint from it. -/
theorem SurfaceFigure.couponColours_inside_union_outside (K : Set (M × ℝ)) (T : SurfaceFigure M C) :
    (T.inside K).couponColours ∪ (T.outside K).couponColours = T.couponColours := by
  ext φ
  simp only [SurfaceFigure.couponColours, SurfaceFigure.inside, SurfaceFigure.outside, mem_union,
    mem_image, mem_ofPred_eq]
  constructor
  · rintro (⟨w, ⟨hw, -⟩, rfl⟩ | ⟨w, ⟨hw, -⟩, rfl⟩) <;> exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    by_cases h : (range w.1 ∩ K).Nonempty
    · exact Or.inl ⟨w, ⟨hw, h⟩, rfl⟩
    · exact Or.inr ⟨w, ⟨hw, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)⟩, rfl⟩

end Colours

section Weight

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The weight of a diagram over a surface, in the field with two elements: `1` when none of its
coupons is coloured by a zero morphism, and `0` otherwise. -/
def SurfaceDiagram.weight (T : SurfaceDiagram U X Y) : ZMod 2 :=
  colourWeight T.figure.couponColours

/-- A diagram without coupons has weight `1`. -/
theorem SurfaceDiagram.weight_eq_one_of_coupons (T : SurfaceDiagram U X Y)
    (h : T.graph.coupons = 0) : T.weight = 1 := by
  have : IsEmpty (Fin T.graph.coupons) := by
    rw [h]
    infer_instance
  have e : T.figure.2 = ∅ := range_eq_empty _
  rw [SurfaceDiagram.weight, SurfaceFigure.couponColours, e, image_empty, colourWeight_empty]

/-- Isomorphic diagrams have the same weight. -/
theorem SurfaceDiagram.weight_eq_of_isomorphic {T T' : SurfaceDiagram U X Y}
    (h : T.Isomorphic T') : T.weight = T'.weight := by
  induction h with
  | rel S S' h =>
    obtain ⟨H, -, -, -, -, h⟩ | h := h
    · rw [SurfaceDiagram.weight, SurfaceDiagram.weight,
        ← SurfaceFigure.couponColours_mapSpace (H 1) S.figure, SurfaceFigure.couponColours,
        SurfaceFigure.couponColours, ← image_snd_forgetParameters, ← h, image_snd_forgetParameters]
    · exact congrArg colourWeight h.coupon_colours_eq
  | refl S => rfl
  | symm S S' _ ih => exact ih.symm
  | trans S S' S'' _ _ ih ih' => exact ih.trans ih'

/-- The weight of a stack is the product of the weights. -/
theorem SurfaceDiagram.weight_mul_of_isStack {F : SurfaceDiagram U X Y}
    {G : SurfaceDiagram U Y Z} {H : SurfaceDiagram U X Z} (h : F.IsStack G H) :
    F.weight * G.weight = H.weight := by
  have e : H.figure.couponColours = F.figure.couponColours ∪ G.figure.couponColours := by
    rw [← SurfaceFigure.couponColours_mapSpace (surfaceSqueeze false) F.figure,
      ← SurfaceFigure.couponColours_mapSpace (surfaceSqueeze true) G.figure]
    simp only [SurfaceFigure.couponColours, h.2, image_union]
  rw [SurfaceDiagram.weight, SurfaceDiagram.weight, SurfaceDiagram.weight, e, colourWeight_union]

/-- A diagram of vertical ribbons has weight `1`. -/
theorem SurfaceDiagram.weight_eq_one_of_isVertical {E : SurfaceDiagram U X X}
    (h : E.IsVertical) : E.weight = 1 := by
  have e : E.figure.2 = ∅ := by
    rw [h]
    rfl
  rw [SurfaceDiagram.weight, SurfaceFigure.couponColours, e, image_empty, colourWeight_empty]

end Weight

section Lines

open CategoryTheory.SphericalStructureSanity

variable {G : Type} [CommGroup G] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Ln (ZMod 2) G)}
  (θ : 𝟭 (Ln (ZMod 2) G) ≅ 𝟭 (Ln (ZMod 2) G))

/-- With coefficients in graded lines over the field with two elements, a linear combination of
diagrams that vanishes in a cube has weight zero. -/
theorem SurfaceDiagram.sum_mul_weight_eq_zero {n : ℕ} (a : Fin n → ZMod 2)
    (T : Fin n → SurfaceDiagram U X Y) (h : SurfaceDiagram.IsCubeRelation (ZMod 2) θ a T) :
    ∑ i, a i * (T i).weight = 0 := by
  obtain ⟨-, ε, A, B, D, -, h1, h2, h3⟩ := h
  choose E E' hdef hfig h1 using h1
  have hc : ∀ i, (E i).figure.couponColours = (RibbonDiagramB.figure (D i)).couponColours :=
    fun i => hfig i ▸ (hdef i).couponColours_eq
  have hw : ∀ i, (T i).weight = v (RibbonDiagramB.eval θ (D i)) *
      colourWeight ((T i).figure.outside (ε '' Icc 0 1)).couponColours := by
    intro i
    rw [SurfaceDiagram.weight, ← SurfaceFigure.couponColours_inside_union_outside (ε '' Icc 0 1),
      colourWeight_union, h1 i, Figure.couponColours_push, hc i,
      ← RibbonDiagramB.v_eval θ (D i)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have e : ∑ i, a i * (T i).weight = (∑ i, a i * v (RibbonDiagramB.eval θ (D i))) *
        colourWeight ((T ⟨0, hn⟩).figure.outside (ε '' Icc 0 1)).couponColours := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw i, h2 i ⟨0, hn⟩, mul_assoc]
    have hv : ∑ i, a i * v (RibbonDiagramB.eval θ (D i)) =
        v (∑ i, a i • RibbonDiagramB.eval θ (D i)) := by
      rw [v_sum]
      rfl
    rw [e, hv, h3, v_zero, zero_mul]

/-- A single diagram of weight `1`, with the coefficient `1`, does not vanish in a cube. -/
theorem SurfaceDiagram.not_isCubeRelation_single (T : SurfaceDiagram U X Y)
    (hT : T.weight = 1) :
    ¬ SurfaceDiagram.IsCubeRelation (ZMod 2) θ (fun _ : Fin 1 => (1 : ZMod 2)) fun _ => T := by
  intro h
  have e := SurfaceDiagram.sum_mul_weight_eq_zero θ _ _ h
  rw [Fin.sum_univ_one, hT, mul_one] at e
  exact one_ne_zero e

namespace SkeinCat

/-- The value of the weight functor on a diagram: its weight, as an endomorphism of the field
with two elements. -/
def weightHom {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Ln (ZMod 2) G)} (T : SurfaceDiagram U X Y) :
    ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2) :=
  T.weight • 𝟙 (ModuleCat.of (ZMod 2) (ZMod 2))

/-- Isomorphic diagrams over a surface have the same weight map. -/
theorem weightHom_eq_of_isomorphic {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Ln (ZMod 2) G)}
    {T T' : SurfaceDiagram U X Y} (h : T.Isomorphic T') : weightHom T = weightHom T' := by
  rw [weightHom, weightHom, SurfaceDiagram.weight_eq_of_isomorphic h]

/-- The weight map of a stack of two diagrams is the composite of their weight maps. -/
theorem weightHom_comp_of_isStack {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Ln (ZMod 2) G)}
    {F : SurfaceDiagram U X B} {H : SurfaceDiagram U B Y} {K : SurfaceDiagram U X Y}
    (h : F.IsStack H K) : weightHom F ≫ weightHom H = weightHom K := by
  rw [weightHom, weightHom, weightHom, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
    smul_smul, SurfaceDiagram.weight_mul_of_isStack h]

/-- The weight map of a vertical diagram is the identity. -/
theorem weightHom_eq_id_of_isVertical {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Ln (ZMod 2) G)}
    {E : SurfaceDiagram U X X} (h : E.IsVertical) :
    weightHom E = 𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) := by
  rw [weightHom, SurfaceDiagram.weight_eq_one_of_isVertical h, one_smul]

/-- The weight maps of the diagrams of a cube relation satisfy the relation: `∑ i, a i • weightHom
(T i) = 0`. -/
theorem sum_smul_weightHom_eq_zero {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Ln (ZMod 2) G)}
    {n : ℕ} (a : Fin n → ZMod 2) (T : Fin n → SurfaceDiagram U X Y)
    (h : SurfaceDiagram.IsCubeRelation (ZMod 2) θ a T) : ∑ i, a i • weightHom (T i) = 0 := by
  simp only [weightHom, smul_smul]
  rw [← Finset.sum_smul, SurfaceDiagram.sum_mul_weight_eq_zero θ a T h, zero_smul]

/-- The linear functor from the skein category with coefficients in graded lines over the field
with two elements to the vector spaces over this field that sends every object to the field
and the morphism of a diagram to its weight. -/
def weightFunctor (U : Opens M) : SkeinCat (ZMod 2) θ U ⥤ ModuleCat.{0} (ZMod 2) :=
  lift (ZMod 2) θ (fun _ => ModuleCat.of (ZMod 2) (ZMod 2)) weightHom
    weightHom_eq_of_isomorphic weightHom_comp_of_isStack weightHom_eq_id_of_isVertical
    (sum_smul_weightHom_eq_zero θ)

/-- The weight functor sends the morphism of a diagram to its weight. -/
theorem weightFunctor_map_homMk (T : SurfaceDiagram U X Y) :
    (weightFunctor θ U).map (homMk (ZMod 2) θ T) =
      T.weight • 𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) :=
  lift_map_homMk (ZMod 2) θ (fun _ => ModuleCat.of (ZMod 2) (ZMod 2)) weightHom
    weightHom_eq_of_isomorphic weightHom_comp_of_isStack weightHom_eq_id_of_isVertical
    (sum_smul_weightHom_eq_zero θ) T

/-- The weight functor is additive. -/
theorem weightFunctor_additive (U : Opens M) : (weightFunctor θ U).Additive :=
  lift_additive (ZMod 2) θ (fun _ => ModuleCat.of (ZMod 2) (ZMod 2)) weightHom
    weightHom_eq_of_isomorphic weightHom_comp_of_isStack weightHom_eq_id_of_isVertical
    (sum_smul_weightHom_eq_zero θ)

/-- The identity of the field with two elements, as a vector space over itself, is not zero. -/
theorem id_zmod_two_ne_zero :
    (𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)) : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ _) ≠ 0 := by
  intro e
  have e' := congrArg
    (fun f : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2) => f.hom 1) e
  simp at e'

/-- With coefficients in graded lines over the field with two elements, the morphism of a
diagram of weight `1` is not zero in the skein category. -/
theorem homMk_ne_zero_of_weight (T : SurfaceDiagram U X Y) (hT : T.weight = 1) :
    homMk (ZMod 2) θ T ≠ 0 := by
  intro h
  have := weightFunctor_additive θ U
  have e := congrArg (weightFunctor θ U).map h
  rw [weightFunctor_map_homMk, Functor.map_zero, hT, one_smul] at e
  exact id_zmod_two_ne_zero e

/-- With coefficients in graded lines over the field with two elements, the identities of the
skein category of every surface are not zero. -/
theorem id_ne_zero_of_lines (P : SkeinCat (ZMod 2) θ U) : 𝟙 P ≠ 0 := by
  intro h
  have := weightFunctor_additive θ U
  have e : (weightFunctor θ U).map (𝟙 P) = (weightFunctor θ U).map 0 := congrArg _ h
  rw [CategoryTheory.Functor.map_id, Functor.map_zero] at e
  exact id_zmod_two_ne_zero e

end SkeinCat

end Lines

end RibbonGraphB
