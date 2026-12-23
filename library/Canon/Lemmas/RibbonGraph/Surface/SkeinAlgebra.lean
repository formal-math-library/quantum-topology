/-
The skein algebra of an oriented surface: its unit, the products and the values of closed
diagrams, and the skein algebra of the empty surface.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Canon.RibbonGraph.SkeinAlgebra

/-!
# The skein algebra of an oriented surface

The unit of the skein algebra is the class of the empty diagram, and the product of the classes
of two closed diagrams is the class of each of their stacks. A closed diagram that lies in an
embedded cube, where it is the drawing of an expression in elementary graphs, is the multiple of
the unit by the value of the expression under the functor of Reshetikhin and Turaev. The skein
algebra of the empty surface is the ring of coefficients.

## Main statements

* `RibbonGraphB.SkeinAlgebra.mk_empty`: the empty diagram is the unit.
* `RibbonGraphB.SkeinAlgebra.mk_mul_mk`: the product of two closed diagrams is each of
  their stacks.
* `RibbonGraphB.SkeinAlgebra.mk_eq_smul_one_of_cube`: the value of a closed diagram in a
  cube.
* `RibbonGraphB.SkeinAlgebra.smul_one_eq_zero_of_cube`: a coefficient that annihilates the unit
  object annihilates the skein algebra of a surface with an embedded cube.
* `RibbonGraphB.SurfaceDiagram.exists_figure_eq_toSurface`: over the plane every closed expression
  in elementary graphs is drawn by a closed diagram.
* `RibbonGraphB.SkeinAlgebra.algebraMap_bijective_bot`: the skein algebra of the empty surface
  is the ring of coefficients.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-! ### The empty diagram -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- There are no vertical ribbons over the boundary with no point. -/
theorem SurfaceBoundary.cylinder_empty (U : Opens M) :
    (SurfaceBoundary.empty U C).cylinder = (∅, ∅) := by
  refine Prod.ext ?_ rfl
  ext z
  simp [SurfaceBoundary.cylinder, SurfaceBoundary.empty]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A boundary over the empty surface has no point. -/
theorem SurfaceBoundary.eq_empty_of_bot (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊥ : Opens M) C) :
    X = SurfaceBoundary.empty ⊥ C := by
  obtain ⟨pts, hf, hm, h1, h2⟩ := X
  have h : pts = ∅ := eq_empty_of_forall_notMem fun a ha => hm a ha
  subst h
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- Nothing of a figure with no point and no square lies in a given set. -/
theorem SurfaceFigure.inside_empty (K : Set (M × ℝ)) :
    SurfaceFigure.inside K ((∅, ∅) : SurfaceFigure M C) = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp [SurfaceFigure.inside]
  · ext w
    simp [SurfaceFigure.inside]

omit [MonoidalCategory C] [RightRigidCategory C] [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- Nothing of a figure with no point and no square lies away from a given set. -/
theorem SurfaceFigure.outside_empty (K : Set (M × ℝ)) :
    SurfaceFigure.outside K ((∅, ∅) : SurfaceFigure M C) = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp [SurfaceFigure.outside]
  · ext w
    simp [SurfaceFigure.outside]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the figure of vertical ribbons over the boundary of the square with no point
is empty. -/
theorem Figure.push_cylinder_empty (ε : ℝ × ℝ × ℝ → M × ℝ) :
    (Boundary.empty : Boundary C).cylinder.push ε = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp [Figure.push, Boundary.cylinder, Boundary.empty]
  · ext w
    simp [Figure.push, Boundary.cylinder]

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The diagram with no ribbon and no coupon consists of vertical ribbons. -/
theorem SurfaceDiagram.isVertical_empty (U : Opens M) :
    (SurfaceDiagram.empty (C := C) U).IsVertical := by
  unfold SurfaceDiagram.IsVertical
  rw [SurfaceDiagram.figure_empty, SurfaceBoundary.cylinder_empty]

/-- A diagram over the empty surface has no ribbon and no coupon. -/
theorem SurfaceDiagram.figure_eq_empty_of_bot
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊥ : Opens M) C}
    (T : SurfaceDiagram (⊥ : Opens M) X Y) : T.figure = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceDiagram.figure, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, -⟩
    exact (T.strand_mem r (1 / 2) ⟨by norm_num, by norm_num⟩
      (fun e _ => by cases e <;> norm_num [level])).1
  · ext w
    simp only [SurfaceDiagram.figure, mem_range, mem_empty_iff_false, iff_false]
    rintro ⟨c, -⟩
    exact (T.plaque_mem c (0, 0) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩).1

/-- A diagram over the empty surface consists of vertical ribbons. -/
theorem SurfaceDiagram.isVertical_of_bot {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊥ : Opens M) C}
    (E : SurfaceDiagram (⊥ : Opens M) X X) : E.IsVertical := by
  have hX := X.eq_empty_of_bot
  subst hX
  unfold SurfaceDiagram.IsVertical
  rw [E.figure_eq_empty_of_bot, SurfaceBoundary.cylinder_empty]

/-- Replacing the bottom and the top of a diagram by equal boundaries does not change its
figure. -/
theorem SurfaceDiagram.figure_cast {U : Opens M} {A A' B B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hA : A = A') (hB : B = B') (T : SurfaceDiagram U A B) :
    (cast (congrArg₂ (SurfaceDiagram U) hA hB) T).figure = T.figure := by
  subst hA hB
  rfl

/-- Over an open subset of the plane that contains the open unit square, every closed
expression in elementary graphs is drawn by a closed diagram: a diagram from the empty boundary
to itself whose figure is the drawing of the expression, read in the plane times the line. -/
theorem SurfaceDiagram.exists_figure_eq_toSurface {U : Opens (ℝ × ℝ)} (hle : openSquareOpens ≤ U)
    (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    ∃ T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C),
      T.figure = (RibbonDiagramB.figure D).toSurface := by
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn D
  have hb : ((RibbonDiagramB.boundary (C := C) FreeMonoidalCategory.unit).toSurface).inclusion hle =
      SurfaceBoundary.empty U C := by
    have hpts : (((RibbonDiagramB.boundary (C := C)
        FreeMonoidalCategory.unit).toSurface).inclusion hle).pts = ∅ := by
      change (fun a => ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)) ''
        (Boundary.empty : Boundary C).pts = ∅
      simp [Boundary.empty]
    generalize ((RibbonDiagramB.boundary (C := C)
      FreeMonoidalCategory.unit).toSurface).inclusion hle = X at hpts
    obtain ⟨pts, hf, hm, h1, h2⟩ := X
    change pts = ∅ at hpts
    subst hpts
    rfl
  refine ⟨cast (congrArg₂ (SurfaceDiagram U) hb hb) (E.toSurface.inclusion hle), ?_⟩
  rw [SurfaceDiagram.figure_cast hb hb]
  exact (E.figure_toSurface).trans (congrArg Figure.toSurface hE)

namespace SkeinAlgebra

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M}

/-! ### Unit and products -/

/-- The class of the empty diagram is the unit of the skein algebra. -/
theorem mk_empty : mk k θ (SurfaceDiagram.empty U) = 1 :=
  SkeinCat.homMk_eq_id k θ (SurfaceDiagram.isVertical_empty U)

/-- The product of the classes of two closed diagrams is the class of each of their stacks, the
first factor over the second. -/
theorem mk_mul_mk
    {F G H : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C)}
    (h : G.IsStack F H) : mk k θ F * mk k θ G = mk k θ H :=
  SkeinCat.homMk_comp_homMk k θ h

/-! ### Closed diagrams in a cube -/

/-- A closed diagram that lies in an embedded cube, where it is the drawing of an expression in
elementary graphs whose value under the functor of Reshetikhin and Turaev is the multiple `q`
of the identity of the unit object, is `q` times the unit of the skein algebra. -/
theorem mk_eq_smul_one_of_cube (hθ : TensorCat.IsRibbon θ) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : IsSurfaceCube U ε)
    (T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C))
    (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hin : T.figure.inside (ε '' Icc 0 1) = (RibbonDiagramB.figure D).push ε)
    (hout : T.figure.outside (ε '' Icc 0 1) = (∅, ∅)) (q : k)
    (hq : RibbonDiagramB.eval θ D = q • 𝟙 (𝟙_ C)) :
    mk k θ T = q • 1 := by
  have h0 : (SurfaceDiagram.empty (C := C) U).figure.outside (ε '' Icc 0 1) = (∅, ∅) := by
    rw [SurfaceDiagram.figure_empty, SurfaceFigure.outside_empty]
  have hrel : SurfaceDiagram.IsCubeRelation k θ ![1, -q] ![T, SurfaceDiagram.empty U] := by
    refine ⟨hθ, ε, FreeMonoidalCategory.unit, FreeMonoidalCategory.unit,
      ![D, RibbonDiagramB.id FreeMonoidalCategory.unit], hε, fun i => ?_, fun i j => ?_, ?_⟩
    · obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn
        (![D, RibbonDiagramB.id FreeMonoidalCategory.unit] i)
      refine ⟨E, E, Relation.EqvGen.refl _, hE, ?_⟩
      rw [hE]
      fin_cases i
      · exact hin
      · change (SurfaceDiagram.empty U).figure.inside (ε '' Icc 0 1) =
          (Boundary.empty : Boundary C).cylinder.push ε
        rw [SurfaceDiagram.figure_empty, SurfaceFigure.inside_empty, Figure.push_cylinder_empty]
    · have key : ∀ i : Fin 2, (![T, SurfaceDiagram.empty U] i).figure.outside (ε '' Icc 0 1) =
          (∅, ∅) := by
        intro i
        fin_cases i
        · exact hout
        · exact h0
      rw [key i, key j]
    · have key : ∀ f g : RibbonDiagramB.obj (C := C) FreeMonoidalCategory.unit ⟶
          RibbonDiagramB.obj FreeMonoidalCategory.unit, f = q • g → (1 : k) • f + (-q) • g = 0 := by
        intro f g h
        rw [h, one_smul, neg_smul, add_neg_cancel]
      rw [Fin.sum_univ_two]
      exact key _ _ hq
  have h := SkeinCat.sum_smul_homMk_eq_zero k θ _ _ hrel
  rw [Fin.sum_univ_two] at h
  have h' : (1 : k) • SkeinCat.homMk k θ T +
      (-q) • SkeinCat.homMk k θ (SurfaceDiagram.empty U) = 0 := h
  rw [SkeinCat.homMk_eq_id k θ (SurfaceDiagram.isVertical_empty U), one_smul, neg_smul,
    add_neg_eq_zero] at h'
  exact h'

/-- Over a surface with an embedded cube, a coefficient that annihilates the identity of the
unit object of the category of coefficients annihilates the unit of the skein algebra. -/
theorem smul_one_eq_zero_of_cube (hθ : TensorCat.IsRibbon θ) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : IsSurfaceCube U ε) (q : k) (hq : q • 𝟙 (𝟙_ C) = 0) :
    q • (1 : SkeinAlgebra k θ U) = 0 := by
  have hrel : SurfaceDiagram.IsCubeRelation k θ ![q]
      ![(SurfaceDiagram.empty U : SurfaceDiagram U (SurfaceBoundary.empty U C) _)] := by
    refine ⟨hθ, ε, FreeMonoidalCategory.unit, FreeMonoidalCategory.unit,
      ![RibbonDiagramB.id FreeMonoidalCategory.unit], hε, fun i => ?_, fun i j => ?_, ?_⟩
    · obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn
        (RibbonDiagramB.id (C := C) FreeMonoidalCategory.unit)
      fin_cases i
      refine ⟨E, E, Relation.EqvGen.refl _, hE, ?_⟩
      rw [hE]
      change (SurfaceDiagram.empty U).figure.inside (ε '' Icc 0 1) =
        (Boundary.empty : Boundary C).cylinder.push ε
      rw [SurfaceDiagram.figure_empty, SurfaceFigure.inside_empty, Figure.push_cylinder_empty]
    · fin_cases i
      fin_cases j
      rfl
    · rw [Fin.sum_univ_one]
      exact hq
  have h := SkeinCat.sum_smul_homMk_eq_zero k θ _ _ hrel
  rw [Fin.sum_univ_one] at h
  have h' : q • SkeinCat.homMk k θ (SurfaceDiagram.empty (C := C) U) = 0 := h
  rw [SkeinCat.homMk_eq_id k θ (SurfaceDiagram.isVertical_empty U)] at h'
  exact h'

/-- Over an open subset of the plane that contains the closed unit square, a closed diagram
whose figure is the drawing of an expression in elementary graphs, read in the plane times the
line, is the multiple of the unit of the skein algebra by the value of the expression under the
functor of Reshetikhin and Turaev, when this value is a multiple of the identity of the unit
object. -/
theorem mk_eq_smul_one_of_figure_eq_toSurface (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C))
    (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hT : T.figure = (RibbonDiagramB.figure D).toSurface) (q : k)
    (hq : RibbonDiagramB.eval θ D = q • 𝟙 (𝟙_ C)) : mk k θ T = q • 1 := by
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn D
  have hT' : T.figure = E.figure.toSurface := by rw [hT, hE]
  refine mk_eq_smul_one_of_cube k θ hθ (isSurfaceCube_surfacePt hU) T D ?_ ?_ q hq
  · rw [hT', SurfaceFigure.inside_eq_self
      (fun z hz => E.fst_mem_image_of_mem_figure_toSurface hz)
      (fun w hw => E.range_inter_image_nonempty_of_mem_figure_toSurface hw), hE,
      Figure.push_surfacePt]
  · rw [hT', SurfaceFigure.outside_eq_empty
      (fun z hz => E.fst_mem_image_of_mem_figure_toSurface hz)
      (fun w hw => E.range_inter_image_nonempty_of_mem_figure_toSurface hw)]

/-! ### The empty surface -/

/-- The linear functor from the skein category of the empty surface to the modules over `k` is
linear. -/
theorem augmentation_linear :
    haveI := SkeinCat.augmentation_additive k θ (M := M) (C := C)
    (SkeinCat.augmentation k θ (M := M) (C := C)).Linear k :=
  SkeinCat.lift_linear k θ (fun _ => ModuleCat.of k k) (fun _ => 𝟙 (ModuleCat.of k k))
    (fun _ => rfl) (fun _ => Category.comp_id _) (fun _ => rfl)
    (fun a T h => absurd h (SurfaceDiagram.not_isCubeRelation_bot k θ a T))

/-- The skein algebra of the empty surface is the ring of coefficients: its elements are the
multiples of the unit, each by one coefficient. -/
theorem algebraMap_bijective_bot :
    Function.Bijective (algebraMap k (SkeinAlgebra k θ (⊥ : Opens M))) := by
  constructor
  · intro a b hab
    have := SkeinCat.augmentation_additive k θ (M := M) (C := C)
    have := augmentation_linear k θ (M := M) (C := C)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
    have e : (SkeinCat.augmentation k θ).map
          (a • 𝟙 (SkeinCat.obj k θ (SurfaceBoundary.empty (⊥ : Opens M) C))) =
        (SkeinCat.augmentation k θ).map
          (b • 𝟙 (SkeinCat.obj k θ (SurfaceBoundary.empty (⊥ : Opens M) C))) :=
      congrArg _ hab
    rw [Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id] at e
    have e' : a • (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) =
        b • 𝟙 (ModuleCat.of k k) := e
    have e'' := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) e'
    simpa using e''
  · intro x
    have key : ∀ {P Q : SkeinCat k θ (⊥ : Opens M)} (f : P ⟶ Q) (h : P = Q),
        ∃ a : k, f = a • eqToHom h := by
      intro P Q f
      induction f using SkeinCat.hom_induction with
      | id P => exact fun h => ⟨1, by rw [eqToHom_refl, one_smul]⟩
      | comp_homMk g T ih =>
        rename_i P B Y
        have hB := B.eq_empty_of_bot
        have hY := Y.eq_empty_of_bot
        subst hB
        subst hY
        intro h
        obtain ⟨a, ha⟩ := ih h
        exact ⟨a, by rw [SkeinCat.homMk_eq_id k θ (SurfaceDiagram.isVertical_of_bot T),
          Category.comp_id, ha]⟩
      | zero P Q => exact fun h => ⟨0, by rw [zero_smul]⟩
      | add f g hf hg =>
        intro h
        obtain ⟨a, ha⟩ := hf h
        obtain ⟨b, hb⟩ := hg h
        exact ⟨a + b, by rw [ha, hb, add_smul]⟩
      | smul c f hf =>
        intro h
        obtain ⟨a, ha⟩ := hf h
        exact ⟨c * a, by rw [ha, smul_smul]⟩
    obtain ⟨a, ha⟩ := key x rfl
    exact ⟨a, by rw [Algebra.algebraMap_eq_smul_one, ha, eqToHom_refl]; rfl⟩

end SkeinAlgebra

end RibbonGraphB

end
